#!/usr/bin/env python3
"""
ed-eng-live.py: live engineering tracker for Elite Dangerous, on foot and ships.

Watches the journal folder (Journal*.log, ShipLocker.json, Backpack.json) and
serves a page on http://127.0.0.1:8765 that updates as you play. Two views:

On foot
  left   what you are still short for the on-foot target (all stops or one
         stop), plus the remaining jobs per stop
  right  what you can barter away, what to barter for, and what to sell

Ships
  one or more ship builds (EDSY, Coriolis or EDOMH links, or SLEF), each set
  against a ship you own or kept as planned: the work left slot by slot and
  who can do it, the materials it takes against what you hold, the material
  trades that cover the gap and where the nearest traders are

Nothing is loaded at first: the page asks for a target, either an EDOMH
wishlist or loadout link, or a plan file (onfoot_plan.json format). A plan
loaded on the page is kept in ~/.config/ed-eng-live/plan.json; --plan FILE
loads one from disk instead. Progress is worked out from the journals:
suit/weapon class and mods come from BuySuit/BuyWeapon, Upgrade*, Sell*, and
every loadout event; engineer unlocks come from EngineerProgress. Every on-foot
engineer unlock step not yet settled counts as needed, planned or not, so what
it takes is never offered as spare. Anything the
journals miss can be ticked off by hand on the page (saved in
~/.config/ed-eng-live/state.json).

An EDOMH wishlist can replace the plan as the target (Import button on the
page). Work done after the import is counted from the journal: every class
step and new mod that appears on any suit or weapon is subtracted from the
matching recipe count.

Standard library only.

This one file is all that is needed: EDOMH's recipe table is built in (an
edomh_recipes.json next to the script overrides it).

  ed-eng-live.py [--logs DIR] [--plan FILE] [--port 8765] [--host 127.0.0.1] [--once]

Copyright (c) 2026 mercalbru. MIT License; see LICENSE.
"""
from __future__ import annotations

import argparse
import base64
import glob
import gzip
import math
import urllib.parse
from dataclasses import dataclass, field
from typing import Any, Callable, Optional
import urllib.error
import urllib.request
import zlib
import json
import os
import re
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

CONFIG_DIR = "~/.config/ed-eng-live"
OLD_CONFIG_DIR = "~/.config/ed-onfoot-live"
# Where each on-foot engineer works, for the stop chips when no plan names them.
ENGINEER_SYSTEMS = {
    "Domino Green": "Orishis", "Hero Ferrari": "Siris", "Jude Navarro": "Aurai", "Kit Fowler": "Capoya",
    "Oden Geiger": "Candiaei", "Terra Velasquez": "Shou Xing", "Uma Laszlo": "Xuane", "Wellington Beck": "Jolapa",
    "Yarden Bond": "Bayan", "Baltanos": "Deriso", "Eleanor Bresa": "Desy", "Rosa Dayette": "Kojeara", "Yi Shen": "Einheriar",
}
PROGRESS_RANK = {"Unlocked": 3, "Acquainted": 2, "Invited": 2, "Known": 1}
# A plan with nothing in it: the state before a target is chosen.
EMPTY_PLAN = {
    "version": 1, "target_class": 5, "upgrade_step_cost": {"2": [1, 2], "3": [2, 5], "4": [4, 9], "5": [5, 12]},
    "upgrade_families": {}, "items": [], "recipes": {}, "mod_engineer": {}, "engineers": {},
    "upgrade_stop": {"stop": "P", "where": "Pioneer Supplies (any station)"}, "kinds": {},
}
PLAN_FAMILY = {"artemis": "ARTEMIS_SUIT_GRADE", "maverick": "MAVERICK_SUIT_GRADE", "dominator": "DOMINATOR_SUIT_GRADE",
               "karma": "KARMA", "manticore": "MANTICORE", "takada": "TK"}
STATE_FILE = CONFIG_DIR + "/state.json"
COMPONENT_CAP = 1000
POLL_SECONDS = 1.0

GEAR_EVENTS = (
    "BuySuit", "SellSuit", "UpgradeSuit", "BuyWeapon", "SellWeapon", "UpgradeWeapon",
    "SuitLoadout", "SwitchSuitLoadout", "CreateSuitLoadout", "LoadoutEquipModule",
    "EngineerProgress", "Docked", "Undocked", "Location", "FSDJump", "CarrierJump",
    "Materials", "MaterialCollected", "MaterialDiscarded", "MaterialTrade", "EngineerCraft", "Synthesis",
    "TechnologyBroker", "EngineerContribution", "MissionCompleted", "ScientificResearch", "Loadout",
    "StoredModules", "ShipyardSwap", "LoadGame", "ShipyardSell", "SellShipOnRebuy",
)
EVENT_MARKERS = tuple('"event":"%s"' % e for e in GEAR_EVENTS)
DONE_PROGRESS = ("Invited", "Acquainted", "Unlocked")
# Progress that settles an EDOMH unlock step, by the state it waits for.
STEP_DONE = {"Known": ("Known", "Invited", "Acquainted", "Unlocked"), "Unlocked": ("Unlocked",)}
# EDOMH's task keys for unlock steps that take no materials.
UNLOCK_TASKS = {
    "ingredient.a1.fly": "Fly 100 ly in Apex shuttles",
    "ingredient.b1.conflict": "Complete 10 low threat conflict zones",
    "ingredient.b5.sirius": "Reach Unfriendly with Sirius Corporation",
    "ingredient.c1.restore": "Complete 10 restore or reactivation missions",
    "ingredient.c3.covert": "Complete 6 covert heist or theft missions",
    "ingredient.d1.1.colonia.rep": "Reach Friendly with Colonia Council",
    "ingredient.d1.3.colonia.travel": "Visit 5 settlements in the Colonia system",
}


# EDOMH's on-foot recipe table (release 3.13.2, OdysseyBlueprintConstants):
# costs per roll, engineers per mod, and the engineer unlock steps.
EDOMH_RECIPES = json.loads(r"""{"source":"EDOMH 3.13.2 OdysseyBlueprintConstants","recipes":{"ENGINEER_A1":{"cat":"unlock","mats":{},"done_when":{"engineer":"Domino Green","state":"Unlocked"},"mode":"task","task":"ingredient.a1.fly"},"ENGINEER_A2":{"cat":"unlock","mats":{"Push":5},"done_when":{"engineer":"Kit Fowler","state":"Known"},"mode":"all"},"ENGINEER_A3":{"cat":"unlock","mats":{"Opinion Polls":5},"done_when":{"engineer":"Kit Fowler","state":"Unlocked"},"mode":"all"},"ENGINEER_A4":{"cat":"unlock","mats":{"Surveillance Equipment":5},"done_when":{"engineer":"Yarden Bond","state":"Known"},"mode":"all"},"ENGINEER_A5":{"cat":"unlock","mats":{"Smear Campaign Plans":5},"done_when":{"engineer":"Yarden Bond","state":"Unlocked"},"mode":"all"},"ENGINEER_B1":{"cat":"unlock","mats":{},"done_when":{"engineer":"Hero Ferrari","state":"Unlocked"},"mode":"task","task":"ingredient.b1.conflict"},"ENGINEER_B2":{"cat":"unlock","mats":{"Settlement Defence Plans":5},"done_when":{"engineer":"Wellington Beck","state":"Known"},"mode":"all"},"ENGINEER_B3":{"cat":"unlock","mats":{"Classic Entertainment":15,"Multimedia Entertainment":15,"Cat Media":15},"done_when":{"engineer":"Wellington Beck","state":"Unlocked"},"total":15,"mode":"total"},"ENGINEER_B4":{"cat":"unlock","mats":{"Insight Entertainment Suite":5},"done_when":{"engineer":"Uma Laszlo","state":"Known"},"mode":"all"},"ENGINEER_B5":{"cat":"unlock","mats":{},"done_when":{"engineer":"Uma Laszlo","state":"Unlocked"},"mode":"task","task":"ingredient.b5.sirius"},"ENGINEER_C1":{"cat":"unlock","mats":{},"done_when":{"engineer":"Jude Navarro","state":"Unlocked"},"mode":"task","task":"ingredient.c1.restore"},"ENGINEER_C2":{"cat":"unlock","mats":{"Genetic Repair Meds":5},"done_when":{"engineer":"Terra Velasquez","state":"Known"},"mode":"all"},"ENGINEER_C3":{"cat":"unlock","mats":{},"done_when":{"engineer":"Terra Velasquez","state":"Unlocked"},"mode":"task","task":"ingredient.c3.covert"},"ENGINEER_C4":{"cat":"unlock","mats":{"Financial Projections":15},"done_when":{"engineer":"Oden Geiger","state":"Known"},"mode":"all"},"ENGINEER_C5":{"cat":"unlock","mats":{"Biological Sample":20,"Employee Genetic Data":20,"Genetic Research":20},"done_when":{"engineer":"Oden Geiger","state":"Unlocked"},"total":20,"mode":"total"},"ENGINEER_D1_1":{"cat":"unlock","mats":{},"done_when":{"engineer":"Baltanos","state":"Unlocked"},"mode":"task","task":"ingredient.d1.1.colonia.rep"},"ENGINEER_D1_2":{"cat":"unlock","mats":{"Culinary Recipes":10,"Cocktail Recipes":10},"done_when":{"engineer":"Rosa Dayette","state":"Unlocked"},"total":10,"mode":"total"},"ENGINEER_D1_3":{"cat":"unlock","mats":{},"done_when":{"engineer":"Eleanor Bresa","state":"Unlocked"},"mode":"task","task":"ingredient.d1.3.colonia.travel"},"ENGINEER_D2":{"cat":"unlock","mats":{"Faction Associates":10,"Manufacturing Instructions":10,"Digital Designs":10},"done_when":{"engineer":"Yi Shen","state":"Known"},"mode":"oneof"},"ENGINEER_D3":{"cat":"unlock","mats":{"Faction Associates":10,"Manufacturing Instructions":10,"Digital Designs":10},"done_when":{"engineer":"Yi Shen","state":"Unlocked"},"mode":"all"},"MAVERICK_SUIT_GRADE_1_2":{"cat":"upgrade","mats":{"Suit Schematic":1,"Health Monitor":1,"Manufacturing Instructions":1,"Carbon Fibre Plating":2,"Graphene":2}},"MAVERICK_SUIT_GRADE_2_3":{"cat":"upgrade","mats":{"Suit Schematic":2,"Health Monitor":2,"Manufacturing Instructions":2,"Carbon Fibre Plating":5,"Graphene":5}},"MAVERICK_SUIT_GRADE_3_4":{"cat":"upgrade","mats":{"Suit Schematic":4,"Health Monitor":4,"Manufacturing Instructions":4,"Carbon Fibre Plating":9,"Graphene":9}},"MAVERICK_SUIT_GRADE_4_5":{"cat":"upgrade","mats":{"Suit Schematic":5,"Health Monitor":5,"Manufacturing Instructions":5,"Carbon Fibre Plating":12,"Graphene":12}},"DOMINATOR_SUIT_GRADE_1_2":{"cat":"upgrade","mats":{"Suit Schematic":1,"Health Monitor":1,"Manufacturing Instructions":1,"Titanium Plating":2,"Graphene":2}},"DOMINATOR_SUIT_GRADE_2_3":{"cat":"upgrade","mats":{"Suit Schematic":2,"Health Monitor":2,"Manufacturing Instructions":2,"Titanium Plating":5,"Graphene":5}},"DOMINATOR_SUIT_GRADE_3_4":{"cat":"upgrade","mats":{"Suit Schematic":4,"Health Monitor":4,"Manufacturing Instructions":4,"Titanium Plating":9,"Graphene":9}},"DOMINATOR_SUIT_GRADE_4_5":{"cat":"upgrade","mats":{"Suit Schematic":5,"Health Monitor":5,"Manufacturing Instructions":5,"Titanium Plating":12,"Graphene":12}},"ARTEMIS_SUIT_GRADE_1_2":{"cat":"upgrade","mats":{"Suit Schematic":1,"Health Monitor":1,"Manufacturing Instructions":1,"Aerogel":2,"Graphene":2}},"ARTEMIS_SUIT_GRADE_2_3":{"cat":"upgrade","mats":{"Suit Schematic":2,"Health Monitor":2,"Manufacturing Instructions":2,"Aerogel":5,"Graphene":5}},"ARTEMIS_SUIT_GRADE_3_4":{"cat":"upgrade","mats":{"Suit Schematic":4,"Health Monitor":4,"Manufacturing Instructions":4,"Aerogel":9,"Graphene":9}},"ARTEMIS_SUIT_GRADE_4_5":{"cat":"upgrade","mats":{"Suit Schematic":5,"Health Monitor":5,"Manufacturing Instructions":5,"Aerogel":12,"Graphene":12}},"ADDED_MELEE_DAMAGE":{"cat":"suitmod","mats":{"Combat Training Material":5,"Combatant Performance":5,"Epinephrine":5,"Micro Thrusters":8},"engineers":["Jude Navarro","Kit Fowler","Eleanor Bresa"]},"COMBAT_MOVEMENT_SPEED":{"cat":"suitmod","mats":{"Evacuation Protocols":5,"Genetic Research":3,"Epinephrine":5,"pH Neutraliser":8},"engineers":["Terra Velasquez","Yarden Bond","Baltanos"]},"DAMAGE_RESISTANCE":{"cat":"suitmod","mats":{"Weapon Inventory":5,"Ballistics Data":5,"Titanium Plating":3,"Epoxy Adhesive":8,"Carbon Fibre Plating":3},"engineers":["Jude Navarro","Uma Laszlo","Eleanor Bresa"]},"ENHANCED_TRACKING":{"cat":"suitmod","mats":{"Topographical Surveys":5,"Stellar Activity Logs":5,"Spectral Analysis Data":5,"Transmitter":3,"Circuit Board":3},"engineers":["Domino Green","Oden Geiger","Rosa Dayette"]},"EXTRA_AMMO_CAPACITY":{"cat":"suitmod","mats":{"Recycling Logs":8,"Weapon Test Data":5,"Production Reports":5,"Weapon Component":3},"engineers":["Jude Navarro","Kit Fowler","Eleanor Bresa"]},"EXTRA_BACKPACK_CAPACITY":{"cat":"suitmod","mats":{"Weapon Inventory":5,"Chemical Inventory":5,"Digital Designs":5,"Epoxy Adhesive":5,"Memory Chip":3},"engineers":["Domino Green","Wellington Beck","Rosa Dayette"]},"FASTER_SHIELD_REGEN":{"cat":"suitmod","mats":{"Reactor Output Review":5,"Ion Battery":3,"Micro Transformer":8,"Electrical Wiring":8},"engineers":["Kit Fowler","Uma Laszlo","Eleanor Bresa"]},"IMPROVED_BATTERY_CAPACITY":{"cat":"suitmod","mats":{"Reactor Output Review":5,"Maintenance Logs":8,"Ion Battery":3,"Micro Supercapacitor":5,"Electrical Wiring":5},"engineers":["Oden Geiger","Wellington Beck","Rosa Dayette"]},"IMPROVED_JUMP_ASSIST":{"cat":"suitmod","mats":{"G-Meds":5,"Topographical Surveys":5,"Micro Thrusters":3,"Motor":5},"engineers":["Hero Ferrari","Yarden Bond","Baltanos"]},"INCREASED_AIR_RESERVES":{"cat":"suitmod","mats":{"Pharmaceutical Patents":3,"Air Quality Reports":8,"Oxygenic Bacteria":5,"pH Neutraliser":8},"engineers":["Hero Ferrari","Terra Velasquez","Baltanos"]},"INCREASED_SPRINT_DURATION":{"cat":"suitmod","mats":{"Troop Deployment Records":3,"Gene Sequencing Data":3,"Clinical Trial Records":3,"Oxygenic Bacteria":5,"Chemical Catalyst":8},"engineers":["Hero Ferrari","Terra Velasquez","Baltanos"]},"NIGHT_VISION":{"cat":"suitmod","mats":{"Surveillance Equipment":5,"Surveillance Logs":3,"NOC Data":3,"Radioactivity Data":3,"Circuit Switch":5},"engineers":["Oden Geiger","Yi Shen"]},"QUIETER_FOOTSTEPS":{"cat":"suitmod","mats":{"Settlement Assault Plans":3,"Tactical Plans":5,"Patrol Routes":5,"Micro Hydraulics":3,"Viscoelastic Polymer":8},"engineers":["Yarden Bond","Yi Shen"]},"REDUCED_TOOL_BATTERY_CONSUMPTION":{"cat":"suitmod","mats":{"Reactor Output Review":5,"Electrical Wiring":8,"Electrical Fuse":3,"Micro Transformer":5},"engineers":["Domino Green","Wellington Beck","Rosa Dayette"]},"KARMA_1_2":{"cat":"upgrade","mats":{"Weapon Schematic":1,"Compression-Liquefied Gas":1,"Manufacturing Instructions":1,"Weapon Component":2,"Tungsten Carbide":2}},"KARMA_2_3":{"cat":"upgrade","mats":{"Weapon Schematic":2,"Compression-Liquefied Gas":2,"Manufacturing Instructions":2,"Weapon Component":5,"Tungsten Carbide":5}},"KARMA_3_4":{"cat":"upgrade","mats":{"Weapon Schematic":4,"Compression-Liquefied Gas":4,"Manufacturing Instructions":4,"Weapon Component":9,"Tungsten Carbide":9}},"KARMA_4_5":{"cat":"upgrade","mats":{"Weapon Schematic":5,"Compression-Liquefied Gas":5,"Manufacturing Instructions":5,"Weapon Component":12,"Tungsten Carbide":12}},"TK_1_2":{"cat":"upgrade","mats":{"Weapon Schematic":1,"Ionised Gas":1,"Manufacturing Instructions":1,"Microelectrode":2,"Optical Fibre":2}},"TK_2_3":{"cat":"upgrade","mats":{"Weapon Schematic":2,"Ionised Gas":2,"Manufacturing Instructions":2,"Microelectrode":5,"Optical Fibre":5}},"TK_3_4":{"cat":"upgrade","mats":{"Weapon Schematic":4,"Ionised Gas":4,"Manufacturing Instructions":4,"Microelectrode":9,"Optical Fibre":9}},"TK_4_5":{"cat":"upgrade","mats":{"Weapon Schematic":5,"Ionised Gas":5,"Manufacturing Instructions":5,"Microelectrode":12,"Optical Fibre":12}},"MANTICORE_1_2":{"cat":"upgrade","mats":{"Weapon Schematic":1,"Ionised Gas":1,"Manufacturing Instructions":1,"Microelectrode":2,"Chemical Superbase":2}},"MANTICORE_2_3":{"cat":"upgrade","mats":{"Weapon Schematic":2,"Ionised Gas":2,"Manufacturing Instructions":2,"Microelectrode":5,"Chemical Superbase":5}},"MANTICORE_3_4":{"cat":"upgrade","mats":{"Weapon Schematic":4,"Ionised Gas":4,"Manufacturing Instructions":4,"Microelectrode":9,"Chemical Superbase":9}},"MANTICORE_4_5":{"cat":"upgrade","mats":{"Weapon Schematic":5,"Ionised Gas":5,"Manufacturing Instructions":5,"Microelectrode":12,"Chemical Superbase":12}},"AUDIO_MASKING":{"cat":"weaponmod","mats":{"Audio Logs":3,"Patrol Routes":5,"Scrambler":5,"Transmitter":8,"Circuit Board":3},"engineers":["Yarden Bond","Yi Shen"]},"FASTER_HANDLING":{"cat":"weaponmod","mats":{"Operational Manual":5,"Combatant Performance":5,"Combat Training Material":5,"Viscoelastic Polymer":3},"engineers":["Hero Ferrari","Yarden Bond","Baltanos"]},"GREATER_RANGE_KINETIC":{"cat":"weaponmod","mats":{"Ballistics Data":10,"Topographical Surveys":10,"Metal Coil":10,"RDX":10,"Weapon Component":5},"engineers":["Domino Green","Wellington Beck","Rosa Dayette"]},"GREATER_RANGE_LASER":{"cat":"weaponmod","mats":{"Stellar Activity Logs":5,"Risk Assessments":8,"Optical Lens":3,"Micro Transformer":8,"Circuit Board":3},"engineers":["Domino Green","Wellington Beck","Rosa Dayette"]},"GREATER_RANGE_PLASMA":{"cat":"weaponmod","mats":{"Chemical Formulae":10,"Mineral Survey":15,"Electromagnet":10,"Motor":5,"Electrical Fuse":5},"engineers":["Domino Green","Wellington Beck","Rosa Dayette"]},"HEADSHOT_DAMAGE_KINETIC":{"cat":"weaponmod","mats":{"Weapon Test Data":10,"Medical Records":5,"Chemical Catalyst":10,"RDX":15,"Weapon Component":5},"engineers":["Uma Laszlo","Yi Shen"]},"HEADSHOT_DAMAGE_LASER":{"cat":"weaponmod","mats":{"Spectral Analysis Data":5,"Biometric Data":3,"Ion Battery":5,"Optical Lens":3,"Scrambler":5},"engineers":["Uma Laszlo","Yi Shen"]},"HEADSHOT_DAMAGE_PLASMA":{"cat":"weaponmod","mats":{"Chemical Experiment Data":10,"Blood Test Results":5,"Ion Battery":10,"Electromagnet":10,"Micro Supercapacitor":15},"engineers":["Uma Laszlo","Yi Shen"]},"HIGHER_ACCURACY_KINETIC":{"cat":"weaponmod","mats":{"Extraction Yield Data":10,"Biometric Data":5,"Combatant Performance":10,"RDX":10,"Viscoelastic Polymer":10},"engineers":["Yarden Bond","Terra Velasquez","Baltanos"]},"HIGHER_ACCURACY_LASER":{"cat":"weaponmod","mats":{"Radioactivity Data":3,"Combatant Performance":5,"Optical Lens":3,"Electrical Wiring":8,"Metal Coil":5},"engineers":["Yarden Bond","Terra Velasquez","Baltanos"]},"HIGHER_ACCURACY_PLASMA":{"cat":"weaponmod","mats":{"Chemical Patents":5,"Combatant Performance":10,"Chemical Catalyst":10,"Electromagnet":10,"Metal Coil":10},"engineers":["Yarden Bond","Terra Velasquez","Baltanos"]},"MAGAZINE_SIZE":{"cat":"weaponmod","mats":{"Weapon Test Data":5,"Security Expenses":3,"Weapon Component":3,"Tungsten Carbide":3,"Metal Coil":5},"engineers":["Jude Navarro","Kit Fowler","Eleanor Bresa"]},"NOISE_SUPPRESSOR":{"cat":"weaponmod","mats":{"Atmospheric Data":5,"Mining Analytics":5,"Viscoelastic Polymer":8,"Weapon Component":3},"engineers":["Hero Ferrari","Terra Velasquez","Baltanos"]},"RELOAD_SPEED":{"cat":"weaponmod","mats":{"Operational Manual":5,"Production Reports":5,"Combat Training Material":5,"Micro Hydraulics":5,"Electromagnet":5},"engineers":["Jude Navarro","Uma Laszlo","Eleanor Bresa"]},"SCOPE":{"cat":"weaponmod","mats":{"Spectral Analysis Data":5,"Biometric Data":3,"Optical Lens":5,"Optical Fibre":3},"engineers":["Oden Geiger","Wellington Beck","Rosa Dayette"]},"STABILITY":{"cat":"weaponmod","mats":{"Mining Analytics":5,"Risk Assessments":8,"Viscoelastic Polymer":5,"Micro Hydraulics":5},"engineers":["Domino Green","Oden Geiger","Rosa Dayette"]},"STOWED_RELOADING":{"cat":"weaponmod","mats":{"Digital Designs":5,"Operational Manual":5,"Production Schedule":5,"Circuit Board":3,"Encrypted Memory Chip":8},"engineers":["Kit Fowler","Uma Laszlo","Eleanor Bresa"]}},"kinds":{"Push":"goods","Opinion Polls":"data","Surveillance Equipment":"goods","Smear Campaign Plans":"data","Settlement Defence Plans":"data","Classic Entertainment":"data","Multimedia Entertainment":"data","Cat Media":"data","Insight Entertainment Suite":"goods","Genetic Repair Meds":"goods","Financial Projections":"data","Biological Sample":"goods","Employee Genetic Data":"data","Genetic Research":"data","Culinary Recipes":"data","Cocktail Recipes":"data","Faction Associates":"data","Manufacturing Instructions":"data","Digital Designs":"data","Suit Schematic":"goods","Health Monitor":"goods","Carbon Fibre Plating":"component","Graphene":"component","Titanium Plating":"component","Aerogel":"component","Combat Training Material":"data","Combatant Performance":"data","Epinephrine":"component","Micro Thrusters":"component","Evacuation Protocols":"data","pH Neutraliser":"component","Weapon Inventory":"data","Ballistics Data":"data","Epoxy Adhesive":"component","Topographical Surveys":"data","Stellar Activity Logs":"data","Spectral Analysis Data":"data","Transmitter":"component","Circuit Board":"component","Recycling Logs":"data","Weapon Test Data":"data","Production Reports":"data","Weapon Component":"component","Chemical Inventory":"data","Memory Chip":"component","Reactor Output Review":"data","Ion Battery":"component","Micro Transformer":"component","Electrical Wiring":"component","Maintenance Logs":"data","Micro Supercapacitor":"component","G-Meds":"goods","Motor":"component","Pharmaceutical Patents":"data","Air Quality Reports":"data","Oxygenic Bacteria":"component","Troop Deployment Records":"data","Gene Sequencing Data":"data","Clinical Trial Records":"data","Chemical Catalyst":"component","Surveillance Logs":"data","NOC Data":"data","Radioactivity Data":"data","Circuit Switch":"component","Settlement Assault Plans":"data","Tactical Plans":"data","Patrol Routes":"data","Micro Hydraulics":"component","Viscoelastic Polymer":"component","Electrical Fuse":"component","Weapon Schematic":"goods","Compression-Liquefied Gas":"goods","Tungsten Carbide":"component","Ionised Gas":"goods","Microelectrode":"component","Optical Fibre":"component","Chemical Superbase":"component","Audio Logs":"data","Scrambler":"component","Operational Manual":"data","Metal Coil":"component","RDX":"component","Risk Assessments":"data","Optical Lens":"component","Chemical Formulae":"data","Mineral Survey":"data","Electromagnet":"component","Medical Records":"data","Biometric Data":"data","Chemical Experiment Data":"data","Blood Test Results":"data","Extraction Yield Data":"data","Chemical Patents":"data","Security Expenses":"data","Atmospheric Data":"data","Mining Analytics":"data","Production Schedule":"data","Encrypted Memory Chip":"component"}}""")


def norm(s):
    return re.sub(r"[^a-z0-9]", "", (s or "").lower())


def canon_mod(code):
    """Journal mod code -> plan mod name (unknown codes come back as-is)."""
    c = (code or "").lower()
    rules = (
        ("headshot", "Headshot damage"),
        ("accuracy", "Higher accuracy"),
        ("nightvision", "Night vision"),
        ("melee", "Added melee damage"),
        ("shieldregen", "Faster shield regen"),
        ("jump", "Improved jump assist"),
        ("movement", "Combat movement speed"),
        ("suppression_unpressurised", "Noise suppressor"),
        ("suppression_pressurised", "Audio Masking"),
        ("backpackreload", "Stowed reloading"),
        ("stowed", "Stowed reloading"),
        ("handling", "Faster handling"),
        ("stability", "Stability"),
        ("clipsize", "Magazine size"),
        ("magazine", "Magazine size"),
        ("reload", "Reload speed"),
        ("scope", "Scope"),
        ("range", "Greater range (Takada laser)"),
        ("radar", "Enhanced tracking"),
        ("tracking", "Enhanced tracking"),
        ("toolbattery", "Reduced tool battery consumption"),
        ("reducedtool", "Reduced tool battery consumption"),
        ("batterycapacity", "Improved battery capacity"),
        ("improvedbattery", "Improved battery capacity"),
        ("backpackcapacity", "Extra backpack capacity"),
        ("ammo", "Extra ammo capacity"),
        ("sprint", "Increased sprint duration"),
        ("footsteps", "Quieter footsteps"),
        ("o2", "Increased air reserves"),
        ("airreserve", "Increased air reserves"),
        ("armour", "Damage resistance"),
    )
    for key, name in rules:
        if key in c:
            return name
    return code


def suit_base(name):
    n = (name or "").lower()
    m = re.match(r"(.*?)_class(\d)$", n)
    return (m.group(1), int(m.group(2))) if m else (n, None)


SUIT_FAMILY = {"explorationsuit": "ARTEMIS_SUIT_GRADE", "utilitysuit": "MAVERICK_SUIT_GRADE", "tacticalsuit": "DOMINATOR_SUIT_GRADE"}
DAMAGE_TYPED = {"Greater range": "GREATER_RANGE", "Greater range (Takada laser)": "GREATER_RANGE",
                "Headshot damage": "HEADSHOT_DAMAGE", "Higher accuracy": "HIGHER_ACCURACY"}


def weapon_family(base):
    if "laser" in base:
        return "TK", "LASER"
    if "plasma" in base:
        return "MANTICORE", "PLASMA"
    return "KARMA", "KINETIC"


def step_recipe(inst, c):
    """Recipe name for raising this item to class c."""
    if inst["kind"] == "suit":
        fam = SUIT_FAMILY.get(inst["base"])
        return "%s_%d_%d" % (fam, c - 1, c) if fam else None
    return "%s_%d_%d" % (weapon_family(inst["base"])[0], c - 1, c)


def mod_recipe(inst, code):
    name = canon_mod(code)
    if name == code:
        return None
    if name in DAMAGE_TYPED:
        return DAMAGE_TYPED[name] + "_" + weapon_family(inst["base"])[1]
    return re.sub(r"[^A-Z]+", "_", name.upper()).strip("_")


def plan_mod_recipe(name, family):
    """Plan mod name -> EDOMH recipe name (damage-typed mods take the weapon's type)."""
    base = re.sub(r"\s*\(.*?\)", "", name)
    if base in DAMAGE_TYPED:
        typ = {"takada": "LASER", "manticore": "PLASMA"}.get(family, "KINETIC")
        return DAMAGE_TYPED[base] + "_" + typ
    return re.sub(r"[^A-Z]+", "_", base.upper()).strip("_")


def recipe_label(r):
    m = re.match(r"(ARTEMIS|MAVERICK|DOMINATOR)_SUIT_GRADE_(\d)_(\d)$", r)
    if m:
        return "%s suit class %s→%s" % (m.group(1).title(), m.group(2), m.group(3))
    m = re.match(r"(KARMA|TK|MANTICORE)_(\d)_(\d)$", r)
    if m:
        return "%s weapon class %s→%s" % ({"TK": "Takada"}.get(m.group(1), m.group(1).title()), m.group(2), m.group(3))
    m = re.match(r"(GREATER_RANGE|HEADSHOT_DAMAGE|HIGHER_ACCURACY)_(KINETIC|LASER|PLASMA)$", r)
    if m:
        return "%s (%s)" % (m.group(1).replace("_", " ").capitalize(), m.group(2).lower())
    return r.replace("_", " ").capitalize()


EQUIP_FAMILY = {"MAVERICK": "MAVERICK_SUIT_GRADE", "DOMINATOR": "DOMINATOR_SUIT_GRADE", "ARTEMIS": "ARTEMIS_SUIT_GRADE"}
EQUIP_LABEL = {"KINEMATIC_P15": "Karma P-15", "KINEMATIC_AR50": "Karma AR-50", "KINEMATIC_C44": "Karma C-44", "KINEMATIC_L6": "Karma L-6",
               "TAKADA_APHELION": "TK Aphelion", "TAKADA_ECLIPSE": "TK Eclipse", "TAKADA_ZENITH": "TK Zenith",
               "MANTICORE_EXECUTIONER": "Manticore Executioner", "MANTICORE_TORMENTOR": "Manticore Tormentor",
               "MANTICORE_INTIMIDATOR": "Manticore Intimidator", "MANTICORE_OPPRESSOR": "Manticore Oppressor",
               "MAVERICK": "Maverick Suit", "DOMINATOR": "Dominator Suit", "ARTEMIS": "Artemis Suit"}


def _strings(o):
    if isinstance(o, str):
        yield o
    elif isinstance(o, dict):
        for v in o.values():
            yield from _strings(v)
    elif isinstance(o, list):
        for v in o:
            yield from _strings(v)


def _equip_family(eq):
    if eq in EQUIP_FAMILY:
        return EQUIP_FAMILY[eq]
    if eq.startswith("KINEMATIC_"):
        return "KARMA"
    if eq.startswith("TAKADA_"):
        return "TK"
    if eq.startswith("MANTICORE_"):
        return "MANTICORE"
    return None


def loadout_to_recipes(obj, known):
    """EDOMH loadout set -> ({recipe: qty}, [item descriptions])."""
    ls = obj.get("loadoutSet") or obj
    recipes, items = {}, []
    for lo in ls.get("loadouts") or []:
        if not isinstance(lo, dict):
            continue
        eq = next((x.upper() for x in _strings(lo.get("equipment")) if x.upper() in EQUIP_LABEL), None)
        if not eq:
            continue
        fam = _equip_family(eq)
        def lvl(v, d):
            try:
                return int(v)
            except (TypeError, ValueError):
                return d
        cur, tgt = lvl(lo.get("currentLevel"), 1), lvl(lo.get("targetLevel"), 5)
        todo = []
        for c in range(cur + 1, tgt + 1):
            r = "%s_%d_%d" % (fam, c - 1, c)
            recipes[r] = recipes.get(r, 0) + 1
        if tgt > cur:
            todo.append("class %d→%d" % (cur, tgt))
        for m in lo.get("modifications") or []:
            if not m:
                continue
            src = m.get("modification") if isinstance(m, dict) else m
            name = next((x.upper() for x in _strings(src) if x.upper() in known), None)
            present = bool(m.get("present")) if isinstance(m, dict) else False
            if name and name != "NONE" and not present:
                recipes[name] = recipes.get(name, 0) + 1
                todo.append(recipe_label(name))
        items.append("%s: %s" % (EQUIP_LABEL[eq], ", ".join(todo) if todo else "done"))
    return recipes, items


def resolve_short_link(url):
    """Where an EDOMH short link points (edomh:// is not a scheme urllib opens)."""
    import urllib.parse

    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, *a, **k):
            return None
    op = urllib.request.build_opener(NoRedirect)
    req = urllib.request.Request(url, headers={"User-Agent": "ed-eng-live"})
    try:
        with op.open(req, timeout=20) as resp:
            body = resp.read(65536).decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        if e.code in (301, 302, 303, 307, 308) and e.headers.get("Location"):
            return urllib.parse.urljoin(url, e.headers["Location"])
        raise ValueError("link.edomh.nl answered HTTP %d" % e.code)
    m = re.search(r"""(?:url=|location\.(?:href|replace)\(?\s*=?\s*)['"]?([^'"\s>)]+)""", body, re.I)
    if m:
        return urllib.parse.urljoin(url, m.group(1))
    raise ValueError("The short link did not redirect to an EDOMH link.")


def decode_edomh(text):
    """EDOMH link (short or full) or pasted JSON -> (kind, payload)."""
    import urllib.parse
    t = (text or "").strip().split()[0] if (text or "").strip() else ""
    if (text or "").strip().startswith("{"):
        obj = json.loads(text)
        return ("loadout" if "loadoutSet" in obj else "wishlist"), obj
    if re.match(r"https?://(www\.)?link\.edomh\.nl/", t, re.I):
        t = resolve_short_link(t)
    if not t.lower().startswith("edomh://"):
        raise ValueError("Paste an EDOMH wishlist or loadout link (https://link.edomh.nl/... or edomh://...).")
    kind, _, data = t[len("edomh://"):].partition("/?")
    kind = kind.lower()
    if kind not in ("wishlist", "loadout"):
        raise ValueError("That is an EDOMH '%s' link; this needs an on-foot wishlist or loadout." % kind)
    data = urllib.parse.unquote(data)
    raw = base64.urlsafe_b64decode(data + "=" * (-len(data) % 4))
    try:
        js = zlib.decompress(raw)
    except zlib.error:
        js = zlib.decompress(raw, -15)
    return kind, json.loads(js.decode("utf-8"))


def parse_export(text):
    """EDOMH wishlist text export -> {material: required}."""
    req = {}
    for line in (text or "").splitlines():
        m = re.match(r"^(\S.*?)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s*$", line)
        if m:
            req[m.group(1).strip()] = int(m.group(6))
    return req




# ════════════════════════════════════════════════════════════════════════════
# Ship engineering
#
# The tables are EDSY's eddb: ships, modules, blueprints, effects and
# materials. Who engineers what comes from EDEngineer's blueprint list, with
# each engineer's system.
# ════════════════════════════════════════════════════════════════════════════

SHIP_DATA_B85 = (
    "c-q{(Ym?hJk}mvL82)m0BkTwh7fGIPuAA*0d)mk4arf@TMg>b^mH3u!OG>t@H~in<1b72TfJi`;cIQOzPIr-FJ`WO^2_SL%?-%J}"
    "asT2k|NY{7nitu2^WrZr7-6r;n>Vl7i<d9f+r?p(iuZ9GzZU;~SZtCtJbCe9v%mY2?vgA|^Sj&Z&osWfTqQ-p#b^8Ho%l_bJgg7!"
    "_guVq@t64Ji#*w9n@4!{79LlU-X8Yb=q5{7i&vkLY_m@{$!4BLf8S(#N#U^Bzxd1Muv-0kDQM6>kE?W_WUF*>d&nP>d3rlfHXC5|"
    "HQPL^Y=DE2%ZHXrEh(x*MU^ZA5rWeP!|CH9R38*agW_mhhSFd-8U#n<DwGDt(TH(0t^;Whm#+|~uaFUZg~YQyk9UV8Uu4PV=Jx7h"
    "yDj#$VpJ**1q217M&7qnYC+LW4iBQ+W%jU-uJY`A8dZV~j0jFK45ye-ry&Hd7-Clp8BsA5rx=P;OsE?ZidPJ^D~67!7=}{}!6_y*"
    "un>k<46`eSji?xoQ%sCgOmL{<c*StLV)%H9p|0Rdoxzum5PT`Y(O@_lp`nga91V)2aT!cw(&usgbN5MhFmLzCeYVPq0ZQplGohQ7"
    "5Qt0jY@KfQ$twCiO?KN&)JisRVmQ?hoN7Wt3*|T(F^<M{Fb$6y;*J{P<J1syxiWLQG8@5_8NtzDI2xg@%qWfq#nA|LWyWwc2#!Xm"
    "+c1u!5#wltx{ZOwWs*N`za;Y~>xg5XJI5PRNF=00|8kk^{t}UYHGs!`@NJ%N#Yp~hzTG~ILgnpdpS^12Mm=V+k(r}*xYKj_2%gIc"
    "jt0Zg2=!b}aWp87MyTg<hND4nG(tU>a~zErM<dj8Cqd3bFwS#>cOH{lPh8G3aXQar1m~F$91Vt}5$Ze>ilaesG(w$c!f-SQjz*~S"
    "OgN54jH40iJX4p6PMsz?9l=DW1V@A6XoQ;Rl;UVm9F0&DoiZE^f};^?qEn8e5#wltn&`}BqBEz7&PFiN8NtzDI2xfQI-@um6h|Y}"
    "L}v^~gWza{n&^z<Xv8=gp(gr<64K-G>9E>oSNV36UT!!0e7m~)4MxoXwcQlf#L;>+cjk>+G113ty-W8|1+X%Wy@4A;aQh?OY>#3k"
    "1mO747{TXLwgCuh8p+B?G3Zi6BxS$CF$=FnZ+5=5NGXEbm$aB4(xZ5lB9NRyEX$h_-m+MjjtGj;RhW)=n6<|!PS;0RJCE_qz7gwS"
    "U*l#O>wkKRK75G08Jaq$eTEQ{#iEB~W$mwO6fND=Mv4zV8qANP_+1{ukGwW5^|(2ttK0c@yR)wKcqp7JJ%o@*N-?1lBr3z8USLrv"
    "5|v_5FR`c$iApf2S6EbzM2#`1*GN?2v?k)PCK6yxgdkBF1{G^fgd$NX1{G^fgdtH01{G^fgd<U73@X-|sMDIL!<uM-HBo{@Wf)Yf"
    "HBpL0r5IGKHBp8{B^Xq!HBpX4jWMWLYhq4oVh(F!0oKF_5|v?4vDU;W5|v_5vDU;G5|v<3vDU;m5;ex4Vy%fgt%*CVi3eB{CrDI="
    "LB(1Vr$|(aLB(1VXGm0nLB(1V=Sb8TgNn7LiPM@U4r`hOSkr_cQ5gmmYfTf1M5P#1tTjy-5|v<3vDP%<NYogEinXSx)0(CZYnldF"
    ")07}l83q+=O;d_Qr5IGKHBA{3m0(b@)->fv)EI+`wWgWVnr04bngv+Xj37}N1{G^fGm1o|7*wn^%@`7uU{JBvG~-Cr7=wzmCiBjs"
    "hYYseJX^C(xii^Ri!cEiirLBa&bJ$DMr5Pr-7F~)DFKn`CFXrZ{n9f;=`T>Fr#L{00KCKj;?+%E>ZZr4o8d}N5T(CDm7e1OV+7ze"
    "4iK+y?ou~DR^3xPnW>A+^hh$q6==wCpdr42#u(bP(q9Uyb1|J~jdXKcv{5KjVzxO>4J3#aL$SIDW<`ToQ537oU{)-M6+yAO3TDNF"
    "Sj8w-*P*Nk&b=7Iy-+O~p*TQ_0KCKjdipbU`7<5EpD77q#Zat*{h87rRusi5*q<p2VntA_g8iBDAXYJoRj@xZoO=<3d!f2YgyR5X"
    "1mHCe(9@r}%b)oe{>(`bD~4hf?9ZGAv7#te!T!uy5G#UW73|NP2eFD#tb+Y{>S^s$m$gsFu=XhlV#QFbf~|c@gIG}%t6*!NvLIFj"
    "#VXj^r#y&NjA9jP?bJ2cqr-ze>O0t@&cU8Yf_=@CP4O^rWX{7LG2WBuv|1ES8zhh%!;!l<iX06jM{(pXk0Qqc$q^j6tE0&AKyopT"
    "-1RZ!2+ji;!UIv`K}vCe6ajdN1N3%z>U4QJmdjHTNRHvi9p&<r29l#Va!0v5Wr5@fj@(f$PkA7@7)S0XmuEN+BnS^g4H+rN0mcZx"
    "YaF1r%X6p8^RZl>lR$C|NA4(>=QNNU#gRM8<v9x^M{wkha(T`J$;CKwN4fme+aab-hnSA#5K|IJj^W51<q%UENRHyj9pw;H7D$fZ"
    "$Q|VnQyxez#*sV5A((66$%Y4>%y;0)oC8ld&Z5}Kk+XH!xkHRPTQN92kRVzNMe8D*77e0BQM4|@X|W($1V!sAoE8tF6{Bcf2h$=r"
    "A7cm~Lk%q%#Q{<T;3W>w)2XS;sp%+AO-T?fhN2bj)RYF%q9|J7PEA=5ErOyI?$neA(TY*D!kwDoe2gG`3^jOU90wR90IzX?o=(kO"
    "PR&PgYEFV^F%+$Er{*+>7DdqtcWTapXb}{xaHr-xh*pfE74FniPm`azOny3w$xlfTEry~MZt_zaM2n(mg`5181<@iXTHz)?<w3M!"
    "6s=&BcOD5!9OrNn<dLB4Uk%`Xry2%Qah+;tW@g$na(e~;O5u?2!O<xk7M{5$MSEw2E22$&hz}oz<8yHYAL_%0;`m%1!H4<qAviu)"
    "NATf3d}17*>u^2<XV1iG&tx2XCd7vi!|^%7o(c8gLvehLuxG-2_z)bQBkY-QA3iaT&k^=aarR7|_DsjIXG(ndFdUyF?3q#@J`~62"
    "2z#c?hY!K=Il`VP_u&)c_#9!+3}?^GY0qpNduGIk55w^}!k!uR;X`qJj<9FOeE1L?pCjy<aUVW0j!(EfPn^>{aJ=C5ki-3V*={+o"
    "p=^1NnCp3;?B~nqB2SYi+_cxkIo)HY$8hv6j-p3{=}{cL%cJPAV0r{c@9HReJeXdLqj!B2y*IHBJsczDT1cIPfdCEgP3rVbI+kxz"
    "5=@Wb=pE&olm^qIIC@9<CS}3&2#(%SzDap7y%<ODDBt7(uECwI!N+n9PJ-z%9KEAlgVSJo6i4qU*WfIe9>LK&$~8C-rWfPr9pxI+"
    "0N0p0U1K_yYfMQnJ%*!qlxs|BFg=Q+ca&>PSuj0<qj!{ROnET97)S3I*O(#(JL0+q`}shKF-|E0M~8URVJJEmVRWcB9g3oJ8AgYB"
    "(;+B2S7CIxH=P(o=Q@ZE^)O}XGG%(SDO2K2hoR_%nKGr`bSR2Wm?=}{O^2Z9gqbqs-gIIVoiJ189;VD)rp%8vWlp^5Fch6IQ|8p0"
    "4n@%kGiA=a=@1m1FjMB-n@)_P6K2X&4^y7HOnG{=DNl(v9fqP4X3A6QO^2fBgqiY`dD9^%I$@?f<=%8+6rCVbo;mwFf8RWPON%01"
    "L7zTN^7&FFQ=ob~<#!l5Z=7_l#DRVLWSwo2!4t|B2xc8wD1tPEAaxO>;}PT`1i6bKACKTPgy7Uga5@%2YP`Y-X4>FdzIW+HT%b0v"
    "*sOSTjvPx-Q6tO9AogN#cMGN2JbDuOoM*)vp3fr;CF-RVis5qUrxe3Yc|#2DZjxf}N#i1W^?RCpPf;3SUK$}7Dp!6Q;a&`441;Sg"
    "1_bFU#NjF=*i{J9RS3>i$Ox`tT1z)TiD9^0_$h^YF`yU*m!1rW7lT1(CC57}VO|;`7%G0wO1Kw;7{kENSt-(4sl!=mu(ML6vr?S1"
    "(h;1M5-+7N3>QCVrPPZ7#W1+^WI((a3_2@4-dQR0(g?v&@pD$ny%@w827b=Ukj}~+&dP$Fl_8y#;hdF?;H->zDTQIU_&F=1UJNLP"
    "!KEhy;>BRlS=sT<%9xi%2!@KEvoh|*AjUB8b5@RYR_<_C9_*|f>8u>*tb7D#<-|)V48z6GSvmD$Krsw1JsA)$27}JZk9Stiyfi{E"
    "RQ#Nkb1w!lhJl~6PLR$zaX9NF*jXn?XPw}jbuxmpPKcLM7>0|VvrecN1BzjA>B)e2F&K2#$??uQVO|;`7%G0wI^kXnVhjU6XPqLQ"
    "b?R`|X|S_Sk<L2BIqP%;XPpu+r7#Q^KWCj%F9sCD;L?);@nSIOtkdJ2b;`UnLNHYPoOQ~*7{nL`e$F~WI_u2gtg~QeogtldhI7{0"
    "2+leqUP@sYE`H8Bqh1UshQXyL1LDPC&{=24JL`;jX@p>?_&Mv0dohSH47{8*w$E~2rmNLOvU##ka?bCuvz$U!B!rn55FZ8%#o)q^"
    "0rg=(Q4B8q7%(3O1jXRWj{)~#5Th7edodt5OC&B!B*B(Qhz|pXV&G?qg!(X`C<cC(NSF@;f@0ujiG=$wh*1puERo_Yk-99A23sN}"
    "J`5O&fuAK(>cfDd82DKtWj+iDih-XcQtrbbMltZSM253O=CVW<Y>ABcFkmPKewN6n4+Dx~;Ae@9`7j_T27Z>vxDSIE#lX)JO{?{`"
    "^Cu8>xn1uLdvQkkKG`gie4(9Uk+{1C)n`#9FRBHaSj0{iZx`Q_%{=vGQGbSGfvOGe@=6};mE16pI_%Q?GCyQR`nD)Cec*(t2J!t|"
    "ejl|0dbmC%XQ-0<MFUQK7*G@gzi7aj4+DZ?;1>-z_hAsD82Ckl3C;s1E)SRld%%SFFkmPKewH|)J`5;|fuAK#m=6PjV&G?q6Yj$x"
    "MltZS#3{}ar!GsJ23z8k_%L8727Z<}r9KQOih-XcPMHq_f@0ujiBs;wAVx9pv&0$B5@#+;oCRCrjQB8MC<cC(IHNucD2jofCC-=+"
    "1A=1UXNfcJ!yra6@Ulb#!^R$icL(TVXUV4g{7af`9=32Y!#Wl0Y^lY3=S(fua_fA%COP^H=Q$^jsfi;G<`|<mULVhq1n7~t^hn0l"
    "BjLduV-&{`^hg8rNL_lQ<LZ&}V2&}0;|O|W0eWOEJ+g82$apZv7{ze}J@NoOa+e<YxO(I~m}89Mc)T8+mlROP%>Wd6Nx`gt6#z3%"
    "7k%FTNb}t)(c_%j)tc{i?p<C&O7vNXG2+@Qri<?h+|<MS=leWcL=GYZs{n@Kae-C<#o|&7?j;(RVR2D<ze3}3EN+a!y~g5Fw}DfK"
    "fzuEJr+5RWp1^(vP6<{448sF$;FMx<QRPP)IAvH|g26=_IOSN}7=w#8a6@t5!#mvAWQiD?2x-X1j17&M#%0wyfge3*B{4@dU?I_f"
    ";iCcb1on#tj9?Xj;(?9^jAC&q1{WO-7{lTc3@$nvFpkBIF}Ubxz&)cujPkqdz-Yh&qk%W8uxP;D(SSRm0S}1=93KsQf&HQZCs+kA"
    "3=ecP;1r8XF}Ubxz!?^oU~tjVfO9NvjKM`mgNfU~Ck_Ljgc$e)Z{QP8U_S$&5Uc_ih6mcfClrfIF}P?0pD-*g!Qi3|e8RD~F$NcH"
    ";8VAOPaOt64KeU3-oU4xz<vfkC0GS83=gz{Pbn6cVsOz0K4n;3g26=__>^ODV+=0Zz-Mj)pE(SC7GmHtyn)X=f&C18Mz9KC7#?T?"
    "pHVC>#o(e1e8#Z21cQq<@EOPA#u!|zffG{#`g-#S_qJP;&wFPI`0Fx16tL>BFapLH!0xUo1nTu>SuTG3oaQk6Sc^ZRK`I1Oc7|Ya"
    "fh;@408#|tB@&Qf00{!{3JJ(DfH4B_8V5*+?UxSQFZH)yI&8lbVZU@F`=ta^c7|Yqv|mawfD{3Uv|q|FfCK@Ev|q|GfH49PX}{?7"
    "F>xho$?@r9;+;MYWfhb#B5c^%*|4)Se`jX|1IQ47NDpHa14t2oNDpHS14s~nNDpHi0~jL!ksii9JuF7qa$ri9@IVjqW)<dPeAvVI"
    "u!nJf592ZI0e*V=@Zs%awn{Iy+hPR#PfyW@50R7@Ns)uCDkm5fFa!mp&vS|aqzFKy&vS+WBnUvH&vT9ej1hoHpPvky@nqPHCjMqT"
    "As9f007M$igkk_G0uX656NUjK2tcIKOgIKGMgSs>W;$#%(_y2T`Wp>griKB$dzUBQv;FgLyM4BXjcp4VApK~RA+Qn@HIfDc;gn$X"
    "!4O1{Ha(>nK#BlF+VqrR00{yRY131V0gMrVNSmGw+w^SMrf2>(JtG)Eh5$qw&5U9IDFP5_G&6<)BnUvH(abmoFh&64jE0(Wg6~0c"
    "zR0uh_PpRjv2f<-ZgTjySfTr{kFJC?BYZpr|J!%i;k$&@wS!Ey{#2rWxxM`DUrmGvRv!$dj|)$IkN|x!oIWms^g*%upeTJ@dg_A)"
    "=!4?)aT%l!hSdi_>Ep^%A1pv01gDRyAboJGK4O$Uu08d^1N0H&^l=@c59*Gm)D=%@cs!+E@sv8_DLpoxQi9b7L+Qgao>CH^4~El6"
    "P&}m+s}G9Ohi5#cG(aB|r;ng`N*Puk1f>tpcuHA-J_t@9LGhGwtUh9tK0M<o<pKJLary{~r|3Bo>YAOP$IqEi?>UoDRzVqE%G`|)"
    "b2UCJyzyaPjSq7+KJ3`WhY_qk7)l?WjSnLM`d~PH1T{X4V)a2$`tWRg7!A+|#pxrc@nH<B4}#K%XXC?IfIbLLA3==|<5+#fD1CS~"
    "K8y$GBgW|?sPW;RjZcgU^MTWelm|9G-mJnJAMS2^xU2Eu;f)XXYJ9k}@!`idKAd3n!BG0}Y<xHg&<DfmBdGD=6sr%4(uZf`!)bs%"
    "C{7<ijSpv7eGrsBJR2X*0`x&}`Uq-#ILGQEM(M+|@!>o`A2CiJL5<JE9Zx5&csdD>rxUMuI&sF+$+7WtLa_Q^D1CUw(+LUC2gB(j"
    "D4tFzRv#3l56^fyp#l1!IDG`g(+R`sgP`=`8BZrHKpzCBkDz!u;aGjdD1CUw(+LmIM~u@)P&}Qw<LT5DPp9GWbm|pPr_OjfJvN?B"
    "305Brr4P?|Iwb-6U^smQ#nUOp>Vu;6;Tcb-G(aB|r;ng`I%QaW5R^VV<LQ(I=!4+&5fo3S9IKBQr4P?|I^_ZSh;jM|il;NLfHrdm"
    "wArx%ZDv?v=O&~)zZdI;;XwZGk~<X7a@AdVCcTuVth~Fqy|S|=0cvD8dO>k;Mgs^@9HF2<G-CmT2#!!tB$)94LNSg|h$}MFm1rNc"
    "hZL-Fx6Svq`_SgA!g(E<5EE5$OvnU{%rM9ocw~x3rWoW)JTgNg6Abbd9+{(&V+`^&8krz0j5sWe1X&m%Xk>;###<PnXk>~(##<O+"
    "Xk>yx##<QSXyh1!jJGg~urTVdFdAfGl%SCr1{rT*l%kO-1{rT*l%bIc1{rT*l%tVj3^Lxr&`U{}YtaTfeklp_UP=<mDrh#3F@!rZ"
    "hdZ($cVq;O%rMA!cVrZeOfkrKcVrBWOfblJcVrxm9Al92?#MmeF-94F;N&{vf$r$dD$E@@!X3H89eI#Da)L%?7-YOVa*9T#7-YOV"
    "a)w4G7-YOVa*jrhG01p#oFFW0;;^tukcCYM8ku2`@fJ3rXk>~(##`8gp^*s&8E;_|jz*3#$ao8zA}nm`u&`;6g-r<>nPHIe7B;15"
    "WQsw?TiBGLkqHJFZ(&o8MvgJacng~$ENtemuvw6W%?KKqVUY0_Hlt`{ib2L(*o>i(2?iN&VKa_Kjxoq+3v*r|!yFgLFysX?@x+kl"
    "HS|$0w|TxTvhC(`zTG~I!sYE|pS^12Mp$aL!!xhoUfw*rKkT=;H4nX8IP=iu$%cwBBL~MpnmsO_B+SQYI!F;e#V`z~3s1#RKMoYb"
    ";nI@>^W#7;9IiY$a6b+x`?&VwK(LNN9F9W59fkNh3h^Wn;wXgpDTZM<c{&QAejF%<gQueq=Enh5H=d3{xF3fY!@<*0DArM^!%=9s"
    "qflQ*p`Ii{9EB1;#V`yfPe-BDj{{0Co{mD99|wZr;OQuo`*Dad96TKbJ+HxCGYI_nc@6G8uMx^BD3Qt;HmWd3RAJ#!h51Gm=1C$X"
    "sxacG7!)VZsKTfp2a4g~8C4kb<3KPRJfjNZejH*92hXU&J)=sD^54Me8O{TviZ`pUsKT*Pg*&1O505I`H>&uO2#G43_$h{AIC(}D"
    "PW?Dg3<uAs!kHfjg5ls9RXF$K5MwxaMwJQHQ6>&YnS?va#Me<Ko+LsXWkUQE!!VpY9c4oOI8Y1+Pe++BKMn-L!P8MD+>b+y;o#{g"
    "Q>>#*9gZ>$ca*8Gqf9+XggDBS_$h{AIC(nCl=^X?7!IC}GG%@o2!?~FqfEIUhZw`b(@|zvN0~VsWftxzGhauUd6Ecmlo|0;48w5p"
    "bd(wO<3KSSJRN1m{5TK{2Tw<taX$_*hJ&A@OiVL$x9O(X=7n`)&b>dRl3>CkC_IM1yFlSl6dpz3U83+93XdT0u26U!g%>06t}%GT"
    "VJ~FZUWl)~5Q4&E2t1U%5Q@U12t1U%5Qf4d2t1U%5RSr&5qKzjp$>bY!}dab?S&E)9z)=v?1fSk9!21x?1eHE9zo!t?1gd^UW~v)"
    "*$Z>n3mdi<=4&sEpzs(14`nZmqVOmJ4`nZmq3{R-4`nZmqwrz`9?D+0!(RBXy>MT9;RJ=p5O^qi;S_~O5qKzj;S7aG5O^qi;T(k*"
    "Bk)l6GI7|;WY}INzV<R9C_IM1L)puOqVOmJ4`nYChQcEVJe0jmI0`RD;Gyhg>adsTu)R!u?PW?(cnpDuvX?1E;ZX!0%3h`ng+~y0"
    "D0`W56kd$LL)pvBVK1{`dzty#%Z#A#7y=JvFEfh5qX;~dz04R2k09_+_A=urycmIpv6rbSKXG$NS6`FOlQlu{uy<xCgp5cCsn%x`"
    "!}9DYae)&DIKhE46F7B&QwKQ3fzM3f%mvOI;0y<DToym&E_Cid=Qwm~to4Zted0i$;Ls<=YM;8$rw;TfQuD-E@iQ0v%mF_``WrXZ"
    "{F`{D!++W?4yz=W+bJ%R=c{d*q^*JHOS7ZD?`{%#pX}vtbv*w1^&1`U{SJ1AER%<akI7*(U&66gU$f1#0(qFPTFBQ5<Oc;(2#9J4"
    "ebo5%q>p;NO6U80yUFI4;@4@uPLtx0r#%Ac+)Uu6CD6)>bYXoi#H4}uX|lh~Hczb*4tbvLdsLQ%TNy%DB!mqp1W3gFYDnPvy=*=f"
    "k4l`A%EYiqN}Nh{ad>=u1{1W!{cQJrX%75K#Yjof=T)*v_euU7eM^_w9PV6xpKKlzBb(TG_w#s+$^+Q^c@YmS-QDDAdU{n+PgMoc"
    "3e?xMZ&fBv1V!haGKGbwFvC%ZQ54>XP@tw*1D_Y`<nuP$?61;?bTdzFUarpQS)5#oi7GiQffrw22z>TB?&HHrap`JtQ5|9^6!E%0"
    "1UVG<W^8o~A_Ya2q<-nyYvO^<Fz6RP=+pz9V$d&r(3uB1!JuFHpmPuO7=wQ8fsSfXm@9s>al#}+w<w{E!XhL?wI~b~x<^wL^;A_5"
    "tw4RbS`_ALQP{C93Y+05#3%|uEsAqzId|;l=E$Aprja6`8`=~3>Fqq(YzCSWH6>zcPCg|Y*i>IY-?@}!f+u)*hJnBEgQs|Sih;lM"
    "gJ*bnf`PyCgXeho7z2Op1@CvLL7*GB4mB`(#l+|ptL<Uo@`{JzhubgI^L>9$o>IGxCPx3T5MekX7hyywo(RPexeO!1@I(lX$W<5-"
    "jwcf1h+GE|L3Pe1uCCBzoF2yn-8l<o6xP|8pgLz0R4-^WRZ&k>1<?xBm#cF&adpln$9B#pGaQ8&MIoqjHZ?W`dA3en4Z#zl9r$Yo"
    "I}LwN@;uoLw3Aa~8(`tUP#iA&IZ!+YisEqT&w=4N5EO?ie-0eaAx3ey_T?}$)x{s_rtY<UdLnlhNs-O_Y4@Mbs<_@P6UaL)A|Y^)"
    "Lp;Rc?(O2cloP_?^I=t_pa;13z{P?OYQj?uN=-O%Ne@?aH2=PN+H8MpZkLDs0{$(L@4gXF@UP+uiLKb|Ar<kr^svv972GFcq%w)o"
    "R4_bl)T~hXZFD2ELxVitm;&XeFK=C8a`z)~hDpU9-foiBvxNY`5@09-7v2OYmH<T&xb!B#umlK-z?C-vjwKMI2weLSfKi))z(ty@"
    "KPK?|yPNDM1f<(_vRWzd%XH=3D<Nb=Qizg}zj;w%#siq|vh{tk8V~ec4a#r@mGhvUz+cjOGf^~H@Cg~<P)&fK3x4A$_}3DYFn0}q"
    "N*CE-Z3DGzrx+?JVTdXo54Eae!V&t#qh8|_OsQMJax7uPv@F>f(l4b5{f-9ut_DS@7Y%xa(=LnM+I@epLt6Ge3@NvJ=8#djV_}xM"
    "jbp>&5E;Sc?=KE{vA0Fz10p_%?=8gzXyyZb2aVIdn)C9YaQVF77IR3^+^=B!<uIXX>?CAsC2UOIxs*}Y!<0C&ZGk!%yEOHfaI6jV"
    "W7q)^!-jNDCTN}G!EcaCClj>NM+C35P8n9~z0h_*gtj52Q;t?T8v7clbIQ>=9}l}yIYS$IH_9GX&RtQ18fSQoj|N>ToD4^JTX5gG"
    "BWu~wHy4-;$5Lw;-MK@V8MZF$U>LPV&|uiou*h%(wFb|fJ9rK%nQ(@My@P`X^22Vgt!Tv)Xuh^mnPBQ0uYwz7g%5{td-M**t!kWN"
    "YP=V~cJ9DESm6|<Wi;$HQppshWHc;R$EGfLPsiPGxpVi22UTq9g!ffE8fv9sMvU`Icb`FGx_L}tP5OPdv9Fw*JIAl(+|u=YyV<Uv"
    "BPk+kq(@SGKTTsiWBNEsip_bF=?(*jltfKaUUTOtv{cf?p~yBVP{I;pC@uML(t2{fY`oPJdr}IrCCYuYgrXE~OUyD6uP<boI2N)@"
    "hSbwrzw*Yg2gP^-fk7+A<&ksu2B=JQ46!=#@Gs`DWj3aNG3KKq6sIHni!pCC#h#Rc{EKlPEukod`<HX6q>pP2EtNEFYnynkR}19g"
    "TCZlNMo_h6IJiQqCEIO{ho6TWUrE%53&n5=jXm5W_Hc)v^D$!&XFfVYaXKRQaOSP1*ppIF?BU!;ODIa=v1fvFv5CXQCS$nRg!*uy"
    "7%rhMHt}$=iNl;HW4hRc`REA6=?E8_FmE-*o|J-IY{GrCgrXGeVzAcExEy}7*=}qJ#kuoX#q#^^h<s|Cwy&^kX~em6=DY{?t^zZp"
    "Iw~+*@^J2+gX)5PEy0LOi~YQnd!TPqqiJefSK}yX?`kxLLc5c>YfsGWX1>iAkrkV}>JVMhYj-75>ZrtCUd)|`u+^by`d!!R7+{qe"
    "yNQIp8nIwkZY?t6&|){^Hg_KTXHz00E+vkDRq8M{EpxhE9UhD2);h2L;ErCf<=|0XcVa1HY>Jr;t}SXF1>6*v*nw>k^eEucfMOCm"
    "HQo36hq?1GT&Jo{akZ;zJo1%?t_gGNdSv8E*`}D+QFbpjJh&r~Q`e^W*VXm7!0&2cx2nelZZyqMn!fu2`yzbN;j*OcA%kw7pz+G0"
    "bP^ky@=u4=KI?b*?rz0FFpnyYwYz(CUEbf6M^*-gDQpV^PiQIS)!d3p(Iu~!(R&i8KZ_hp4Abc<6I)2PF?i=x!Mhrm3<BFidN^=t"
    "_{J&qzV7?sZSC&K4Xc`PiUxMpx`hF<)=iV@hFZrf;RajnrfGFUwU3Eh)w`)_>8rmNYuAX$y+K`@nihkuM+B}^ZCVgzP&FF(8mnp3"
    "^m<>@-M;X8?wsi!R<vn?-Jt04a7#VoX8fj(seq~1j9>i5uw{MfoEz~WF*G+~Jalhr%4pwYk4souTkqC1<!K+5&eZWYNVCDYdzKxV"
    "Q`5Dx7U16Q*)h<`0J_+TcSOm{`gby*9t=WMfTA&R*Z;(!g-K8iOx*Q9!4y6e9aH~-B}XcrdN2r40gA@dUH?;u7N$WpFm>1e6jS(6"
    "bWHsRmK>>g>cJpH1sEE$*RkPTyiYJk(wuu~8%~*f^vZ#FLW<$E%d+Jcz%d&5?!$T~7R>n(xLt0c^>ff5xbhqNw&t!aUICQ8F(HGP"
    "uiNeF8?kn7_wEf;rJU&7cC|{M;Zo!s>?SmDh+{IfaJaiY+}|GZ2UzR7`;--{)M^O(wfhdR!~H8b1NI@A%f-XHRZ?Bh43dj%m70jn"
    "(8R2x&T*N2t(dXb7G{G>=(Sq2%z0I{W?YLZfMc6V-rnaIE4WJT7;uo0$fYY6@H4Zq7&44%$?f$JT=Yig)LHan&<D!iFkskPH>Ux7"
    "bO0X@?BJcnkd?4HN17Gu%Vquu$5AX7_TaT&BQ9bCQQ{cqr96Vh8pwdo1WCu9C>Vv$*P4%SPzxmF9o2|`R69AfMrr-l=>1`xZ0@dq"
    "!toLFeKwS4^Q6>@9MBai&YHNmw{H&zT7rvnqe54;VCap@W9ZW_X;$XNMJ?KHtIXE<&K+f>yhsxWYdq#p$z%VF_F2sA7v+x4thqDS"
    "lOp$4T8yH09jr7StTb<Cfl4E>VT%3gu)crD^0e|vnS!$QC~{}ls*)meP(3FD{C<-zkNp`3{5DOWU=GQ}VdAR;bK~yj)8_aG84<5q"
    "F+`x;8HZg2(A5%zj;a?z`kk$-{IGc%iG=WqSMLGST^-!JI$*$76kAV5Utpw~g1hG1T?#|CMRap}Rd2I2G*N_jS?<vEl$#sUbZP8k"
    "y8TgY?z~yng^#w}5O9>?dNkj})ku;tnr{-&e1|d%ZHc(I(qa^~;O3j~V5NC83sf2<)OMZ4+xa|&!%Y%#LA`aWdE&e$tP~b0(t74j"
    "DZ!KI?*~qtS3Bc4Fh35)Fo+=2gh3oD!w4PLjhElb#N=BzsB1nri;W;v=6EYcWxjKemq&o2t}sBy2v9U2K!q|3^)=(pbBl@fwt^?_"
    "t>6fI;@<TZqqGwoBPkEAH*aQv^@f|{pE;)2XI^vsbY|G*H)E!p@s}i9Jszyf)$&K@cv(n@-W__YDrU?yjL`A=ZGsAD>!l6=G8ABc"
    "fj<HkCV$dAOT;ABdJTOrI}MNU##}*!jS=2hKzIvf7V0M4TWK+hT5xP(JXmSo%mS6>T(#p9R)$vX81Jf_@%T-Duv2$XzHal~=jWAu"
    "CG39ZoH`XU(#1BCa(aHoi3fZ?((HH6sZ$3&^}z3StM--_2M_NNX1L3l`50k_2ZWhWW}zO#y_FWDs0D`^&V!Za%`8x96H}h&W|cgB"
    "+U9T%g8kgwpYFCiU2pe-$O^7!O(P-HKE*dNO<XBF?1$QpM&xTn#4ri|_G>54q<1;AbKHT^&$Tm^(VV9L_K)F=5Ac~7_*hqn_qfdc"
    "xX3lF=8X}viD{Aiux@aQQJ1Pa^<h{qZ`TJ-86A9w4yF!#`?1d$0*KmpS2LM8m}p*uHVr>AwcGGF2-9#7TKf?)+euBxu%*C32*>6I"
    "W2_Ac?o&m$`nkbaYej$(d^9VQS3{Lz$r0g$86~)2W}!0oqcZ5nri~win!%~%(j$~nO7Ysjsp8Tjl2M9`WMTODKt>rdkolR#RY)A8"
    "%p;EZdCXNv7&C3x8Rml{bL|nuDCZvagR7itd=Q(Omc}W0?%`dT>CeJ_7D$=cwm8Z(Hk7}QZ@tjNO5oZ_;9W&vGC>fqUaVmyaN{IU"
    ")c`RbmvAWd&E)4XBZceDpU-fm;b5=?3dAr#NTCxCr}Q^#sYe|rRKo3pg{f&VL!Z=`gQx*cwW2({#l)#_j~IsCg)k3y8J9ujFObv1"
    "`-=~QYplbV_R-ra!4NeIck?=22b6l$!KehPDxl1x3Oop0A!}e}nh~j!BzNy1b``F6<M9!{pim05)yB-Uy1e01YQ?o12IzRKZ>(ng"
    "%7x6iiO|GO=oY?OIF(c2*+_wQ<rv0DHs#oxIGc8Ee6&-W&SZwu&H$YPPsgI3iVU0z;Zs$nXr_{}96N)oD-!!@=0t32)etWiH<EEr"
    "4kCTr)D;-^aU-7{o{!7P3HNp^A4=B&o<-i6Mpxe;Mcv%^Fg&x9{zS~}G<5z3SIt9TX?U__W*UYM*PNlfdfYi1OmxLj>gDn#HU*x|"
    "u*Xy8ZA2d0xeBl$Q?_6z26?FG$~y#6KZ7=KK};5U+4CFIhKf&csrB2{YWw^i=6#U+DUu~-uLlT@q~u75Mov4uG3{T#ag321uaD+P"
    "{PjrOdL*Ojk?>HCF_Po)dZhk(q;5UZQT0f9D90Gd@pwHle?2m{9@(gRWIU8(jO2K{9=X3Bxm%BXR6TMY$}vWAJW`K9vRGz2K~iUW"
    "n=R7cv&}-b+{&{b^|NBN-527M`F6eAZc-ugAMr~f|B1_g{`2Jv(dzEDS@l*tf&Wf(xZxQd=s#U&s|?l%Ji`n4>#!Gpia%bzeEpxl"
    "N<cwGfc_Gt5bGlZ0rooX?C5C8-@VPDxN!eco-9)Job>s<axR8YMXS^DuToU`-+HYIJm$drl)?QDxwdrtNJQ>H{E~`&vftCu5IcEV"
    "i%!XCcr?b~#be+Jv)4;^xrL4WV%_}*^}J|!7RmLyAM6It<UdsY!#W0E*|%==<p+(QjB5C8G0tQ7eY{f}ejoAFhHug7$qe6uH=5z="
    "7IVGc!TjUhR{@b5R#IQCvfXYd;7{Nm4*$si?byHY2{3cr{--ae@Z;KPq!$ePz)OQ4r~+Ty!i(3h%VUs$sQfe5|Evzls{f>Am!<xb"
    ">3{OFV_5$=(f^#5-S7I(nf~XSa**@lKOLT`>HR#;YJ@zszZyYL?Xq^|p3H0QkfS-SUYj@RLhJz&hizQJW?<QiYtM(4FISQB#_7JS"
    "*L=~cmFhTf{YmY>9rrEe1bgsA_uz@{!Cd!X9^}DqG?$HEBVE>@@$)$D0Pv~ZcL4g-PV7?m$z0h5Jeou6s{Z`EU&=IK_iu~mPNf^N"
    "^52Grmzq6y(04J8>+q72_IVsb$2zqy=xC=le}f)RX7L8B(TrT50(rYh;L4~)qF#sCJh2%1tTOc({L?k`dgNssX-!|Y2G3vC<F1a$"
    "bCb=#L^oQPe&$4Pr6zhS#r0N->-|iw_cNK^hB3VjYyPBq3&)TxTwNFE@!l@lsr|Q$cWMtdYV%}1Y(yK)i>Ic}?j_)4=22tw#+o$|"
    "UK>l#rG~6Yr{StyoM4iL0gaYkptBCgI+$k~k9APbG$1qS_tYaY6Xs}cF*9avzL|1}-;PQlnv;mE)Ao&@Nc?u*JmR-=rxCxMJB#@3"
    "yh+4wr?Go|vBX!9_=nP?TdgvAGVSFuOCR=0wh2u?P_yxu;~rv6J>ZfL4(pc%I*;XRP^Y$f4eZnw-&f+vti2C4nx%J6^eK^u$=LHl"
    "kt}eTa$Bm+V(XSX`MB0j&S~%DycSQ+YxCrsR!>f3_d3>J^CW{Mc;ecL*7oJY=re4A+i%z5i7G>ysvNP?lO?H?;+)6q4S=UMeFNmF"
    "&EKZhlevHma6C8A3-~F4jW)`Po9a(%z%R2-BH&YF;;I+!%giitQZ&HuCFAp$yash@W7oh=ZRUL?p3K1eP~(}lsTV+v-FVm*lWrc5"
    ">)Tj*H<R=9Zs<9CH}t%{8+zW}4LxV?hMvgwO|7$7bJOkI$kkt?&%vE`2Cgm5Ir}y$-g&w<D&l#1Ha(r5xMS198_xlZQ=5PLqdWcV"
    "a)3$Y0P=s04q$WvR;PAO(#dH`bJkhtzx{FMiRi!mapt+`zx{F6>FB?mDy1_qrAkdndqmEjS#tKo+_!HN{ilfhby3cmv_E&w{@f}1"
    "^JeT%l(3Jd9k9GevRpO!`hm5lGj;cL?CXu{aqTH=UNS$I$!lPzw|EWi^akHo<q7S*4>q2;&x~s$^d5fw)YZok>yKvD`lE?u{gEM+"
    "GkZC$#s~H4BZC8!Yvzw$e>BtAA5Hc3N8(R;Ui9l&Ux~zhRwA*%l}J=yiPS7TimgkJUR$f^WcEH_7N?3IZ=8su2a(RDmex|9d?`|Y"
    "_;PoZJ|u8P+<3?nB=Tt6#yX2kl1F(ZW#>=p=EyQq)J<h)b7VJyP}}xMqQ?y1#ZH3cnbtU|P$ys7q=KD%MN?0Sr(4L>gBs78^+J8i"
    "cIt9I`KNOOWZnCd|BKlGsjur$%$gp#Xi4%tk6~+2r#5U2?9_(cSK`SGyAL&<VRtM8+MGkK1nTyIb$nkAS-4^Dj>;#Uk-a5U^RT^8"
    "vEBnCdY4OI-d*+HV!ihk>%F&F@4dO#f>#<klRN2PCwC|v?&L0IQ03{I$^bT=TXi?4<yWb^g<joyn7>-2uj;2kQ{%>MhrHguaiXko"
    "TbOh0>g(d2eluSe@$`H6j5<Bx);%NMc=m5xOy3y<G`k=iqX9ZF8X)Hz4Jc(e>&A!kjtvZ$XWH~|&XIx*aXbf@IJe5`Nw#_?`rD!q"
    "1AjP%FMKyTH8l#>6;tCZAF-A2e{SdZIVaj(`2Q1oz|WV*LZOf6T2mW1++b-w-l2Wr@TaM9dY-(r%v6@2op4cBzi?;wrw;BJJ*k6y"
    "MjtZi`W)V4!X3|VW`?AKz6-BSWI1Q_iQhq9)V3*goLtuVcHs5#&Xd(T=N>$ZPEVZQI^8ZjqE9Z#<LfWCuwYo^kJPnXe@%;ho~~RI"
    "on>b#mZ9Igm}_9YdcUn0p`GX!=}gBtT2N1ZsG|k<<VQOWY58;qJPx6bciLU&-aHtDs8bxx--zQ(doy;(X^kUWf|BBSEMLbuwY}?T"
    "r?zr~9#3Z52CVTcy1yuYqFhJ~f4-VTa1Pz3*ukB<L&i;;9#22s8#ki1%UBRAxdIP-<AVpjc^%nE29IoXPk~6)o^RvG<eb|^Cg<EV"
    "GCALtk;#diu5TIBj?+zXPNyyh<EAwrwo|OsU9qP*GZk|H<7Dsv#?FE=ru!rFIYQO@L{(WQ=kwO-IlXmyPH&x_&s(P_^45NJz3F)C"
    "o9KO-e19HFot29>MJjrNTi`!yj;dqFZ11x9=}dRb;WeL=BOH_Jj!E^koXyfs;^CNY&gYnK&gqzM&gqzM&gYnKPUM)pa~;Ma-KDTz"
    "6Yjp~o<RQBG+o`7H^>eq>|$g0)v^JHkJ)|2^jE3whE#V$GT2{rdsbh6=W#PT?x}swj(lndbm;nI-sr#`&ow88An>X75WVq?Uq`Tz"
    "I~~3WW>)PPni?8VWoxLpA$2sPXW2IKzpe?bYvY`4X&3W6jcOP5Jguuyzb9^HjhN#(^|S{$>-h4_XV^-O!`5b9($E3SEU+`I0=+0N"
    "5`AAkl8ahJ8hPLe={;e+C%pG$f^x~(`8;uUP6wQw)9+^IbGO-vyiA{g{+K*%H=nYN+M6w#%{cm;Z;M?zhwDU#*TxE0n;Kk=_AXen"
    "Y`5h;XDkdmoxJQ6$^+Wa{H%0F><iMoXdcnp?F=$pPD~AMt!o3H#F{vFMSjd+P3Qh{yV>VkI14G48!2zZv14g|kvzYSeL4fZ%$Dap"
    "B&~g&C;asBP91~#h^G!j7M-3f8d>nhyDO-(BXgmRt?NIX3zMngaCXanu2W2XN}gxBj9_ubQLF}b@@ohdXB(^bp~f@lPN52AIVAiM"
    "UH{yzpvq7aFWk_BwKl0-y<ueZ(<^}bne4kb+fqjb>g2XvoM|y*7ic`Y*6racOV+S~{h~~K>JLRWG`gK{4|~iaMr2O3IgIE8#;p|Q"
    "JVtH+JhibKAWv=dHnpD2_-%mWIf1nr|M+Nj19!MD1HCz6Vc1CGb(zL-zVOG#vwK4ec}9O|LC@$B9p#?GCpwVhc}2fjt)suv@j*2R"
    "<w`H)B$>y>yx2rL8{Ei#+DWoTZ|Cc1X>jN0ZfSt$=ydfJdeW{}A8tG^n{*D`hN-qy@~j^6-aK)PEVyN4VcBD)&2OEg(W$AQ>%ey%"
    "?eu59>v*R>_T8Y(6Q2BTKpW5MI~V#@-6?I?$YoOO-~@O?U#mVLPyFxHy3NpV6TF_UW<IWf%v&20)5;`I?-B1mGJI&sWp^Gi=b?9s"
    "+Rt_7odNQ+N8T9#PkrK@t&FGJcW(ha`FVF%;L)zA)(iSuK3A?kss6IIij(U98D;>cpA&nET$`YKo|aHWI&~|kVx77L>}l|19@Rq{"
    "&!Y7rU8JkSWAag-tt}r$_0xeB!lK0!mOHg{`-}%7s~14XnU<5BXQY(uJXUW2Jhkx~AW!WBHnpD26>Naxc|<2uwO#F&^3KlQgTb@%"
    "m~rR4<rI8<>7Q4Q!Ifw$*`6uIrh}b4xu(ONJgsI><>?Y?2C(r=yfadj9rb42n_Rw8Ps~4Wen#(MWyfkb__w_q`yw6dY4|MsH2k3z"
    "E}ua+@}4ePp!P4K{Y6i<!P1?J>nZ+BnF$;0$x{?I;FISn1{Hm}q{SfYXzo0*o-_lu3VcuZ`?P;nlJaICi!rIr`RBbeDVa7oq-8P6"
    "bN*G=K5n@>{_v!_P-j0qsSA9@<CD73XFNa2sP1zdpkxFd&z(BgfE@OFbu`qRXW6{4I#9XiL;8d9q6}lZDDTzKhD9fJpRyEZx-Uk<"
    "I{9@m8rsQki|Om}beF~SvBtCh&gF5i(Q29I`YD#x!{~CA?V2<3U5-#5yEio-V`*Q-U3-!D)(K~Kv2zDZy9cU#L40;YP4tf8Wbo=3"
    "K6rHu@m&C|RMDAk`0E3n{Eojq<jHUOv#9lS_xxD^M{;ezyk8yCT`nE(zlEr~`&^$}E>UF~y(m>%XI%hsAAL!Stk?rh!6^CpDA>LD"
    "3m1O~zyHU7zu08+7k`O=y#(<I$c|sW_!Ckk<&z>2eg}`fC!6Y3UcGv(U#-*ftNo$=YP~Jr?3UF}a#-I1uY^~KA}klCBFNJWt`2);"
    ";#xk6s%K{QC1;g=u}s&UN6T!H&bQsSyS#Z;q)I8}m)pg2^>)53mTCd(Qal+e;;%61-h)QlUEt*duZk%DOXZ`MK(7<6E}9~>m7$cR"
    "Q!h<PRzFN7dAs;7jv-$tnFX<3B>FuS|FV`M%eM{kW>Fy<A1Y;1-_Ogsc&yB-Dw6hYodIxJmVKsG%HCKhU%^M$YNf~r&>wVH$`UC4"
    "$m&{v!QrmNZ7XY;razq(vrNAyE-%^Tz$$4<^H41A9`5!2^zGH%4S4m%cB`zR5>KE-uO6C<@tEgnt;J=jSmjampD)z{7U`<-qDA$x"
    "D(Lcgo>cGBRqbL;0n?RMge>nB;p2Am_$7f<j?zQl%=0uU(nVCiFqb3QFR~v=TI*i<6X2G+CKi<cDU@3|&HhJHG<LLHWb$b`Uq0{4"
    "AFi7^OY));w=PSxNC4ueRwxk>I)#E`!PC`3br<CcHu4%`R}-AtsN6&(#e-U#%huJ~ZZMGScZ)mSrao_fz?B2w1$lOVfL(oe7qDhS"
    "_j~1uu^^hpi`^=HDAijWR^9qg<5>N}@&}c&jlXP7vHn^5^I<!$YA!1dTBNAUIZuZRDsrSZdHP?6bTd~Poy(<IbrD@}mV<@v^6wU3"
    "GqlFR*4z2kP-tl2E1fC6WqRF|yD4S*FkH&ddA7}=mwml?gqEmKZhDgsqMPmfPz)8bt;9BTw-1xe{h^pI>dGsXP(=mV$ZqF}Qi;&%"
    "-xO+_U51wVs*zDuXH&lA++B;8$u5~^TF(KVMpaEJZ=FS48f$UbcAGj?Tuw3Bw(_i&S|IE2_8B7mTB*bG!T<U??1al+`2u3+kF7CQ"
    "o}udp<vBR&>-Mk{$>X+K>Qa@@UG>$iC{sjr)tPFPfz{Wy(;rAX{XI<}m!Q~b`CwE#tpcT~qtbLr^n$hpY&4>FR(89)BwzOn_<1D`"
    "t|@zxYGo=<{@0o4?rxRZN^-kTlhuBybnCZ2qHC!0A}j06)vt#OTGo{!+lNi((D=6Q%s0Kn!>0O`c)LiOPd3@s)E9;VZRfTELB|)O"
    "pi(oxeNXebjQyUbrgipB&rR0Wj7pl$v)*{uuT@(s?pAuY_%_`X;6R3+v3TU@6f3n*JB9U;UG<IEl$9kN?tZ@QS54_WO+kJb3nIpd"
    "%}CK_{8;wbWeBTs4%N6y9|4-)HT9(osa9G4<L0UO&pb)gdijx<it{_T=-Z8UN0xXL)z8dDfduBf;{eJdB_0{xF0wWpr|EwwHBf*1"
    "P=8bR@|BVB{%*e4ms!fr-rZNIe8o{NS1GKHhKC{><rkE-4wA90((J6!y<%`$UsyA>)@QUbEsSNl%5t^mC;xPoN$bDW`Zf0Y)~Th)"
    "4^393X=x3?q3!*_+K@siOwmbIRHgZn!Ux-28-Lxx)d!nLNHh+Xscq?$aHV9Blo)1eQR*ROn*nIrB|W}(hL^HD@WZ=DeK8DtD$<<a"
    "Q^<&>sk#`ec@x!dY`viN|7wt(4dipSc`{;DFYpk#4dRPhCkn!s!Jb?n;MoT7@9Ao_{b9stUg2P}d48A9^^(Xbk}qNhY?Ey1kDDNm"
    "47)ZU4I_UYeJOWw<3WE~L9c)A#c_KJ6{~z=!(w`mxDNSMkW{U=c~rMi#>8nSj%v{*dnoRTT<<g89MTnR+uF*_Tie~2WS=TYf!a64"
    "t4O?aXAGJwK-<POc>_aMuJ^7Ai&|!({1NFkb#?Ef=|?F|oz@kBf-f?#m86@{lGARBOdRxdS6hYAPIlt5*63|M$Fze@9YE`_X`*SH"
    "9%&l01d=k_fwoXj=(WwEn$k<#096)ql@FED()oha>Tvf<D~gtp)Jma^UXslN^jYP9!nJJAPigacx~WGBbqPD;7{K3DT{@);(UiL^"
    "?lRwXXNum#oKn-etYM<}pJ&oY7N;|7)Gy9I(*%+%(UYr!{@EszWT`p>f_|y~=_ZzBvG%UY`e&SE%GQ0y`t;><m@BCcQx7&3Z|T*F"
    "?XBWg^0mbP8@E#0I5lPz^ZUD8Pa2e2#Y^Z*T_l^QyD!NuQ>;+_StX5a9T7vWSZT4FvG%UEqW;gDVfJ2i96`3&4UxTtLl>ce&-8?%"
    "_RzxEHB{?7*Jc}vxi*M1{pfkG==||6U73pUF5QTgfY8eRw%ccGy%crF>18BRQ8Ke*brt9fEa%US#+5(S#D(E;Qz<fq1-CgC+p2kL"
    "x`WH+eJ>8kHh5WfW9pK2!gsfzM+EPoLTaOC^BZ*_+DwyaMP4_W%G2f-rSq6dnm-Jd)HG(*p1CqTTI$B|u;~`6Z>x~4j>P+OxZ7P7"
    "an?#-5K6QkuDc^*`4I*>YONJ_sWHVk(3k&`z}ojBFrC$T)OHNiUVoe3RR$|<?J6S_rS&aDwsbL=F1@<F^~snT`D%{kR~lowaornt"
    "n#%{laDJCO{;Aj2y92DagtH4i$yJ1qv_Iqvr8R!L*=Min-$efb3pX3noa@Do)qX}&9K<+@luh-#Hm7|8?zGehb$W51#4~$R_s9R<"
    "oUSZQCxFS)1V*iX$6D#dbRL;{V&xNcyriZm>K~<ZjelnXRr3F5nly#s>*nsEF!``py>tt&_4Q0q^~hyU5342+8Xq=;YxTV{$Zl7W"
    "v~5Q_zOI{*Cfv4#`F~^nMi%A&i7Ai6e07(s*W13IK!^U}p`Yn|3qLk54T%lqkr2zmh5>`4{VgP#kA&$ZFeNNZyqi%!iv{`e8j~VD"
    "3374YO(K;crkrs-YSl4*G~f1xdeg~DH>mCYNV_kVyQFGPl%-;oHPvP741D#ng=LeJ!JyW~Q<im^o~wr5__5aa+c(XH(5kkGLGSsA"
    "f;|mY+7aWDehnz)ZM593%xD|(CP(30Womj!6fI8%idL3Dv&Xhq6umt>ibTyQBN9Wa)9c5yt%mxxnLpDT6;ZbRP_-Q~Br&bSP!djU"
    "#kEs}+FAxBBjsCtRo+S#@yBj+x5$ept&ru)pu4L)dAv>2Cw14JcosDetsQxVopEZYYDwCje47T)CWrddxoSe7dEHqXrS;Wh2@7NS"
    "wuk#wdb?EDZI{oY>LE5eT@^@uq%JXR-?kIikmlJXy$)M5Y}Wdp>AD;PwZ-Yo=;;L#6N&3`R=QIv<&862*sUbvyEX!9<qasLy|kUh"
    "v{hNJH;V&6KHjA1;$Az~x_%QWudJo*k2KZ%pz^S8iq(}DyPkD+W-;Mc_gSxmwY93r#<HO1l0H0S^DNycR;oU7Ef7(+5A+kCZ8EWq"
    "3-Y7yNq6N~e<6jE<ZU~^b!mh~v`Od91`2Z{26C|V7xtVfgA4I6YM$a|wk1Yq0a~T8-WpHW8b?>hN1y9eUo}CsNoa1HPDNAEwN>b?"
    "i!6ZAk8hG(?8;keJ`4|EDNj+M*JRVp%ISLcLSOz~8+Bs=#tdd-)#_TB)*8B&y);(S&?<4)@^EeX`q;Gxt+!g6l(s0(wxayI=owsZ"
    "{(N4idTCzCH^_y>hSD^hPs2M?aoUx%1LbPsY`=)Bg{g=ixAUjP_Q$5%BdDLFqHKTOv)>m`(=(0fHA$E{<D~q`P_~t+7qH6B<qAm;"
    "7~6>UVVlA*x?t^O{h!&KtLss#e7zbhO?mm%M_5smn+g_{@1yz$|5V|mlLxJf{!h8QwJguRu$HJy<5mNUp7XW8i0ZM2yLUdYYO5`+"
    "q5G%qU+5Lr*)<<ffVmmhmyCO?BUcu}v=wB0*o0Q~ZCzz`7*#j<?Y7<MSuLb#in8h)vzM%;kIB-kw#lMfnC98QHom(1VJb}jrLyCs"
    "DPKGIQ|9#Bu1bI7p1p)SV`agz|6-lMU3O3;v1vg$<wCxRv{#NL7wQlmF#uNPfz;7O?+2aXzp1SIdX-ow<m9Qol=k9~7yGhezod`l"
    "9AziRp*=-4{pvWv(^#8#jn#HC9eu-Xw;+{M2W?r6!w|U=;|9h9-NhNzGiN`opA*p9|8{wXz7Bja1)x-S^L?k)&v(|+e1^HVUUBM&"
    "m>LTzk`iJaW$VwT+X`72yEc%;$oHMTjeO?l+_d&(G|9F<YBtzi$6PI)o3>O<tKXJqe=ruPGvnI){l8&a@Rt})?_dz0&g+9ge%>Xz"
    "^%dpXAhD@UoPqGvP5a7;9I(Mvc^FAumhvPZ0nFP7POHdFf0gGf{JdKXg3XtQ&6Bz*BTaY1NTngus;s2JSq<W({RxPV$#a?;%T-5r"
    "y<An|y~fK2@%G&$?3eUmmCnnJ27`*MyqDH)SC$Y~C4(yOjgaD;f&KRI2-`lijR$3Z?IKU=S?Ut3U3knjgD*4hRDqjY;T~Yc`@A<w"
    "mX)V0i!<OUtFC)^>$MecDJE3ZdrFETf?Fe!$Er{1iBv4CNGolXLc6a<9EP=suIe$R0kA?*JKGIlrz@=j!nS~wT5U~_c?WsXg%hlt"
    "SE0>d=2y7`_vhW*TzfmQXl|iw#qC$)<?0~M390fO+q_UswK?M>Pv<4F>=y9`*kYwUU=Ne+fwlR88ubBL+_ay#ynzifQFY<5=9JAa"
    "(N@#~3Hkt2o!aJZp<QUP581vLE@qRhZZQ`)OfN$=Dp<AR-EO#IcXETRN0pX#%a!R7Io_iU8eBQ%f?Go2=5@HKLj!D0-lw?*tL|NP"
    "u!eM6LV0OZDO)qX>>yeKf`W*S3k_P6&QP%S)@n=3ZG=8vD5q;_m1*wypa5EALr6=w9VAh!>M9qlp>ixhF$AW2f`rS5;I@XLt(+*7"
    "uzpY$`>2roJgu)p)z9`;)2P7EX3<zf2T{N*^GAr7-Mw5*t5i)<LDK-seinVqdJYR(2>AmA^&zYJG4*;XUUz0&;N7ZNnXO+A%I^xe"
    "1fYjm4cKqtomNPZ;G@-wSJn<CNjugg4RCSTrAA=!BEQ>#8|=$vy<PM&WPfgcpirpmkG6=ko%7~ue^_h}vG%@~uumk{_KA3O#KoXS"
    "@2!fn8;tM^EPO!Md|T;3tTZMq<O&NJ+Dk8!1+*F*DTU3k$bS8Gb%4<J*Oh252WRY8wPEAu-MzV^P{@TFbJ)2d!&L!Cf~u!!ZK0Pd"
    "wsmOzuVraq^JO6m+qP;gnkC{ZXdY4D09bA0Xz(7KrSs@@_2H_HSc{iC@x-|MkgU||oIlT3Vsb$!)P+}#iCRQU1E3&!H3FteRGR_V"
    "c;Ki-uNrK}c=du;z^<40@&@o>5U>}G$_es|)wWv9P=YDzOozdS>QH1h4e3j{-nTctY?cuZ;w=a9mYtJs-e<31^kW(f41%nN%*5mb"
    "AGfcdPx8YXX#HbYd%e|dpWtS;>=k6JzH38sburc;;GhHe8NY&~M9e<qe%StvtK7CddsNVx9+8Fx>**jq4`JO`3+qzbBGxXZ(k3Va"
    "t9F$pucjGEgTKJwd$@eNbX3h1l%=K(>H`K9>G!QE5v4t@_oKI(9`yT0)9B`+sa#FFGF3<0j(l6>0t4Ue`BVdTYdVCyRC_^n*RKWL"
    "qiPpv(Cz5}yk7j%*tUd(R5f%m538*?KM4b^J2@^=W^CWWL)cPTJ#5Ul?M<%R{}9<%*5E+!HFv3@(Sb8b7Gfk@lqY8@ZgbhZgo)wi"
    "rCz7J?ab3=x=(>!T43R<a^a((-Lj!?AgdR!j8g9b$h{lg##nevTgpXZfxCw;#R7U2U9_v@&p%gvsB$RAt7&^yPtfod$ZRP;%9#eQ"
    "HeX4YR|AnYEl^@*59aYY1P`$HLW~5fHA2maN!1IOUaJ=mHC>EFoxrZkSg+FKoq$_{=j($R9ERw3YdDl?pJ@jJ%Axxw<#~7P)1*P#"
    "c>#%(t}RHZJjo6$#ejBQy)z=VgHEZ?#wpqbhpmz=;jXGse4J|r@l9>EYf>95n^VYPPS-@sFy6D!YGk7#l@ryp8r8IQ_)ugUYg${L"
    "my#cLYSC`5q7TaBHlmeBoG4xIMyb3#-lSFP^4Xjs5&6KoXW2dI6jrX^lPlhOB`#0EQOheQ;gl|U3k=JX);5=chC$w6)A5-P(2d=T"
    "8)cN0q=tOH)?n9t7Onv2=5U@t=!6IaH)Y)Aa3jE?&`!#(UPWK(SB3#>Q@c&dSuCScptqK^-h8=zg4|HD$qM}r9XP)eB88~rdR;}W"
    "=|yQ-<s_^fa=kKZd7X$IzFT!&wVVkOtNj{JHTFs9OT9Idrq$vdER9&@rZ5gkx8SOIuS0#C=HIu4VXQ^!VJoSZxfr7TwirTPBx@~Q"
    "`kRs=sNs}$xia4BV2cLgyCwS7=}}Ykt5*OSqo3B%Ytnskr7>*}GHTn-U20*Vq}vP}+FYBFMPou`=T^&eRj@mAb`u7uySw>ef457X"
    "MInulpPP5aZdapr*^SroP9^x#Vo>00h3qc$x<sGLH>UoOX2wc{Z2C!Mceh1H<X1;atV%@aeVCOEX_!n-X7r-Om+}qts+%|6;S*DX"
    "({`nrb#BXD=PB6keOlg|QYWz0G?4PzkiM3Q8P=Ycr6|0ycBZhfRCAlY06*^6^%v!}sls<@v3$rE`jRPH535@IVs2^hVJl85&w%W<"
    "gSYjIUNfjQKuRa0TqV;tGQi&1u#+|PN$<pieSTPL=<-!`+rDZvpNq0^b@xYiELGwzhGM2)7Ov_!7Ig@zmZmpQE9+qKVK15?gIV8-"
    "cdulFWU%Z8sp-=+iTW0GZE5PkOY?oNmA@5F`whHez;#AWZ6&mUaS4l^8?jG{ME~+RPhY|Dr2iT=JtBGRmln_7mlIumpRQ-X`rd3_"
    "$5VEtnL3$YBX5V1%NctEa`U1a!kWHKzn=F?i}O}+#Zv3&H1m8*JsnVwyr|M`)Y49!rfI+Yo(`7syEYuDVZYV;y3{PCj#&<x6{MAU"
    "Fe^Rh9%d`GMdM#ZR(D@^<u00+O%vE2wa}Pu)%tRI`&D&^mR#T_{?)9AT|Gf=SGq=XL6%sDSKpA;+%wf&)zsW{)Z7#FpUN7#`dc}T"
    "*RF7D*Pykl!{qV3bCpebeChjSKVPOjMqQNp3K`}58wj6b$Oa*%oyG1HtGW!Ry;G;Xh^AkTdYPB9z)V?;rL2}x)-lz*wu8i?f4RN<"
    "?O*@L=<QW<uvRVl3MZrCRK6;dZ$D-aP_FVahQ6}v^KaU-W7<<#jIwuXZOY@zy2~Fr>MAd%Y3^@nE;?y$%V@3zY3^N6&k3rp@o6rj"
    "=<B#zD%P&uYS&Y>3y#|5PSqj%y<*4%_DuyS?@DN{8fcE_S7{np?HVrCQlNIFPP>ApJc(W5Ql3a+pixu~EsxW$k8d|tk!m?#m$_UC"
    "XAmgQO|Q=yZ;t8i7i3?Tqgt@iu9Rt3mNctA1b#V9rEO2`qu2X#n|+MU4y0yJS+j+uSv}vZ$!-@jH+y1xyxSbInk;OSlx=oP%{?jU"
    "8Fggcj&{{9PTQYTTYjm7bft!H*sN0S2y-c7p!|kn@9K9jvM`rl=C%jQ+!ja<1WX0mzEE3xwFxc@`co+=oRI=|4~x|Za^kvQQd!aE"
    "0qXS`=k-D4^?BjVc2JXT1Ki`I4j8?PnzO;)C5OVS;{0LIU2EApyX<n1X%y~=1-0<PF8o&9Ict<H4Z$h9nD=DMURGrBKZ}@szx;oL"
    "Apo5B{dJqe@MD`|CH?FZlE=9Hk#4q8nRprs4WQ8hhpsW!Ll`3a4dXO%(t2UDMI-r#x!x_12dP9uY!{Um4MsFWAZr|19z0?7;Ku9Z"
    "98S-h<vc{svt_z<IE2kxY2fj)?5ajTRadB4yjUxoRwi>nTEcQVqfdCdXu`8h`SnATNYSX-6J?OwEr(i%ZgU&2B@&%xXG^5jsY@;H"
    "dbBh}Er!hHm3qmw3YIPsRL9B*H_BeyW}kcI4nKE+#vtcqOr<s&hRn~J8)MZ+N)7B+x{ZrW(pOk3SwQ$0Xrmi5c*tKUTgA=Ala*G%"
    "t%u+a8yH9BxS(1lgY}f>+c~V<D$j9sS@y#=*t9Kms7514-^y&c(k|7EZ@&&#_gYt^RD@cCpAV}d#dWTZ&_L7Q^66%oP1~&snU^#>"
    "^naG?fR*xpNwO96BQ{tsZc1z@U-~fQuI-9zcbVEn(rP){70hbJPL@gQd00CedQmWKjlyxYHbst|xk;(ok%QKa7kiV>XKL*R>9D@N"
    "oar6I=+qH{Jft{zDCfh}r8jap#j8(=m^9zWBk2CV$!rM+OL8Hbue7n_b|u#@!wkd6Y`sfINMB_0yqC-}_Ymt_h1#orjPe#5V{wTQ"
    "jD6rJuw;m~Q4)F}W&HX<Z5(do976QA5NjxL=nra=?^{|xUJ|l=o5v(aeqVIcRr0bRgI=r4haB|;xv+axBCNZp4hOUtfpv5wZ^P+`"
    "`q18lV`Ny}5~N(EW0t(vYQN0V<;kXafOOJmCcC`XP-O14&M%LMlB*F|-1re`SAH1uRNcGNURl##_0nFC(%vXCm@aGfl_+~Wl)V?q"
    "W{C1Ck3{GDDcwV72(Ar#ju6z13RtgtV+Jq(UF(G8QRXfcs%g&pdJ?1XjYjT^2s2*fcIxM!VZli%?|QmS?z0V2g2v!8EJPF&pz^4r"
    "u}pCHeW~|wVOCBo{rQ$Ip=C(D;!&=t>j8$cd6s&%MtMi+yCloKv<~|&)Xc72D=Rl|L>H!9eshgWdq+y&PwKrm%0?Mw4~w$BMA`RI"
    "T?EnR(p&;z;!<93(p>-1+>X&)Dq$e^*bsVb_>|i++C2>IMuT=IK)Xc0T{&N}?$kk%CU8uVUoB{kS(O~^m}Ze$#{Q5$Bw`&ROr>v3"
    "?bF>KcagZ*;X%Br|B&6m`i~#7ttqduXfJ^<LBrACY6nIf_iZ0Wwg-j3^!CPsHY))K6~Hu7byU5vkoBqeDpGxTya}^CkKKr#YWc&<"
    "PsfLs!%-cq!$a{yRmktq`kqZ0%R;SmasGNF4qzXu_~!WbfSP~OO8VCf;??g7oGrFFU-frp8384dXTQst#7<G`BjW=~y8DszQVGAq"
    "{vyaDC#&c31V6WF6ox2o?W|Vk%r}R!H;0%vM}9ZwWB1}~z0arJantTdY4^jl+eF&E8}bw#Scw2OpRCFSdG&1x>RGZ|xxlx%AN?xX"
    "C&~_s`^~mmD<Xf^-lHB>KLmhs4Z{nlsq*hf5q!lGup}1;bih)Fm&#(m-T~mBK|-2uO7&-j3Z7OLSn9X>VWj-hhE7{_CeW*O7z*~="
    "1zhY2Q~uX*SM2kyY7RT^qV{Ed59k0U>y)@zd8r+Bwt5o&)Y0;03p(B&ib%Yd4(C!YZ^7bU?RA^_<)2?6Pq>CvPR}MNF(y)fU_&A;"
    "5|K#yCDmf~1tz*XSNBv;TA9smK`C?Esh(V4QT#TCzN)r^ym?@gIO(u#7OAT@5tpmG(}f7+*RT#eRqGtYW^=Ig=2wx7_s#DR`jItJ"
    "-MymSd@ZdAyaq0jT~_N~y0Gn!BIQ>ITN4U|Qw{VrU>C3|cP`g=&2`h3FCy(ti?M#NV2Fa1hmENi*%r?0S{hNxSKc^W;*`sj6{N54"
    "?m*%vkO*B8P?mBAO$+#{ecw5x#)$g5MWq6DtJm4ZHdoJGtp7w9w2)R_J*Ai666UF4L*ixrT<p~?-qrJ{eSx6NB*>z3D)?fZsq0qT"
    "2R7QYOS^Zu^}VWv=5L$4ST~t+=Y%Q{wo{1;603)xi;=34seTt}FKxPrJIv*77z2{%#O~k#7u`M^tj=o$n$*0!liGj=L*zN+(ac!d"
    "O9T@6Ro#rO0p;6HCAUv(wL-cw%MF7D{<ok9*t}6^al0j`UN>1@L?Pl|?W%OO<*(Yn`)W+w9N`6N3Yb=c;M+8U^-mBjA+5kVC&9N;"
    "`%P~bv7Y<K0g8B4?q$__R5Iv61iyrVHfXNUc92%@BIP9_GRmS=caW)#Jlt`=%~R1kgI%KgRD*(B%deg{5+u@oVZ)nsOIB{i?DrPU"
    "cx4aK7fD)3wHny0MImrg4cQHPR9_=BNq)7PBXqon?D3E%u+ZOv*u2MK@=nl@Ymbd3{JdSkLHD`2e9B8i=}M%|5^YHrR@#^SXzeD1"
    "`c<U9v*C2QZS_&33epFlEf$6*D>%t^{UcGgo?XIPjwkT5_BWC8Bb&EPIzEth%T_j<axs;v!18g_JhzqUjc$pH1iFns^=@M#XLrhO"
    "qq<kRdR+Arf6mjLvfazoR}>CbZ*fq;pzi}`f7Qb*Jy=yQn?abz7);bxegB-^H5C&3aq$XF4_3BU!+(#_NCi}F%IRPC49D4|BA1;D"
    "TPw6p+F~neT3ccye;H{%MU3`D9o9!^s<)Xxiyhz)pHi5s`TtVUCC${}bq#AOVDB<?!`fd)ou48qRTRG5;-~6ZOlU&eU$vrdVNCn1"
    "LhG-i=Dp2gJ04MAMx`SD{I5eMLa@B6rE&!ovVI@QA4JM85N^VMsk@!DM!no8WwGAILxfw_KMk>EQO6J6(a24<N<_nLYMSbI-ffd;"
    "E9$Kx3fA8@uo2Uu+nZJL1Bw-*Sc%rfvcUw%7uHhlJ5}%DO;+E<jxTUAIhUqjD6gXCowd*RS}(|B=XU0IVnfbG>$<9sY<*YWk(zg+"
    "%DX&Ulo!Nloo?|sQlBH7Nto5+VZFUyb+$*=D|YY73BHRux2M3>YkI3Gz~(2gP14n!?2PIj54&!MvcZ>o7B01&k?m4txu2muCCoK~"
    "jBBjz5LS2VSQk#+LFPh~^#^NGess4uH<+*w0%jM})m?c+`R628dtmLt>FQ@u`Ln409df8IIpnr-w;W(?&=ZVyOr1dkmFm~Hu3@hp"
    "_Nk4}SD9j|WEvQV_nYl%`}iEGKSS%{duq4$a!tsPy;rM70_~kk20sQElr=oWpt6A@Jg&YpTu;}$z0VWTF1@D8aU6gt&asK=>A!lk"
    "=uy}8=1#S90+Ty+hkv{IJ<GKox}5rHUq{V*8zAihmU}uofYqTmAW@tXnRf8nw^98X0Y`q-cNcZQpy^+VTN2a|EpfCL2n718-6Yz<"
    "Xs!wEkGdsP^ByzuCf!1PPkMmgl1<tLsh=T=B2BN_-m6N6Wn5RV9}IqD>dMFyVXF7u-5II9=gvgP`{#RTEVWa@v^Tv2#9Zwtkt<_5"
    "#e!pG^6mGm5c!IJJZ;~453TvH`pQ`yP0o552E6qv-vO`0X%1`ajcabV$y0v@3(m5E0ioDV-_Bx*UwTeqNsZ>c{&qD_VCimufUeRb"
    "q&D-AE_R97sX{Fy{$V&F-kCgDr8@PGsd|FR$L0uVS8_f6RUKcYUKK8u2yIgJ_8IjNBKIvy+naPyryKeft4%ieSuFikALV02yN0pZ"
    "Zml);3Yhv9fmN0)??C1AgPM77A0TGeO7@-e2wQ?;V7D_euiqe8%UaGJ^UhG^Q?|;);;?t(cAD;BrG6R7x9;&uClyoPUu6K3r$x*S"
    "(Xj#S{{j&tC1!O>iJlWI4p3qJ>=}$K$~1NT6VK$Cw1ny~95q$2zE2mB0U7|Tf8q&PmatQUkjuP>E|fY7)Se-xFoXfhqs|n$f6E}V"
    "sEmr5zY)XA_*ZpEj3#e;uMJh(2Z*UJ!LU9@UTr9z*J7?coBuUc4fi)Vqa<qHMb%5h#IJyXB^9gfeYaiM$iw+yP85a(a=J}x7@B1i"
    "D>$Yo`t3elWyO=LZRqrwcgcNf!@Y!Mw2&vapk9boyP=>9E9ggv_y-t&nL)48)e)%a&W73yzU*4Q-obu5XnRA!9}^q+dzsv@Bfo<c"
    "Qo)68j&kbtbZ+wU<frEjYC1o_kvVzY&1rt-LZ*7iD38ukP~{zR-Doc#`X!~LyDYP!D;#oA^YpM6di+pqyEDc54<hv!h}qAwK-&%^"
    "ETe{t;|>~%@(d9JMa(LX&sPPP6Gf(;eD%t^D=$r<6T?B)R?p)pPY@jlDYM(O!wF3DYzOTrOaS!iT6yQyuFD$F`!l965f7;Xxz5})"
    "#8O^+kFd(ZrK@f>LCA!ahR_MWUZr~Hu6-3%?~vI9X<XICzM3kx`>h-hi=*l~b|BtG<#1Seix{nzV5_WGZy-=!oZGK80aacZ?B%DW"
    "3iHH-BuH;p+1w0PzxBftC99A4Qt-+R1Pe?0y?Psz<`)HoYSYo+d}Ph1+6M@i65&7|ps7kc?0YhmM~G38;8}F5;a1EEJocTme(tAx"
    "LA*W~O9g?pMEs!NDXrf$eNnL}biTy(NLh*2oy&RJ!1;RDu)_KA`4;X#oNI96U>@_LkU_sJIw9Z|7Fz0+p*%s1p(S;B7Im*ZhSB|g"
    "uVvP%7Fc<K$Zrsd@UZH%`4GE6+^*bRsJHmyc~osX#P=@fulhj9UP&Mq)1HLXeG|2>5T&V5p3SAX1$Rx?g`qgr8_(WSeI>1y;CM{t"
    "CIc={lar~g@;9EtD(N!SF^uY^uCNB-cDp)sj-!P$B;^hD<<<q|Jz_Fj>hRF9;{yyD4%%Ug^#epi5#0B%RCT^Ixu9Ig1eKs3t~cLT"
    "DHibb>K$^XsXo!yxDNLc7CjUy&Z7uj$`aiA2Z&*q1WP+%@@p#6jQucKKlkd#NVRp=GRu(%TyUX=6zv(J7s;gDF7ee0BCIa9eS{cK"
    "OR3#X{MYi9h@Lvi$6nef<#+nNwFxD;=;3OoY>NHfGK<~3!dlQ$?me+K7WzbN1602Bn2Dtl3kDh6ezdClpS|pE1NW)g;1MZ5^$f>*"
    "7<tSyQ$c^rA4T@=GJ^zRrtKqW@T;Fh>Ti&Z<bDaB&?~Z-r&%0QOL42Wo&j1MX;2tTD4T=q5%%sMa+BGVt%C9cv`&k?q49y!gXf0i"
    "NDJ5ez@vnvvG%5rs}i;o#HKuUgRG@8yl1gXCI3hkMz<8LkEOt}Ve+iZ&h-snGi6$$`~%UWl9kk12L1H_>&#%TMiJLOL4-abv%X71"
    "%dwi~Xa2qs8@=ZHur*K>RCoPl)r5(B?n-Up{=PXBhjy2VOy;hzEnNJoy%DLihP%I^1=fZy#G;6HNi||SOJ~NSK4!VsL#!q~VO#cA"
    "TN?8BO}&k#o@4`H<m8&r<oC{$5=`U5SW;~Sl_!V{uqZ@tnG5*8ab1i5Di+}d_1!dTA8?y*Y-0lPE(#hLh}!Qhml0(dSRWI-8b(xx"
    "yrxmX`uF`_?~t?)5LF>`^=Bty{71G?HkVa@Az}vkRh|2-$pYQzLp${mVop=uM^Ijq3zc$r|9sb+3SFK5b-jmt?*`%|RHAg2|A15R"
    "pwVAOe@oZp8UGhz$L`ldzDe`4ajkY!e}Pj-zb54o^`FIo=h1H~m_Xf%^$ff{H@JtO$pdfs2$|;S-=KWOc2iA;SEq4&%>InNJc}#1"
    "gxY%;FUyf`8vR?E)L%9yd4zl$`ek`U?I+l42(upVGjaZp_#JdXqg#13qx@^Ti2jdwByY$|^Zyfln*ZNJw%Jts2Bc+v5-XlyT(#Ji"
    "y1Ic3`&=d^KzLdy?0WS*15SXqKOCN99YL1rL2dv7UteYAx0lP+76_y;+{h}PYctVKozp?Gygm3&(G)jo>ffMq4~cE)fhJGYBKz{B"
    "<epLV3ktdiqVsL^e}9Plh;WwokdPGTR#(NT4li)oVRK@STe*OFDKgIThZ&63)2FBEwvVr{A}oQV9O!(LmSw5V!03wYR*x|8G=ni_"
    "3N60;#Z|V*U_H-XE>hi8EpE9--Bp-scQ~pjDk|-xa%FRVuRc1(b-FEWPm=4)YW=`%TGff*Mj=-}Qn7hY{;k;t)og>d$F90eeb_H)"
    "bB3v6=@en<ygjqITT@y&K-NXR-2(3%7GKmFD9`KH!;l_xEQVeks?!fdy~@->Q)6_jJ*i_Hi#P=8pgyC*=??Wd8spI2x#=<!-Lm2C"
    ">3tZHsb}9gerk(s`!Q;~zEi;+R1DFL8yX*K38S>zC{gw1g#Q`%<~+1;9n$v1x&RZX&Z-P(OY8FukE{LqSSd~Ytgq?V<S~|5(dp84"
    "`;fhG*=r&DB~atLv0v04q%_>)M4<QRcN>38$E?#osZNLNmPOvqvOVk{V5lV4h|13R{w`U37w23qVB&PQgS*zmH3UCXxJkOKwts;9"
    "4=-NUhnYs7#ZTbx8}TD?w#$%=bt(s#fB6SFLI@lX40*@D{3FK5fMNQf%+M6e!+rt(zJtQTkmMgQB)fs1-&T*ylRlw2K7hrG$qSM2"
    "cZs?CPD)AFf=He4DG%JSNZKzB>w9rw;krDgy06_!`1#vEw3FU@#Tt@Qk`m1se0IHAN+m{t64e^J4kuQMDVc$!tD~4f@-R>Ls>;mF"
    "zRKU><TOfiP(#X8)pm0XxsKwl{n)L=agTF(LcHD1lw;)ky0=KM+nA>`lYIq=u-g_|++()B7q?*PDjJaWPJXa*$m<p{T%g_XbumL`"
    "fHQh;c_xDo6k<2_VS(a$v_*Nc5i|+*maExUrQZQ!X+Z2^yN#Kb+<S3IQRVC6(11SGx1w=MQ*j#ZP<XTmQpsH$B}r*+v4Y@Upp`gI"
    "yppgy$TG3AOzo{fuJ1aIi2qP6{FT?2N@1`4KfHqr?e^{0U()*ium~fl3Ks*~>V=2i$3rS}e?6!-_vb^(8~C~()q2>vtM@+bMp&P3"
    "71B4upK6UxTT8+z%&p5%!;AQ$TN{W^l)^Z_=$V^VkY0TawvpJ+tVKe7cXuytDp0=OZp6tM5mrjaKAoSL4b#&8*qg&^>_;6_w0;Al"
    "jG{cS^iJG5{`zh%PI!vjkw|#~Ky|38GWf84S`A{Z0zReXr<Vbrvhvf5fKPe(>D$3i<(YH#(M;KM{Sy|A4>o3%95^B3X;qy|Th~`R"
    "ko+Ktl!x4DN7$-_#G%Hm2>n~_z+?3zILC4^T-oXkpX%|w2q{XvA0b6Cfg_|S)^LOr#V{~Z#8Jt^+BF>$jF6ycHc*11)j$b~Mgt`%"
    "+H^=*<d7b5_d-9zt5@&kVO&E#*BJ}j`^RBIx~z_o(qySxac`?9(NS`R{<p2rFL3K2T*54NQiutFg*@B#svef$rFVMsVHC^Gu2S;Y"
    "qvUCM7!)k1n}Z>US-=!dr^wSzUhca28LY5Sf2UX-gwv-r<TI1pQnO!Ra&0e8*n-X3kdlLgi?q<J@lu2t8gYa)y_tRh{>u~=p)?^M"
    "NwNBDfM-`Qmaajv&iS!EljKocIBM;TUZ{gzc{gcf?r9Fl>-1Fp#O>rQaUI2Wx}=>8P9d!>-sgTYt))IjsIBN>GR>V-yHHDwo27QU"
    "u_KA?bacI?7UIOiq0yCo0j<lN`r_1bza2rIt;)T{IcmEj51~FoMZX<IqOFbx1&aKMyQkg1DMD!zmIs)tgey8>?nNFZWXp#g?qAhM"
    "99=g*t{bjyU5G<42SURK*^+MTG28HcXBI2y^E<dM<{%H2s>PJIBfEsbY~NjSpTn6{drMHNkA|ujqqv0hE8QYRukT7sk!Hmj&Vhb}"
    "JwnTcHG>I161@Q#9bCohh_p13c9~|LhkNLOJU}*h2c078s8Y2pamv&xDevPMu&x2=-TdoF!fhIHi^r*^ZxKg`A4=|4m(LoLtNpJ#"
    "78>wzr{AkdDKB!dN-^l%K*Fv7vzH-0-^0zk--)@ctUmuHZl!#N-r_DzOb-8)Wo2Vth!B%NR@>G9%W=h1^x;F@o|i#Mxzo2N9Kyul"
    "DBOI7&G6^S5Ip2_W&9oTxia_;`CJ)!J3jAChwAeOL$jaG*<rtryPd_5uRFu(Yi&^JC9l)}2>7_;=r>1lfm?84IQ!TNyDo2P%OkfK"
    "<J6FA?$|xG9U!4Q&l?~@shM}463i3egY&|OxoY3<hYO&8UdGI%jeSNh?O%J|wFaA<PTW0GkZSU@lhX+ot?K*IgXB(JkhUoAM>CHE"
    "v@6u2O7m@SR2r<IFjuxuW-qjf=(gb@GCJ+Jp9r%@cVzUO$tuTD9=xE=B%8k+^ANWq$K+%NA>Ae^OiHII85Sa1Yy0AdvN1PyH+x@p"
    "G~n}Tx7_~U-Ze{Jx>A~?Gg4khdpIh_22cOAZ%Vz-JMDz`_uYoVTR^9!z<=L&f<C_0@GQ-o-`9iGZ6C`C`kvv-B^lz4tJ>AiyURg*"
    "zwfOH@fFZr7!ve7TvsWNs#9k5pZ74MU0w|V>w@r7doIy0)qq85GCF<{CZua#VNyC~<|)M7AJl~m+p5J^0z?d!M3;~!+3N9NOHF=("
    "x6!*puMc4QN?j5ozHN?veh()jf_>p+bvh!pj|#cB`o6pZ)-qDp?}=6VV%Cq9ak~G<$|&9cV`Yr)|FJScw|~4kJVJkBZ|-*1M{ZfV"
    "e5Q}@<WWbh2$)Y7rx29KcfCT%>1O)<Saf=K*pJPf)&AE#hwn=0c2fgHIE!GH&<{7}V(8x9{oGxK;qRRV&_Dl~Zki=j_3%y^Ms*Tg"
    "f55K|>pN5-a-FauL6C5NwtgbLFSX_M1`#m0g8=vV_<Wx{OWz}HyaDCCFUOLb@*K-==`s`7X}uQ*qq`(jE6m>oNMJ1o7RG_K99S5K"
    "Ny}jp#$nQOn4mex<#=)(h!7FCBw}^lVYTSP{E=RRo*&&k<Z0^lC2ip-`XjxDkstB)BaZ$^uSeuZ)Apk&`lDI<(QN3WZJuw%lpS1F"
    "v3+pXcl~Si=8-_LMCl@rA=Y4MV~91_#u#D^)-#4!gMDGeE+7`bgxsPiXY1<VUj^@Ky7{X5QFB{RKYlMDSpxG*;-b~VUTK0_D{3-~"
    "SLILTi8_b<pcFxT0SgI~L{s%-PzogA;RrFf1#!Cqy{*I&GqFU#X5I1!BGCc!?5Vt=NPM~Sl}VHp`D4kXrOeAQWwLgjb~Ks1l=*fP"
    "nTBXSmP}<M+-NeXvO!`jnXJvsk0z713u=#-X^Lbc$t0!Bt1)HLQs(8DGFd6}VoaI5lsQfv8F~<7$t0!Bt1)HLQs(8DGFd6}VoaI5"
    "lo?n@3;AE-zU5?~QM%H9b)5KqJRMbhKNO5AzHi0B;vWuhdkW-Miiax6(^vcr{6t)rEPr#nWTj6qvSg)aFtTK&e=xFSrI#?4<i2f>"
    "ELrI>j4WB{H;gP<={<}rS?NQJCAl9yMwYDfCq|a6^eRS{tn@8LmaOzJ#**BR&?8G$dK)84R{9(xOICUwBTH8LAAyn~g;4Bdzs1rD"
    "er|qntWc!^98ajy_Khc0Y4*kws<e0`2<<m^;|W#Tx$%T5P26}wmDX)Mp-RIxg3x}OHl9$WIU7%?(vpoQRB6P<6RNadBM9v`UE>K="
    "TCMSfDh<|nLY1~^JfTW66(Tej|7B^OzKC}rqWS?eSXAG|gGKd?&|B0l$#Sc*#LHuZDQ)=i!j!iAcwtJLeY`NGtv*7S$;6HornJq+"
    "3sc(U<Ao`0@$tfxHuwl(CdWKhn9}ARFHC7`j~Ax2vBwKj+SVh4nZntz!j!i3cwtH#db}{D?L1zX(q{S#E98}rMF!XJZrZuq_u^Jb"
    "IB7Xep3-1(mZoKN*-A?@x@@K48C|y04vj8bX_m&5-EXBvm#s8fqsvy>u+e2JP1@+Pl@@M1+5HA@blFP#H@a-4IUHTK(mIYVTWKuE"
    "lihDSN0+TMrK8JMTGr8JD-G@FvXyo>P&S;41{cG@h5-Oc;jWmaIshx53<@i6&9W?M`?|~zMRm{Fzz3amlen*x<Fs)f&~}F>?gQ5D"
    "Tflw5+hyy>5AGh4dV9oMb+Pg1G>6UC>qKrF9TwGZ5pf?V%^dCnrR~CfpfpIh50q90`9ZBe8m_<oib>oD)$-^o^ar&3;1c}-YtOyK"
    "eZbqjh>j2XO)u^Pr9H)cpfr-W50sV<_kq%!IX>vGHpP8VEkeISe?ZF*F3}&b@`DTX2fX|MQRsfdjQc=oZE+tcO(^aIrCr2*pfq;K"
    "5AGiG<U8CxvxO_g*W$u=c}`3#raT7bUHPNvH~FhSA$&N*_ZO?<J|N`>SLhFD`N1Xn16F=;f&PG(A6RwzbGP0u4scKHKDp22Wif^("
    "L7o=!Q|#;$8+~ARUv;1AZSxUAq#iK5L_TDXaQAXv?;X*Do6z<**~95?7_od<_ecD`*27D{hc&F<*SdoTd|1PxzZP4i%z7^U$zMW8"
    ";l5(}nh%xGsRCay{kjO1(5V!M7`V7ooItzC29`#s=S^Sba2s^=q5TFWOkERrv@mrU;L*a=m48PIQy2S%3+oStju%F>O_@guQ-(vw"
    "3sZ(l#|z`y?%z;hh6R>K3scur9xaS&TXc^UrmmbkT9~?6GF(`HV0FAOWzcoJFl9h?yf9_3cDyiUAcqzPE9#2*cDox|AAT!-;QFY$"
    "^c(e2cU3p)qwa!j)JNU5*ux(g!Z7+HHQb^<Qo}0xBQ<=YKT^Y_`y<PGbJR!OrR1oOx~s%dA9WXiqdw}c?H>Nf5SGv%so@9xks4;u"
    "AF1I4{gE0r+#gxiucJQdE=@;$)LnIs`l!309Q9Fmt@!Xq{k#zVBPBP4|47LX;XhJxMEH-CJQ3m}%X)a!N8P3FsE@j<*ij#K7pS8?"
    ">aIN>{-~ee!GEMAdGH@8i5~n%O0oz4k&^JSegs?9p9Z&V!F$&y^#B(8ou&C4`oy*!Y2Xt}NFMscwq<7E6N{S<ePY|zG4P4SbUL5Z"
    "cOXD#Q#~cB>KVRQuRai0_UMO14G19Z88=}9s%i@tz}gdT!UR;Ugol9TVFmM~S$QzBNK9Hf+l{#Q@By4;p?u*hl^Cw&I6`W_KRlvT"
    "rNcai)P9$BM5)AZJ;@PL`@PB$r7GRdF{Ji8ej`d%dWL>d|Nqv`t+{O+iNb${m6zGA+Eh(BlgsRzFS$%2PiA7zCbKUoSfVYgDbdS|"
    "Gs;%}`!*;mJQ7HtyTQlEeZG*y?KA-b+eraY>pJfwspO#+mPih?vT4XeEiI88Xl>Jwhgw`BIne5+ArG~@L~@|@O+y}PflTsU`Nh3j"
    "s(0r?qgB{DcInOLs<O1q!o|BCmv;g#^Jw5Gr&Q*X{x!g4%%A#<dNL*?r;{<C^?BZ8%;$Z|G#T?npM9vAv=92OGmO<Dw`X7z=R|7`"
    "lM}5iOir|hFgej$!Q@110+SOh{V~pVms^oHc-Ztd*5gIUM}vprC6NQ(U>fp}H%KH0yumc&qrt-hlgI&YFb#Rg8zhng-e4N?kT-~s"
    "xjC<I@-ugwvbo8*F#L!{5A)ksIt-dr0&L*hm1G!xtfGhcZ6zHB%_9Le@Qp|^3_l8C!8WuGZQ<r#KbQA8Er{>7I_EC(_}j(l`@c(Q"
    "!Brk&T5y?%m=;{;A*KZvdhltSl^$YRaH)rw7F_EgrUe&!h-tyq9()>Sxrdk*T<;;K1s8mXX~7jAVp?#?2cI@Dshdv2+1_*-&ZMN%"
    "aDF(Qh7-pLw1FArbQ(@Ir_*q9DxHRt)9EyvwN9W7OlPOlaGpDzhVy;tG@Kbvr{R=&0&QR}J)MS=?CCU|LQSXPw0t@Z=j$h+!SB1N"
    "(1%ZAUf?G&7wz3H3_gnyT>#S`$HfO<hsp^dLmd@|{Bu+svdd9%$Q_T18D=;t4td|GIAnFB;*hhAibF<rT+HyTQE|woM#Ujl8Wo33"
    "XjB~Xoa17K#f*wWjxs6^8OW$O<QJpjkUbn1Gu&WQ95R1VamedM#UX1K6^ESMxR_zwqT-NGi;6?GEGiDUu&6j>y2ix}j};Y%ELBt-"
    "a!^rm$S_64A%6to?o7O)lh&T}hic9`yTdqVY#at&C6Ty4I7|fFU0ynIzh{{U247#wiJ_CF`cEha&ypI@kA2C>)$g~+nBHFJb$fSL"
    "R%4SZGm3Dg+=VcNu=rN4hG`g?5S9tcgzz1ZObFisF@=6cA`?O`ArnF#ArnFlArnIWz!dtqgG>l{gG>lHgG>ndf=mdx0#oSc2{Iw%"
    "2r?n$2Qne#1~MV!1x%rz6Uc;+56Fa&3&@0!2grnw12BcY|Cb5D`^$vj`(;A#{4yc<eWuX&`Z6K-e3=kDzDx-IUM2)@&lLK;UM2)j"
    "FB5{FmkGhk%Y@+LM}#YKfpoHTx#6xzIVVAO>=fY@=sYmkqKUx17nv3eUS%S%ZxE&hgMpX`?2p>hf?-sj2<#7~(}H2BWrJyk;PV}6"
    "Y5ypi7N8xN)&muIo8(ZA^OE+KELWTC)cujx(>&-X_aPwzyI;$u#vb)vv%{XWHSLK-L@jr}icNO8`xR`u%N^RaX@bk$uU*q!?oc8>"
    "!R78-E8XRq8#-IMn?(z6OSsMak6rZk+rq*9<s6aomTF65zZ(f-58hWz!uH=>O^Q8uhcyY?f15Qa_Tasil+FGyZs;qYf%T01@8J@G"
    "0|sXjAR3!A;DDi-1c*i^4LD$6CIO;xNdpcTmPvqURG7fFXzbqZ)^yaaUEhoqb@#{Y+^HUi_PFM7;T2Xg_x>n2k|gj;nnLN$9<E2O"
    "{r&fV3Hk7rE|E{0l+W9I^oSw%$BDRmrwysO?V6^cs@fDIZyx^G{e3z*yk$tE|CO)Hktgzr{xk^_Y6g=zo`(F`4>P}2wx<7;Y+GIw"
    "HA@YH6xUmh=NLcYL6`hX@w=$>OM&*mHn-#1$dCOnB)Ktv5KFi*e*l}{#&8jit;nJ)P*3}3^i=+g{9!cV8TmtK$}<{Rca!*x@a=p1"
    "S6iuW@>&19pUI!M|5iTXdHZkbQ=a$0vK{U79(bY8eBRr{<c`kBH1lQM+9vPM=IXPS<A(rxU+W@*`p;%@-yP4;gN`45$vDKp%?bP?"
    "pab8L2N4I8=2{LO9IZs)G0{o{9ty2Q;1SSLgg>Zi5s>R?5is?xMZhGy76H@oV#L7t*-8YSmaRnK+1N@1o`kJL;JMdQgl|W*2rwa9"
    "1UL^Z0w(&k2$=F0BL)r)S0eC;a3ul{1Xm*P_-`cw5BruPd}E?TfF02yz=LQJ;61bmSXLlL44jm%MBusTN(7#Qu0-IO=Sl>ga4tpo"
    "OA@pQSe&3mz%m6b0v0T25wLV2ih#|FMl90d9ylYigRi0_TF+APWS))U$vo@ClX-S2A{(<vJeg;Ucrwol@noL;;mJJ96OoPC9G=Xx"
    "HawYUXLvHt!ti9CZHdUntO`%&*%O}3vm`v3XG3^0&w4~;V|Ifl^DG8W=Gh9K%(D_anP(p&vN6lRlX*6QC-bZUPv+SHp3JiV5!u+V"
    "&y#sWJx}Hh?>w0|r1NCnFn%bj@@smfS8YaKJbifhb3_5}hnNa@9mG_?+aIO^UiQQkzHwnHz;`eeU^$oya2reo7>$_1_ZUpY-XtYU"
    "u{Zt5Qh=#oD!@;~6uy;UD!@fB6<{Ek3h)k01=xl`#htNLKK6q7n0$Tq%I%r=_}sVyoYvhj!!+62L?F=g^$_R{^bqJE^bqJX6cE1~"
    "(L<nT(L<oK(L<pB(L<n1Qb7D(N)LgKOAmp*Ob>zXO%H({PXX~eK|KWeMLh(%N<9R6Pdx-WR0YJ(%JdM((ex0=*z^#{-}Dg3<`fV="
    "x6?x))6+vB@6$sd3)Dj(CsaWE3{ek(d{Ga9>`@PaTv88#%u)gI^GrPivQ9k&a!@@4GEzMR@>3p!R(8~7Rgc)%i|t<{@dt|{SR$~w"
    "taxy=tavc5ta$LL;dtMYvf{ygvf{yLvf{y0vf{x$hU0yw$chJ3$chL5$BGB5$BGA67moK094j8Y8Y>=b87m$f7%LvkRyf}GRjhch"
    "P^@@xORRV>Myz=7K;d}b?y%y)*|6fl#IWMQudw35nuOzh7s84M!@-INZ^4QO8^MYP#}JP9%>gSOd;lvRhJ02$jP9&>7{~|WyVDrv"
    "w0`yK;7CmzySGO+xK*y%$^Lnd<9ZyHHF_MTHF_MjHF_MzMf!nZU8BcgUZclhU!zAGpwXi(5a|bOf<}+FL8C_-q0ytQ(CE=-i1Y)t"
    "L!(C<qS2!*(df~pX!K}XMEU_6qtT<S(dg0UX!K}%G<vi_BK?3Z(&*79Y4m8DG<vjA8a>)7k$%8tY4m8jG<vjQ8a>)FjUH{9NIziP"
    "G<vjg8a>)NjUH{DMvt~HroYM8?mOAhk6a!AuXkZQfbRf>0N(;i0iUl;-Sm_b`}kvS?(<BC^DU(i;Co6b;4>}tEY~;itqgsGwxUm*"
    "=hAx`wW(6T!O~D2#do_xfNyuDfL&cVN~<fQ_E`w<{j(I%*OjBhx-x3Xg#h1^3jw|<mjZUB{3NZEM@_yE;JbV&pfBYoiKRT6I0ylL"
    "<{$+4se=@-E9IZkN_jLD5d!>NL<;Cj`KQEE9!+nA06)JG0{jF=3fPtM)3j0^O_+oLKVy;t`ci(HSjwYGm=NG+VM2hPhDiatQht_J"
    "%A;wW5a8!^Qb1qI&k{>{G*uJ={9I88@RLO;U{}h|(@J?X`4j^D>{ANpOZj<XDUT+!LV%yq3ITpfD+TOI`9)eOkEX~%fS)5v0evaI"
    "kd$&msko`G%Eg90@|(Lu(l+(ntSRzf*NRizwc>0Sn_X;!nMk)}qgv&3{Pu2F4Oa(#fnU|=x-shoo$TGeD>yMV-FzzVU?B(t+8rTR"
    "wYJWwT<k9E?^;X$r|fw9x2>+*5zbWIQ5v*~;-aKN>QrwiV0(1N8`I2}<KfqfVqEd<ACI;hb-JB5|M|a1ukymqZL`T<nX0BA-EX&c"
    "P0#KTRk1tL)Ejy>EBg0YKBr=#U#?6|kKxgSBKu`Me?-`q#l5Xec5bSsZEpjdcguF&Q)X0CvkQB(Z0I!*{X(S6C6)b`yxa9^9P@EQ"
    "CHx(8QqWd-*&Dmq63RvPgTv6zZj;d;vh(@xtzEA}yt25?p8Wj0XI@t2-IBJ6F{?WVo!PJ1hs`2*Q7>s<nJa60##z293+r}!qoqj&"
    "9U|CJD<at2wzAnT^>SrQ=vlqC)yCZRxZjMs8`?OIu$481LtW$rHRtSYZbG;Bu0>2$)_3`wIsjtP-foTKyrC{3yEJPXq<qO&=GMYP"
    "TDt$bA<mn!=pOzox7q13Z(R>G3YwYQ8gJ~fGK(CqhU(G0%zppkwqYK}T-eICb&u)d9U~|C@_UW?x1k1N%`*Fyo?8I-XIZs9%mrts"
    "n=AJn6xHg@UIo2ydzS`KC$yE%<0si=J9kfX?{S^vw6~AroR$S`)kN<<sejJS^4r^B-MT0XtXD3Yp4XqQqa)UtUD)hju6nFYu%6Fy"
    "dctr;-!<86cIrqcmR`wTw$(a#HOGZ5n<d;>C&=7>+68qf^{!husmhXSRrOzLegWKhOMAXTb0!tt+$_H_^G)~2ty!Dw6>W##u0xOg"
    "c)p~SfEDyoTZw~}b?s0e%!)2(8M>I98WgmaWtp$-U*C(LS`Y2tPm30)S`@*%I;PtO(D4-&_RL(B-PqgR*NmER_LdIqqD{L(WxurR"
    "it3=DYVvhiK?n1o{eE$$%c7*(nJ@C%27&qd9xm;a!rW*3C7sITZZU7DGk9N6y(sTZ=nm@^ujYbGLDQP;y`6Veo5s%It<Bo`vY{26"
    "`9UM8>`gbUG&ZMUm9DG`QcCCr-c{x{Uw55JQ{`sYpVUi3BgFi+4sb4QwSOHS-O$;%k0HBOR?_yQW%ink0A5W=d$N`da^6#uUfTMg"
    "pQJIWGFMl&yP|itp$h$Ff0Xk{r{=EQn0?U9xUJBrp*fE00dlGUr2_;&CuU>TSX70f;&r9o&A)6%09sR<S5(t%5aqhv8aqldKr|rb"
    "*`*WDyNdXc25{P=wQ+SbpWg;~Z_C2m!96+wIg+`hp|h(>f2@qV>90i@<b0xD1nSXNu^m*(;y&LFyo)^h)!dt^3bT%>Vna8%tv^LU"
    "G&)%Cx+}r%ZfVzQG8xp)zlI;#vTU<Y7CX5Qh8(5?o-RwfeQ57pNxshQO|(+1$s^}*eaGwDC84NqTG?$+aAFEFu4Nqro#k%7!2Q~F"
    "X78yvx?SiDbyRJ=b$4VhsK+~@ZDLJ?SZ}Z+r}&IEFSgfqzTNe<>w`=B^~`MYrpbe}cjbR*D2J-ylysl;I6G7Jr_Eef7G%7%>m}VL"
    "jtVdB!i~Mov(V`I?c4tWBy@>a"
)
_SHIP_DATA = None


def ship_data():
    """The built-in ship tables, decoded once."""
    global _SHIP_DATA
    if _SHIP_DATA is None:
        _SHIP_DATA = json.loads(zlib.decompress(base64.b85decode("".join(SHIP_DATA_B85))).decode("utf-8"))
    return _SHIP_DATA


_DB = None


def ship_db():
    global _DB
    if _DB is None:
        _DB = Eddb(ship_data()["eddb"])
    return _DB


# ── The tables ────────────────────────────────────────────────────────────────

@dataclass
class Module:
    id: int
    fdname: str
    mtype: str = ""
    cls: Optional[int] = None
    rating: str = ""
    name: str = ""
    mount: str = ""


@dataclass
class Ship:
    id: int
    fdname: str
    name: str
    slots: dict = field(default_factory=dict)       # group → [size, …]
    slotnames: dict = field(default_factory=dict)   # group → [journal slot, …]
    #: Hull-only modules (bulkheads), by EDSY id: the same ids recur per hull.
    modules: dict = field(default_factory=dict)


@dataclass
class Blueprint:
    key: str
    fdname: str
    name: str
    maxgrade: int
    #: One {material key: count} per grade, grade 1 first.
    mats: list = field(default_factory=list)


@dataclass
class Effect:
    key: str
    fdname: str
    name: str
    mats: dict = field(default_factory=dict)


@dataclass
class Material:
    key: str
    fdname: str
    name: str
    kind: str          # raw | mfc | enc
    group: int         # the trader's column; 0 cannot be traded
    grade: int         # rarity, 1–5


#: The core slots, in EDSY's component order.
CORE_SLOTS = ("Armour", "PowerPlant", "MainEngines", "FrameShiftDrive",
              "LifeSupport", "PowerDistributor", "Radar", "FuelTank")
SLOT_GROUPS = ("hardpoint", "utility", "component", "military", "internal")
_HP_SIZE = ("Tiny", "Small", "Medium", "Large", "Huge")


class Eddb:
    """EDSY's reference data, indexed for lookups."""

    def __init__(self, raw: dict) -> None:
        self.version = raw.get("version")
        self.ships: dict[int, Ship] = {}
        self.ship_by_fd: dict[str, Ship] = {}
        self.modules: dict[int, Module] = {}
        self.module_by_fd: dict[str, Module] = {}
        self.blueprints: dict[str, Blueprint] = {}
        self.effects: dict[str, Effect] = {}
        self.mtypes: dict[str, dict] = {}
        self.materials: dict[str, Material] = {}
        self.material_by_fd: dict[str, Material] = {}

        for mid, rec in (raw.get("module") or {}).items():
            self._add_module(mid, rec)
        for sid, rec in (raw.get("ship") or {}).items():
            if not isinstance(rec, dict) or not rec.get("fdname"):
                continue
            ship = Ship(int(sid), rec["fdname"], rec.get("name") or rec["fdname"],
                        {g: list(v or []) for g, v in (rec.get("slots") or {}).items()},
                        {g: list(v or []) for g, v in (rec.get("slotnames") or {}).items()})
            self.ships[ship.id] = ship
            self.ship_by_fd[ship.fdname.lower()] = ship
            for mid, mrec in (rec.get("module") or {}).items():
                self._add_module(mid, mrec, mtype="cbh", ship=ship)
        for key, rec in (raw.get("blueprint") or {}).items():
            if isinstance(rec, dict) and rec.get("fdname"):
                self.blueprints[key] = Blueprint(
                    key, rec["fdname"], rec.get("name") or key,
                    int(rec.get("maxgrade") or 0),
                    [dict(g or {}) for g in (rec.get("mats") or [])])
        for key, rec in (raw.get("expeffect") or {}).items():
            if isinstance(rec, dict) and rec.get("fdname"):
                self.effects[key] = Effect(key, rec["fdname"], rec.get("name") or key,
                                           dict(rec.get("mats") or {}))
        for key, rec in (raw.get("mtype") or {}).items():
            if isinstance(rec, dict):
                self.mtypes[key] = {"name": rec.get("name") or key,
                                    "blueprints": list(rec.get("blueprints") or []),
                                    "expeffects": list(rec.get("expeffects") or [])}
        for key, rec in (raw.get("material") or {}).items():
            if isinstance(rec, dict) and rec.get("fdname"):
                mat = Material(key, rec["fdname"], (rec.get("name") or key).strip(),
                               rec.get("mattype") or "", int(rec.get("matgrp") or 0),
                               int(rec.get("rarity") or 0))
                self.materials[key] = mat
                self.material_by_fd[mat.fdname.lower()] = mat

    def _add_module(self, mid, rec, mtype: str = "", ship: Optional[Ship] = None) -> None:
        if not isinstance(rec, dict) or not rec.get("fdname"):
            return
        try:
            num = int(mid)
        except ValueError:
            return
        mod = Module(num, rec["fdname"], rec.get("mtype") or mtype,
                     rec.get("class"), rec.get("rating") or "", rec.get("name") or "",
                     rec.get("mount") or "")
        if ship is not None:
            ship.modules[num] = mod
        else:
            self.modules.setdefault(num, mod)
        self.module_by_fd.setdefault(mod.fdname.lower(), mod)

    # ── Lookups ───────────────────────────────────────────────────────────────

    def module(self, item: str) -> Optional[Module]:
        return self.module_by_fd.get((item or "").lower())

    def ship(self, fdname: str) -> Optional[Ship]:
        return self.ship_by_fd.get((fdname or "").lower())

    def blueprint(self, fdname: str, item: str = "") -> Optional[Blueprint]:
        """The blueprint a journal BlueprintName names; where several module
        types share the name, the one legal for ``item``."""
        want = (fdname or "").lower()
        hits = [b for b in self.blueprints.values() if b.fdname.lower() == want]
        if len(hits) > 1 and item:
            mod = self.module(item)
            legal = set(self.mtypes.get(mod.mtype if mod else "", {}).get("blueprints", []))
            hits = [b for b in hits if b.key in legal] or hits
        return hits[0] if hits else None

    def effect(self, fdname: str) -> Optional[Effect]:
        want = (fdname or "").lower()
        return next((e for e in self.effects.values() if e.fdname.lower() == want), None)

    def material(self, key: str) -> Optional[Material]:
        return self.materials.get(key) or self.material_by_fd.get((key or "").lower())

    def slot_name(self, ship: Ship, group: str, num: int) -> str:
        """The journal's name for slot ``num`` of a slot group."""
        names = ship.slotnames.get(group) or []
        if num < len(names) and names[num]:
            return names[num]
        sizes = ship.slots.get(group) or []
        size = sizes[num] if num < len(sizes) else 0
        if group == "hardpoint":
            n = sum(1 for s in sizes[:num + 1] if s == size)
            return f"{_HP_SIZE[size] if size < len(_HP_SIZE) else 'Unknown'}Hardpoint{n}"
        if group == "utility":
            return f"TinyHardpoint{num + 1}"
        if group == "component":
            return CORE_SLOTS[num] if num < len(CORE_SLOTS) else f"Core{num + 1}"
        if group == "military":
            return f"Military{num + 1:02d}"
        return f"Slot{num + 1:02d}_Size{size}"

    def ship_types(self) -> list[tuple[str, str]]:
        """(journal id, name) for every hull, by name."""
        return sorted(((s.fdname.lower(), s.name) for s in self.ships.values()),
                      key=lambda p: p[1].lower())


# ── Recipes the journal shows ────────────────────────────────────────────────

#: (blueprint fdname lower, grade) → {material: count}, and
#: ("fx", effect fdname lower) → {material: count}, from EngineerCraft.
OBSERVED: dict[tuple, dict[str, int]] = {}
_reported: set = set()


def _table_recipe(db: Eddb, key: tuple, item: str) -> Optional[dict]:
    if key[0] == "fx":
        fx = db.effect(key[1])
        mats = fx.mats if fx else None
    else:
        bp = db.blueprint(key[0], item)
        mats = bp.mats[key[1] - 1] if bp and 0 < key[1] <= len(bp.mats) else None
    if mats is None:
        return None
    out = {}
    for k, v in mats.items():
        m = db.material(k)
        out[m.fdname.lower() if m else k] = int(v)
    return out


def observe_craft(event: dict, db: Optional[Eddb] = None) -> None:
    """Keep the recipe an EngineerCraft shows, and log once where the table
    disagrees with it."""
    ing = {str(i.get("Name") or "").lower(): int(i.get("Count") or 0)
           for i in event.get("Ingredients") or [] if i.get("Name")}
    if not ing:
        return
    fx = str(event.get("ApplyExperimentalEffect") or "")
    if fx:
        key = ("fx", fx.lower())
    elif event.get("BlueprintName") and event.get("Level"):
        key = (str(event["BlueprintName"]).lower(), int(event["Level"]))
    else:
        return
    OBSERVED[key] = ing



def recipe(db: Eddb, blueprint: str, grade: int, item: str = "") -> Optional[dict]:
    """{material fdname lower: count} for one roll: the journal's when seen."""
    key = (blueprint.lower(), grade)
    return OBSERVED.get(key) or _table_recipe(db, key, item)


def effect_recipe(db: Eddb, effect: str) -> Optional[dict]:
    key = ("fx", effect.lower())
    return OBSERVED.get(key) or _table_recipe(db, key, "")


# ── Builds (EDSY, Coriolis, EDOMH, SLEF, Loadout) ─────────────────────────────

class BuildError(ValueError):
    """Text that is not a build this module can read, said plainly."""


Fetch = Callable[[str], str]


# ── Entry point ──────────────────────────────────────────────────────────────

def parse_build(text: str, fetch: Optional[Fetch] = None, db=None) -> tuple[dict, list[str]]:
    """(build, warnings) from a link or JSON. Raises BuildError."""
    raw = (text or "").strip()
    if not raw:
        raise BuildError("Nothing to import.")
    warnings: list[str] = []
    if raw[0] in "[{":
        try:
            obj = json.loads(raw)
        except ValueError as exc:
            raise BuildError(f"Not valid JSON: {exc}") from None
        return _from_json(obj, db, warnings), warnings
    url = raw.split()[0]
    return _from_url(url, fetch, db, warnings, hops=0), warnings


def _from_url(url: str, fetch, db, warnings, hops: int) -> dict:
    if hops > 3:
        raise BuildError("The link redirects too many times.")
    low = url.lower()
    if low.startswith("edomh://"):
        return from_edomh(decode_edomh_uri(url), db, warnings, url)
    parsed = urllib.parse.urlparse(url if "://" in url else "https://" + url)
    try:
        host = (parsed.hostname or "").lower()
    except ValueError:
        host = ""
    if _on(host, "edsy.org"):
        frag = parsed.fragment or ""
        m = re.search(r"(?:^|/)L=([^/&]+)", frag)
        if m:
            build = from_edsy_hash(urllib.parse.unquote(m.group(1)), db, warnings)
            build["url"] = url
            return build
        m = re.search(r"(?:^|/)I=([^/&]+)", frag)
        if m:
            build = _from_json(decode_coriolis(m.group(1)), db, warnings)
            build["source"] = "EDSY"
            build["url"] = url
            return build
        if parsed.path.startswith("/s/"):
            return _from_url(_follow(url, fetch), fetch, db, warnings, hops + 1)
        raise BuildError("That EDSY link has no build in it (no #/L=…).")
    if _on(host, "coriolis.io") or _on(host, "coriolis.edcd.io"):
        data = urllib.parse.parse_qs(parsed.query).get("data")
        if data:
            build = _from_json(decode_coriolis(data[0]), db, warnings)
            build["source"] = "Coriolis"
            build["url"] = url
            return build
        raise BuildError("That Coriolis link has no build in it (no import?data=…). "
                         "Use Coriolis's Export → SLEF, or its share link.")
    if _on(host, "orbis.zone"):
        return _from_url(_follow(url, fetch), fetch, db, warnings, hops + 1)
    if _on(host, "edomh.nl"):
        target = _follow(url, fetch)
        if not target.lower().startswith("edomh://"):
            raise BuildError("That EDOMH link did not lead to a ship.")
        return _from_url(target, fetch, db, warnings, hops + 1)
    raise BuildError("Not a ship build link this reads: EDSY, Coriolis, EDOMH, or SLEF/Loadout JSON.")


def _on(host: str, domain: str) -> bool:
    """``host`` is ``domain`` or one of its subdomains."""
    return host == domain or host.endswith("." + domain)


def _follow(url: str, fetch: Optional[Fetch]) -> str:
    if fetch is None:
        raise BuildError("Short links need the network to follow.")
    try:
        target = fetch(url)
    except BuildError:
        raise
    except Exception as exc:
        raise BuildError(f"Could not follow {url}: {type(exc).__name__}: {exc}") from None
    if not target:
        raise BuildError(f"{url} did not redirect anywhere.")
    return target


def redirect_target(url: str, timeout: float = 20) -> str:
    """Where a short link points, read from its redirect without following
    it (edomh:// is not a scheme urllib opens)."""
    import urllib.error
    import urllib.request

    class _Stop(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, *a, **k):
            return None

    opener = urllib.request.build_opener(_Stop)
    req = urllib.request.Request(url, headers={"User-Agent": "ed-eng-live"})
    try:
        with opener.open(req, timeout=timeout) as resp:
            body = resp.read(65536).decode("utf-8", "replace")
    except urllib.error.HTTPError as exc:
        if exc.code in (301, 302, 303, 307, 308) and exc.headers.get("Location"):
            return urllib.parse.urljoin(url, exc.headers["Location"])
        raise
    m = re.search(r"""(?:url=|location\.(?:href|replace)\(?\s*=?\s*)['"]?([^'"\s>)]+)""",
                  body, re.I)
    if m:
        return urllib.parse.urljoin(url, m.group(1))
    raise BuildError(f"{url} did not redirect anywhere.")


# ── JSON: SLEF, Loadout, EDOMH ───────────────────────────────────────────────

def _from_json(obj: Any, db, warnings: list[str]) -> dict:
    if isinstance(obj, list):
        if not obj:
            raise BuildError("The SLEF list is empty.")
        if len(obj) > 1:
            warnings.append(f"The SLEF holds {len(obj)} ships; the first was read.")
        obj = obj[0]
    if not isinstance(obj, dict):
        raise BuildError("Not a ship build.")
    if obj.get("event") == "ship" and "shipConfiguration" in obj:
        return from_edomh(obj, db, warnings)
    if "data" in obj and isinstance(obj["data"], dict):
        header = obj.get("header") or {}
        build = from_loadout(obj["data"])
        build["source"] = str(header.get("appName") or "SLEF")
        if header.get("appURL"):
            build["url"] = str(header["appURL"])
        return build
    if "Modules" in obj and "Ship" in obj:
        return from_loadout(obj)
    raise BuildError("JSON, but not SLEF, a Loadout event or an EDOMH ship.")


def from_loadout(ev: dict, source: str = "Loadout") -> dict:
    """A build from a journal Loadout event (or SLEF's data)."""
    ship = str(ev.get("Ship") or "").strip().lower()
    if not ship:
        raise BuildError("The build names no ship.")
    mods = []
    for m in ev.get("Modules") or []:
        slot = str(m.get("Slot") or "")
        item = str(m.get("Item") or "").strip().lower()
        if not slot or not item:
            continue
        eng = m.get("Engineering") or {}
        out = {"slot": slot, "item": item, "on": bool(m.get("On", True)),
               "priority": int(m.get("Priority") or 0)}
        if eng.get("BlueprintName") or eng.get("ExperimentalEffect"):
            e = {}
            if eng.get("BlueprintName"):
                e["BlueprintName"] = str(eng["BlueprintName"])
                e["Level"] = int(eng.get("Level") or 0)
                e["Quality"] = float(eng.get("Quality") or 0)
            if eng.get("ExperimentalEffect"):
                e["ExperimentalEffect"] = str(eng["ExperimentalEffect"])
            out["engineering"] = e
        mods.append(out)
    return {"ship": ship, "name": str(ev.get("ShipName") or ""),
            "ident": str(ev.get("ShipIdent") or ""), "source": source, "url": "",
            "modules": mods}


# ── Export ───────────────────────────────────────────────────────────────────
#
# EDSY and Coriolis read a Loadout event, gzipped and base64'd, from a link;
# Inara and most other tools take SLEF, pasted.

def to_loadout(build: dict) -> dict:
    """A build as the journal's Loadout event."""
    mods = []
    for m in build.get("modules") or []:
        item = str(m.get("item") or m.get("name_internal") or "")
        if not m.get("slot") or not item:
            continue
        row = {"Slot": str(m["slot"]), "Item": item.lower(), "On": bool(m.get("on", True)),
               "Priority": int(m.get("priority") or 0)}
        eng = m.get("engineering") or {}
        if eng.get("BlueprintName"):
            e = {"BlueprintName": str(eng["BlueprintName"]),
                 "Level": int(eng.get("Level") or 1),
                 "Quality": float(eng.get("Quality") if eng.get("Quality") is not None else 1)}
            if eng.get("ExperimentalEffect"):
                e["ExperimentalEffect"] = str(eng["ExperimentalEffect"])
            if eng.get("Modifiers"):
                e["Modifiers"] = list(eng["Modifiers"])
            row["Engineering"] = e
        mods.append(row)
    return {"event": "Loadout", "Ship": str(build.get("ship") or "").lower(),
            "ShipName": str(build.get("name") or ""), "ShipIdent": str(build.get("ident") or ""),
            "Modules": mods}


def _packed(build: dict) -> str:
    raw = json.dumps(to_loadout(build), ensure_ascii=False, sort_keys=True,
                     separators=(",", ":")).encode("utf-8")
    return base64.urlsafe_b64encode(gzip.compress(raw)).decode().replace("=", "%3D")


def edsy_url(build: dict) -> str:
    return "https://edsy.org/#/I=" + _packed(build)


def coriolis_url(build: dict) -> str:
    return "https://coriolis.io/import?data=" + _packed(build)


def slef(build: dict) -> str:
    """SLEF, for Inara and the tools that take it pasted."""
    return json.dumps([{"header": {"appName": "ed-eng-live", "appVersion": "1"},
                        "data": to_loadout(build)}], ensure_ascii=False)


def decode_coriolis(data: str) -> Any:
    """Coriolis's import data: base64 of gzipped SLEF JSON."""
    # parse_qs has already unquoted it, and read a bare "+" as a space.
    s = urllib.parse.unquote(data).replace(" ", "+")
    s += "=" * (-len(s) % 4)
    try:
        raw = base64.b64decode(s.replace("-", "+").replace("_", "/"))
        return json.loads(gzip.decompress(raw).decode("utf-8"))
    except Exception as exc:
        raise BuildError(f"The Coriolis link's data could not be read: {exc}") from None


# ── EDSY build hashes ────────────────────────────────────────────────────────

_HASH = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_-"
_HASH_NUM = {c: i for i, c in enumerate(_HASH)}
_HASHT = " !\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~"


def _dec(h: str) -> int:
    n = 0
    for c in h:
        n = (n << 6) | _HASH_NUM.get(c, 0)
    return n


def _dec_text(h: str) -> str:
    out, i = [], 0
    while i < len(h):
        c1 = _HASH_NUM.get(h[i])
        i += 1
        if c1 is None:
            continue
        if c1 < 62:
            out.append(_HASH[c1])
        elif c1 == 62:
            c2 = _HASH_NUM.get(h[i:i + 1], 0) if i < len(h) else 0
            i += 1
            out.append(_HASHT[c2] if c2 < len(_HASHT) else "")
        else:
            a = _HASH_NUM.get(h[i:i + 1], 0) if i < len(h) else 0
            b = _HASH_NUM.get(h[i + 1:i + 2], 0) if i + 1 < len(h) else 0
            i += 2
            out.append(chr(((a << 6) | b) + 0x7F))
    return "".join(out)


#: The oldest build hash read here; older ones are re-saved by EDSY itself.
EDSY_MIN_VERSION = 15


def _edsy_maps(version: int) -> dict:
    """EDSY's id and slot renumberings for a hash older than its current one."""
    slotnum: dict = {}
    module: dict = {}
    if version <= 16:
        module.update({86220: 86250, 86222: 86262, 86310: 86330, 86312: 86352})
    if version <= 18:
        slotnum.setdefault(46, {})["hardpoint"] = [4, 5, 0, 1, 2, 3]
    if version <= 19:
        slotnum.setdefault(32, {})["internal"] = list(range(1, 10))
        slotnum.setdefault(33, {})["internal"] = list(range(2, 12))
        slotnum.setdefault(3, {})["internal"] = list(range(1, 10))
        slotnum.setdefault(4, {})["internal"] = list(range(1, 10))
    return {"slotnum": slotnum, "module": module}


def _need_db(db, what: str):
    if db is None:
        raise BuildError(f"{what} needs the engineering tables, which could not be read.")
    return db


def from_edsy_hash(buildhash: str, db, warnings: list[str]) -> dict:
    """A build from the L= part of an EDSY link."""
    db = _need_db(db, "An EDSY link")
    h = buildhash.strip()
    if not h:
        raise BuildError("The EDSY link is empty.")
    version = _dec(h[0])
    if version < EDSY_MIN_VERSION:
        raise BuildError("That EDSY link is from an old version of EDSY. Open it in "
                         "EDSY and copy the link again.")
    maps = _edsy_maps(version)
    chunks = h[1:].split(",")
    chunks += [""] * (8 - len(chunks))
    groups = dict(zip(("ship", "hardpoint", "utility", "component", "military",
                       "internal", "name", "nametag"), chunks))
    ship_chunk = groups["ship"]
    i = 0
    shipid = _dec(ship_chunk[i:i + 1]); i += 1
    ship = db.ships.get(shipid)
    if ship is None:
        raise BuildError(f"EDSY ship #{shipid} is not in this script's tables; a "
                         "release of ed-eng-live newer than the hull will know it.")
    i += 1                                        # discounts
    costbits = _dec(ship_chunk[i:i + 1]); i += 1
    i += ((costbits >> 4) & 0x3) + 2              # hull cost
    i += 1 + 2                                    # crew and distributor
    mods: list[dict] = []
    hatch = ship_chunk[i:]
    if hatch:
        m = _edsy_module(hatch, None, ship, db, maps, warnings, "CargoHatch")
        if m:
            m["slot"] = "CargoHatch"
            mods.append(m)
    for group in ("hardpoint", "utility", "component", "military", "internal"):
        chunk = groups[group]
        j = n = 0
        remap = (maps["slotnum"].get(shipid) or {}).get(group)
        while j < len(chunk):
            start = j
            modid = _dec(chunk[j:j + 3]); j += 3
            if modid >= 199900:
                n += modid - 199900
                continue
            slotbits = _dec(chunk[j:j + 1]); j += 1
            if slotbits & 0x20:
                cb = _dec(chunk[j:j + 1]); j += 1
                j += ((cb >> 4) & 0x3) + 2
            else:
                j += 1
            if slotbits & 0x10:
                j += 2 + 2
                nummods = _dec(chunk[j:j + 1]); j += 1
                j += nummods * 4
            slotnum = remap[n] if remap and n < len(remap) else n
            n += 1
            slot = db.slot_name(ship, group, slotnum)
            m = _edsy_module(chunk[start:j], group, ship, db, maps, warnings, slot)
            if m:
                m["slot"] = slot
                mods.append(m)
    return {"ship": ship.fdname.lower(),
            "name": _dec_text(groups["name"]) if groups["name"] else "",
            "ident": _dec_text(groups["nametag"]) if groups["nametag"] else "",
            "source": "EDSY", "url": "", "modules": mods}


def _edsy_module(h: str, group, ship, db, maps, warnings, slot) -> Optional[dict]:
    i = 0
    modid = _dec(h[i:i + 3]); i += 3
    modid = max(0, maps["module"].get(modid, modid)) & 0x1FFFF
    mod = ship.modules.get(modid) or db.modules.get(modid)
    if mod is None:
        warnings.append(f"{slot}: EDSY module #{modid} is unknown; left out.")
        return None
    slotbits = _dec(h[i:i + 1]); i += 1
    out = {"item": mod.fdname.lower(), "on": not (slotbits & 0x8),
           "priority": slotbits & 0x7}
    if slotbits & 0x20:
        cb = _dec(h[i:i + 1]); i += 1
        i += ((cb >> 4) & 0x3) + 2
    else:
        i += 1
    if slotbits & 0x10:
        engbits = _dec(h[i:i + 2]); i += 2
        roll = _dec(h[i:i + 2]) / 4000.0; i += 2
        mtype = db.mtypes.get(mod.mtype) or {}
        bpidx = (engbits >> 7) & 0xF
        grade = (engbits >> 4) & 0x7
        expidx = engbits & 0xF
        eng: dict = {}
        bps = mtype.get("blueprints") or []
        if bpidx and bpidx <= len(bps):
            bp = db.blueprints.get(bps[bpidx - 1])
            if bp is not None:
                eng.update({"BlueprintName": bp.fdname, "Level": grade,
                            "Quality": round(min(1.0, roll), 4)})
        exps = mtype.get("expeffects") or []
        if expidx and expidx <= len(exps):
            ex = db.effects.get(exps[expidx - 1])
            if ex is not None:
                eng["ExperimentalEffect"] = ex.fdname
        if eng:
            out["engineering"] = eng
    return out


# ── EDOMH ships ──────────────────────────────────────────────────────────────

_EDOMH_PREFIX = "edomh://ship/?"


def decode_edomh_uri(uri: str) -> dict:
    """edomh://ship/?<base64url(zlib(json))> as EDOMH's ship JSON."""
    if not uri.lower().startswith(_EDOMH_PREFIX):
        raise BuildError("Not an EDOMH ship address.")
    enc = uri[len(_EDOMH_PREFIX):]
    enc += "=" * (-len(enc) % 4)
    try:
        obj = json.loads(zlib.decompress(base64.urlsafe_b64decode(enc)).decode("utf-8"))
    except Exception as exc:
        raise BuildError(f"The EDOMH ship could not be read: {exc}") from None
    if obj.get("event") != "ship" or "shipConfiguration" not in obj:
        raise BuildError("The EDOMH link holds no ship.")
    return obj


def _norm(s: str) -> str:
    return re.sub(r"[^A-Z0-9]+", "", (s or "").upper())


#: EDOMH hull names that do not normalize onto the journal's.
_EDOMH_SHIPS = {
    "LYNX_HIGHLINER": "mediumtransport01", "KESTREL_MK_II": "smallcombat01_nx",
    "PANTHER_CLIPPER_MK_II": "panthermkii", "TYPE_9_MILITARY": "type9_military",
}

#: EDOMH module names that differ from the game's.
_EDOMH_NAMES = {
    "FRAMESHIFTDRIVEBOOSTER": ["Guardian Frame Shift Drive Booster"],
    "FRAMESHIFTDRIVEOVERCHARGE": ["Frame Shift Drive (SCO)"],
    "FIGHTERHANGAR": ["Vessel Hangar"],
    "MKIIFIGHTERHANGAR": ["Mk II Vessel Hangar"],
    "LARGECARGORACK": ["Mk II Cargo Rack"],
    "GUARDIANSHIELDREINFORCEMENTPACKAGE": ["Guardian Shield Reinforcement Package",
                                           "Guardian Shield Reinforcement"],
    "HULLREINFORCEMENTPACKAGE": ["Hull Reinforcement Package", "Hull Reinforcement"],
    "MODULEREINFORCEMENTPACKAGE": ["Module Reinforcement Package", "Module Reinforcement"],
    "GUARDIANMODULEREINFORCEMENTPACKAGE": ["Guardian Module Reinforcement Package",
                                           "Guardian Module Reinforcement"],
    "GUARDIANHULLREINFORCEMENTPACKAGE": ["Guardian Hull Reinforcement Package",
                                         "Guardian Hull Reinforcement"],
}
_EDOMH_MKII = {
    "THRUSTERS": ["Mk II Agile Boost Thrusters", "Mk II Gravity Optimised Thrusters",
                  "Mk II Enhanced Performance Thrusters"],
    "FRAMESHIFTDRIVEOVERCHARGE": ["Mk II Supercharge Optimised FSD (SCO)",
                                  "Mk II Supercharge Optimised Frame Shift Drive (SCO)"],
}
_EDOMH_BLUEPRINTS = {
    "DIRTY_DRIVE_TUNING": "Dirty Tuning", "CLEAN_DRIVE_TUNING": "Clean Tuning",
    "DRIVE_STRENGTHENING": "Strengthening",
    "ENHANCED_LOW_POWER_SHIELDS": "Enhanced, Low Power",
    "EXPANDED_PROBE_SCANNING_RADIUS": "Expanded Radius",
    "HIGH_CAPACITY_MAGAZINE": "High Capacity", "INCREASED_CARGO_CAPACITY": "Expanded Cargo Rack",
    "INCREASED_FSD_RANGE": "Increased Range",
    "INCREASED_FSD_RANGE_FASTER_FSD_BOOT_SEQUENCE": "Increased Range",
    "LIGHTWEIGHT": "Light Weight", "LIGHT_WEIGHT_SCANNER": "Light Weight",
    "LONG_RANGE_SCANNER": "Long Range", "LONG_RANGE_WEAPON": "Long Range",
    "MERC_EXTENDED_CARGO_RACK": "Extended Cargo Rack",
    "MERC_SCOOP_RATE_ENHANCED_FUEL_SCOOP": "Scoop Rate Enhanced",
    "RAPID_FIRE_MODIFICATION": "Rapid Fire", "EFFICIENT_WEAPON": "Efficient", "REINFORCED_SHIELDS": "Reinforced",
    "SHORT_RANGE_BLASTER": "Short Range", "STURDY_MOUNT": "Sturdy",
    "THERMAL_RESISTANT_HULL_REINFORCEMENT": "Thermal Resistant",
    "THERMAL_RESISTANT_SHIELDS": "Thermal Resistant",
}
_EDOMH_EFFECTS = {"SUPER_CAPACITOR": "Super Capacitors", "HI_CAP": "Hi-Cap",
                  "LO_DRAW": "Lo-Draw", "MULTI_SERVOS": "Multi-Servos",
                  "MULTI_WEAVE": "Multi-Weave"}
_MOUNTS = {"Fixed": "F", "Gimballed": "G", "Turret": "T"}
_EDOMH_ID = re.compile(r"^(?P<base>.+?)_(?P<cls>\d+)_(?P<rating>[A-I])(?P<rest>(?:_[A-Z0-9]+)*)$")
_EDOMH_ARMOUR = re.compile(r"^.+?_ARMOUR_(?:GRADE_(?P<grade>\d+)|(?P<special>REACTIVE|MIRRORED))$")


def _module_index(db) -> dict:
    """Normalized names → [(module id, class, rating, mount)], from EDSY's
    tables and the built-in outfitting list."""
    idx = getattr(db, "_edomh_index", None)
    if idx is not None:
        return idx
    idx = {}

    def add(name, fd, cls, rating, mount, rank):
        for key, r in ((_norm(name), rank + 2),
                       (_norm(re.sub(r"\s*\([^)]*\)", "", name)), rank)):
            if key:
                idx.setdefault(key, []).append((r, fd, cls, rating, mount))

    for mod in db.modules.values():
        if mod.name:
            add(mod.name, mod.fdname.lower(), mod.cls, mod.rating, mod.mount, 2)
    try:
        for sym, (cls, rating, name, mount) in ship_data()["outfitting"].items():
            add(name, sym, cls, rating, _MOUNTS.get(mount, ""), 1)
    except Exception:
        pass
    db._edomh_index = idx
    return idx


def _edomh_module(item_id: str, ship_fd: str, db) -> str:
    upper = item_id.upper()
    arm = _EDOMH_ARMOUR.fullmatch(upper)
    if arm:
        variant = f"Grade{int(arm.group('grade'))}" if arm.group("grade") \
            else arm.group("special").title()
        fd = f"{ship_fd}_armour_{variant}".lower()
        if db.module(fd) is None:
            raise BuildError(f"No {variant} bulkheads for this hull ({item_id}).")
        return fd
    m = _EDOMH_ID.fullmatch(upper)
    base, cls, rating, mount, flags = upper, None, None, None, set()
    if m:
        base, cls, rating = m.group("base"), int(m.group("cls")), m.group("rating")
        toks = [t for t in (m.group("rest") or "").split("_") if t]
        k = 0
        while k < len(toks):
            t = toks[k]
            if t == "MK" and k + 1 < len(toks) and toks[k + 1] == "II":
                flags.add("mkii"); k += 2; continue
            if t in ("F", "G", "T") and mount is None:
                mount = t
            elif t == "FREE":
                flags.add("free")
            k += 1
    key = _norm(base)
    names = (_EDOMH_MKII.get(key, []) if "mkii" in flags else []) + \
        _EDOMH_NAMES.get(key, []) + [base]
    idx = _module_index(db)
    scored = []
    for pos, name in enumerate(names):
        bonus = (len(names) - pos) * 100
        for r, fd, mcls, mrating, mmount in idx.get(_norm(name), []):
            scored.append((r + bonus, fd, mcls, mrating, mmount))
    if not scored:
        raise BuildError(f"No module is named like {item_id}.")
    wants_free = "free" in flags
    ok = [s for s in scored
          if not (mount and s[4] and s[4] != mount) and s[1].endswith("_free") == wants_free]
    ok = ok or scored

    def size_of(fd):
        sm = re.search(r"size(\d+)", fd.replace("_", ""))
        return int(sm.group(1)) if sm else None

    def rank(s):
        r, fd, mcls, mrating, mmount = s
        size_hit = cls is not None and (mcls == cls or size_of(fd) == cls)
        return (int(size_hit), int(rating is not None and (mrating or "").upper() == rating),
                int(mount is not None and mmount == mount), r)

    best = max(ok, key=rank)
    if cls is not None and best[2] != cls and size_of(best[1]) != cls:
        raise BuildError(f"No class {cls} module matches {item_id}.")
    return best[1]


def _edomh_label(raw: str, item: str, db, kind: str) -> Optional[str]:
    key = raw.upper()
    aliases = _EDOMH_BLUEPRINTS if kind == "bp" else _EDOMH_EFFECTS
    label = aliases.get(key)
    if label is None:
        t = key
        while "_" in t and label is None:
            t = t.rsplit("_", 1)[0]
            label = aliases.get(t)
    want = _norm(label or key.replace("_", " "))
    mod = db.module(item)
    mtype = db.mtypes.get(mod.mtype if mod else "", {})
    table = db.blueprints if kind == "bp" else db.effects
    legal = mtype.get("blueprints" if kind == "bp" else "expeffects", [])
    for k in legal:
        e = table.get(k)
        if e and _norm(e.name) == want:
            return e.fdname
    hits = {e.fdname for e in table.values() if _norm(e.name) == want}
    return hits.pop() if len(hits) == 1 else None


def _edomh_slots(ship) -> dict:
    """EDOMH's slot lists → journal slot names: optional slots are internal
    and military merged, largest first, internal before military."""
    opt = []
    for n, size in enumerate(ship.slots.get("internal") or []):
        opt.append((size, 0, _slot_override(ship, "internal", n)
                    or f"Slot{n + 1:02d}_Size{size}"))
    for n, size in enumerate(ship.slots.get("military") or []):
        opt.append((size, 1, _slot_override(ship, "military", n) or f"Military{n + 1:02d}"))
    opt.sort(key=lambda e: (-e[0], e[1]))
    return {"optional": [e[2] for e in opt]}


def _slot_override(ship, group, n) -> str:
    names = ship.slotnames.get(group) or []
    return names[n] if n < len(names) else ""


def from_edomh(obj: dict, db, warnings: list[str], url: str = "") -> dict:
    """A build from EDOMH's ship JSON."""
    db = _need_db(db, "An EDOMH ship")
    cfg = obj.get("shipConfiguration") or {}
    st = str(cfg.get("shipType") or "")
    ship_fd = _EDOMH_SHIPS.get(st.upper())
    ship = db.ship(ship_fd) if ship_fd else None
    if ship is None:
        want = _norm(st)
        ship = next((s for s in db.ships.values()
                     if _norm(s.fdname) == want or _norm(s.name) == want), None)
    if ship is None:
        raise BuildError(f"EDOMH hull {st!r} is not one this knows.")
    fd = ship.fdname.lower()
    opt = _edomh_slots(ship)["optional"]
    mods: list[dict] = []

    def slot_for(group: str, index: int) -> str:
        if group == "core":
            return CORE_SLOTS[index]
        if group == "optional":
            return opt[index]
        return db.slot_name(ship, group, index)

    def add(entry: dict, slot: str) -> None:
        try:
            item = _edomh_module(str(entry["id"]), fd, db)
        except BuildError as exc:
            warnings.append(f"{slot}: {exc}")
            return
        m = {"slot": slot, "item": item, "on": bool(entry.get("powered", True)),
             "priority": max(0, int(entry.get("powerGroup") or 1) - 1)}
        eng: dict = {}
        for mod in (entry.get("modification") or [])[:1]:
            bp = _edomh_label(str(mod.get("type") or ""), item, db, "bp")
            if bp:
                g = re.search(r"(\d+)", str(mod.get("grade") or ""))
                eng.update({"BlueprintName": bp, "Level": int(g.group(1)) if g else 0,
                            "Quality": float(mod.get("percentComplete") or 0)})
            elif mod.get("type"):
                warnings.append(f"{slot}: blueprint {mod.get('type')} not recognized.")
        for ex in (entry.get("experimentalEffect") or [])[:1]:
            fx = _edomh_label(str(ex.get("type") or ""), item, db, "fx")
            if fx:
                eng["ExperimentalEffect"] = fx
            elif ex.get("type"):
                warnings.append(f"{slot}: experimental {ex.get('type')} not recognized.")
        if eng:
            m["engineering"] = eng
        mods.append(m)

    hatch = cfg.get("cargoHatch") or {}
    if hatch.get("id"):
        mods.append({"slot": "CargoHatch", "item": "modularcargobaydoor",
                     "on": bool(hatch.get("powered", True)),
                     "priority": max(0, int(hatch.get("powerGroup") or 1) - 1)})
    for key, group in (("coreSlots", "core"), ("optionalSlots", "optional"),
                       ("hardpointSlots", "hardpoint"), ("utilitySlots", "utility")):
        for entry in cfg.get(key) or []:
            if not entry.get("id"):
                continue
            try:
                slot = slot_for(group, int(entry.get("index") or 0))
            except (IndexError, ValueError):
                warnings.append(f"EDOMH {group} slot {entry.get('index')} is not on this hull.")
                continue
            add(entry, slot)
    return {"ship": fd, "name": str(cfg.get("name") or ""), "ident": "",
            "source": "EDOMH", "url": url, "modules": mods}


# ── Plan maths ────────────────────────────────────────────────────────────────

#: Kinds of material, in the order the windows list them.
KINDS = (("raw", "Raw"), ("mfc", "Manufactured"), ("enc", "Encoded"))
KIND_LABEL = dict(KINDS)
#: The most of one material a commander can hold, by grade.
CAPS = {1: 300, 2: 250, 3: 200, 4: 150, 5: 100}


def rolls_for(grade: int, fraction: float = 1.0) -> int:
    """Rolls to take ``grade`` from nothing to ``fraction`` complete."""
    if grade <= 0 or fraction <= 0:
        return 0
    return max(1, math.ceil(grade * min(1.0, fraction) - 1e-9))


def _eng(m: Optional[dict]) -> dict:
    return dict((m or {}).get("engineering") or {})


def _bp(e: dict) -> str:
    return str(e.get("BlueprintName") or "").lower()


def _fx(e: dict) -> str:
    return str(e.get("ExperimentalEffect") or "").lower()


@dataclass
class Step:
    """The work left on one slot."""
    slot: str
    item: str                          # the target module
    current: str = ""                  # what is fitted there now
    module: str = ""                   # "" | "purchase" | "stored"
    blueprint: str = ""                # journal BlueprintName
    grades: list = field(default_factory=list)   # [(grade, rolls)]
    effect: str = ""                   # journal ExperimentalEffect
    remove: bool = False               # fitted now, empty in the target

    @property
    def idle(self) -> bool:
        return not (self.module or self.grades or self.effect or self.remove)


def _index(mods) -> dict:
    out = {}
    for m in mods or []:
        slot = str(m.get("slot") or "").lower()
        if slot:
            out[slot] = m
    return out


def _item(m: Optional[dict]) -> str:
    """The module, the free variant a ship comes with counting as the same."""
    i = str((m or {}).get("item") or (m or {}).get("name_internal") or "").lower()
    return i[:-5] if i.endswith("_free") else i


def _stored_match(item: str, want_bp: str, stored: list, used: set) -> Optional[dict]:
    """The stored module of this kind that is furthest along the wanted
    blueprint, not already promised to another slot."""
    best, best_key = None, None
    for i, s in enumerate(stored or []):
        if i in used or _item(s) != item:
            continue
        e = _eng(s)
        key = ((_bp(e) == want_bp) if want_bp else not _bp(e),
               int(e.get("Level") or 0) if _bp(e) == want_bp else 0,
               float(e.get("Quality") or 0))
        if best_key is None or key > best_key:
            best, best_key = (i, s), key
    if best is None:
        return None
    used.add(best[0])
    return best[1]


def delta(current: list, target: dict, stored: Optional[list] = None) -> list[Step]:
    """The work left, slot by slot, in the target's order; slots already as
    planned are left out."""
    cur = _index(current)
    used: set = set()
    steps: list[Step] = []
    seen: set = set()
    for t in (target or {}).get("modules") or []:
        slot = str(t.get("slot") or "")
        key = slot.lower()
        seen.add(key)
        titem = _item(t)
        c = cur.get(key)
        step = Step(slot=slot, item=titem, current=_item(c))
        te = _eng(t)
        if _item(c) == titem:
            base = _eng(c)
        else:
            hit = _stored_match(titem, _bp(te), stored or [], used)
            step.module = "stored" if hit is not None else "purchase"
            base = _eng(hit)
        want = _bp(te)
        if want:
            step.blueprint = str(te.get("BlueprintName"))
            lt = int(te.get("Level") or 0)
            qt = float(te.get("Quality") if te.get("Quality") is not None else 1.0) or 1.0
            if _bp(base) == want:
                lb = int(base.get("Level") or 0)
                qb = float(base.get("Quality") or 0)
            else:
                lb, qb = 0, 1.0
            for g in range(1, lt + 1):
                if g < lb:
                    continue
                if g == lb:
                    goal = qt if g == lt else 1.0
                    if qb + 1e-6 < goal:
                        r = max(1, math.ceil(g * (goal - qb) - 1e-9))
                        step.grades.append((g, r))
                    continue
                step.grades.append((g, rolls_for(g, qt if g == lt else 1.0)))
        if _fx(te) and _fx(te) != _fx(base):
            step.effect = str(te.get("ExperimentalEffect"))
        if not step.idle:
            steps.append(step)
    for key, c in cur.items():
        if key not in seen and _removable(key):
            steps.append(Step(slot=str(c.get("slot") or key), item="", current=_item(c),
                              remove=True))
    return steps


#: Slots a build tool leaves out though the game always fills them.
_KEEP = ("cargohatch", "planetaryapproachsuite", "paintjob", "decal", "shipname",
         "shipid", "shipkit", "weaponcolour", "enginecolour", "vesselvoice",
         "bobble", "stringlights", "nameplate", "datalinkscanner", "codexscanner",
         "discoveryscanner", "colonisation", "shipcockpit", "cargobaydoor")


def _removable(slot: str) -> bool:
    s = slot.lower()
    return not any(s.startswith(k.lower()) for k in _KEEP)


# ── Materials ─────────────────────────────────────────────────────────────────

@dataclass
class Need:
    key: str           # journal name, lower case
    name: str
    kind: str          # raw | mfc | enc | ""
    grade: int
    group: int
    need: int = 0
    have: int = 0

    @property
    def short(self) -> int:
        return max(0, self.need - self.have)


def step_materials(steps: list[Step], db) -> tuple[dict[str, Need], list[str]]:
    """{material: Need} for every step, and what could not be priced. A
    recipe the journal has shown is used over the table's."""
    out: dict[str, Need] = {}
    unknown: list[str] = []

    def add(matkey: str, count: float) -> None:
        mat = db.material(matkey)
        if mat is None:
            unknown.append(matkey)
            return
        k = mat.fdname.lower()
        n = out.get(k)
        if n is None:
            n = out[k] = Need(k, mat.name, mat.kind, mat.grade, mat.group)
        n.need += int(round(count))

    for st in steps:
        for g, rolls in st.grades if st.blueprint else ():
            mats = recipe(db, st.blueprint, g, st.item)
            if mats is None:
                unknown.append(f"{st.blueprint} G{g}")
                continue
            for mk, cnt in mats.items():
                add(mk, cnt * rolls)
        if st.effect:
            mats = effect_recipe(db, st.effect)
            if mats is None:
                unknown.append(st.effect)
                continue
            for mk, cnt in mats.items():
                add(mk, cnt)
    return out, sorted(set(unknown))


def holdings(state) -> dict[str, int]:
    """Every ship material the commander holds, by journal name."""
    out: dict[str, int] = {}
    for bucket in ("materials_raw", "materials_manufactured", "materials_encoded"):
        for k, d in (getattr(state, bucket, None) or {}).items():
            out[str(k).lower()] = int((d or {}).get("count", 0) or 0)
    return out


def shortfall(needs: dict[str, Need], held: dict[str, int]) -> list[Need]:
    """The needs with what is held filled in: kind, then grade, then name."""
    order = {k: i for i, (k, _l) in enumerate(KINDS)}
    rows = []
    for n in needs.values():
        n.have = int(held.get(n.key, 0))
        rows.append(n)
    rows.sort(key=lambda n: (order.get(n.kind, 9), n.group, n.grade, n.name.lower()))
    return rows


# ── Trading ──────────────────────────────────────────────────────────────────

@dataclass
class Trade:
    give: str          # journal name
    give_name: str
    give_count: int
    get: str
    get_name: str
    get_count: int
    kind: str


def trade_ratio(src, dst) -> tuple[int, int]:
    """(give, get) for one exchange at a material trader: within a column
    six of a grade buy one of the next and one buys three of the grade below;
    across columns everything costs six times as much."""
    d = dst.grade - src.grade
    if src.group == dst.group:
        return (6 ** d, 1) if d > 0 else (1, 3 ** (-d)) if d < 0 else (1, 1)
    if d > 0:
        return 6 ** (d + 1), 1
    if d == 0:
        return 6, 1
    num = 3 ** (-d)
    g = math.gcd(num, 6)
    return 6 // g, num // g


def plan_trades(rows: list[Need], held: dict[str, int], db) -> tuple[list[Trade], list[Need]]:
    """Trades that cover the shortfall from what is held beyond the plan's
    own needs, cheapest in trade value first, and what trading cannot cover.
    Every shortfall is tried within its column before any across columns."""
    need_of = {n.key: n.need for n in rows}
    spare: dict[str, int] = {k: max(0, v - need_of.get(k, 0)) for k, v in held.items()}
    trades: list[Trade] = []
    short_of = {n.key: n.short for n in rows}
    for same_column in (True, False):
        for n in sorted(rows, key=lambda r: -r.grade):
            short_of[n.key] = _cover(n, short_of[n.key], spare, trades, db, same_column)
    left = [Need(n.key, n.name, n.kind, n.grade, n.group, need=short_of[n.key], have=0)
            for n in rows if short_of[n.key] > 0]
    return _merge(trades), left


def _cover(n: Need, short: int, spare: dict, trades: list, db, same_column: bool) -> int:
    """Trade toward one shortfall; what is still short after."""
    dst = db.material(n.key)
    if short <= 0 or dst is None or dst.group == 0 or dst.kind not in KIND_LABEL:
        return short
    while short > 0:
        best = None
        for k, avail in spare.items():
            if avail <= 0 or k == n.key:
                continue
            src = db.material(k)
            if src is None or src.kind != dst.kind or src.group == 0:
                continue
            if same_column and src.group != dst.group:
                continue
            give, get = trade_ratio(src, dst)
            times = math.ceil(short / get)
            if avail < give:
                continue
            times = min(times, avail // give)
            cost = give * times * (6 ** (src.grade - 1)) / max(1, get * times)
            cand = (cost, -times, k, src, give, get, times)
            if best is None or cand[:2] < best[:2]:
                best = cand
        if best is None:
            break
        _c, _t, k, src, give, get, times = best
        spare[k] -= give * times
        got = get * times
        trades.append(Trade(k, src.name, give * times, n.key, dst.name, got, dst.kind))
        short -= got
    return max(0, short)


def _merge(trades: list[Trade]) -> list[Trade]:
    out: dict[tuple, Trade] = {}
    for t in trades:
        k = (t.give, t.get)
        if k in out:
            out[k].give_count += t.give_count
            out[k].get_count += t.get_count
        else:
            out[k] = Trade(**t.__dict__)
    return list(out.values())


# ── Names ────────────────────────────────────────────────────────────────────

def blueprint_name(fdname: str, db=None, item: str = "") -> str:
    if db is not None:
        bp = db.blueprint(fdname, item)
        if bp is not None:
            return bp.name
    return re.sub(r"(?<=[a-z])(?=[A-Z])", " ", re.sub(r"^[A-Za-z]+_", "", fdname or "")).replace("_", " ")


def effect_name(fdname: str, db=None) -> str:
    if db is not None:
        fx = db.effect(fdname)
        if fx is not None:
            return fx.name
    return re.sub(r"(?<=[a-z])(?=[A-Z])", " ", re.sub(r"^[A-Za-z]+_", "", fdname or "")).replace("_", " ")


def grade_span(grades: list) -> str:
    """G1–G5, G4, or G2, G4 — the grades still to roll."""
    gs = [g for g, _r in grades]
    if not gs:
        return ""
    if gs == list(range(gs[0], gs[-1] + 1)) and len(gs) > 1:
        return f"G{gs[0]}–G{gs[-1]}"
    return ", ".join(f"G{g}" for g in gs)


# ── Ship state from the journals, and the Ships view ─────────────────────────

SHIP_EVENTS = (
    "Materials", "MaterialCollected", "MaterialDiscarded", "MaterialTrade", "EngineerCraft", "Synthesis",
    "TechnologyBroker", "EngineerContribution", "MissionCompleted", "ScientificResearch", "Loadout",
    "StoredModules", "ShipyardSwap", "LoadGame", "ShipyardSell", "SellShipOnRebuy",
)
#: Slots the game fills itself, which build tools leave out.
_BUILT_IN = ("cargohatch", "planetaryapproachsuite", "paintjob", "decal", "shipname",
             "shipid", "shipkit", "weaponcolour", "enginecolour", "vesselvoice", "bobble",
             "stringlights", "nameplate", "datalinkscanner", "codexscanner",
             "discoveryscanner", "colonisationsuite", "shipcockpit", "cockpit")
_COSMETIC = ("paintjob", "decal", "nameplate", "voicepack", "bobble", "enginecustomisation",
             "weaponcustomisation", "string_lights", "stringlights", "shipkit", "cockpit")
_CORE_LABEL = {"armour": ("Bulkheads", 0), "powerplant": ("Power Plant", 1),
               "mainengines": ("Thrusters", 2), "frameshiftdrive": ("Frame Shift Drive", 3),
               "lifesupport": ("Life Support", 4), "powerdistributor": ("Power Distributor", 5),
               "radar": ("Sensors", 6), "fueltank": ("Fuel Tank", 7)}
_SLOT_HP = re.compile(r"^(tiny|small|medium|large|huge)(mining)?hardpoint(\d+)$")
_SLOT_HP_SIZE = {"huge": 4, "large": 3, "medium": 2, "small": 1}
_SLOT_OPT = re.compile(r"^slot(\d+)_size(\d+)$")
_SLOT_MIL = re.compile(r"^military(\d+)$")
#: Trader kind by station economy, used only until you have traded there.
_ECON_TRADER = {"Extraction": "raw", "Refinery": "raw", "Industrial": "mfc",
                "High Tech": "enc", "Military": "enc"}
_TRADER_TYPE = {"raw": "raw", "manufactured": "mfc", "encoded": "enc"}


def slot_label(slot):
    s = (slot or "").lower()
    if s in _CORE_LABEL:
        return _CORE_LABEL[s][0]
    m = _SLOT_HP.match(s)
    if m:
        if m.group(1) == "tiny":
            return "Utility %d" % int(m.group(3))
        return "%s%s %d" % (m.group(1).title(), " Mining" if m.group(2) else "", int(m.group(3)))
    m = _SLOT_OPT.match(s)
    if m:
        return "Optional %d (%s)" % (int(m.group(1)), m.group(2))
    m = _SLOT_MIL.match(s)
    if m:
        return "Military %d" % int(m.group(1))
    words = re.sub(r"(?<=[a-z])(?=[A-Z0-9])", " ", slot or "").replace("_", " ")
    return re.sub(r"\s*0*(\d+)$", r" \1", words).strip() or slot


def slot_order(slot):
    s = (slot or "").lower()
    if s in _CORE_LABEL:
        return (0, _CORE_LABEL[s][1], 0)
    m = _SLOT_HP.match(s)
    if m:
        if m.group(1) == "tiny":
            return (2, 0, int(m.group(3)))
        return (1, 4 - _SLOT_HP_SIZE[m.group(1)], int(m.group(3)) + (100 if m.group(2) else 0))
    m = _SLOT_OPT.match(s)
    if m:
        return (3, int(m.group(1)), 0)
    m = _SLOT_MIL.match(s)
    if m:
        return (4, int(m.group(1)), 0)
    return (3, 50, 0)


def fitted_only(mods):
    """The modules a fitting is compared on: no cosmetics or built-ins."""
    out = []
    for m in mods or []:
        slot = str(m.get("slot") or "")
        item = str(m.get("item") or "").lower()
        if not slot or not item or slot.lower().startswith(_BUILT_IN) or item.startswith(_COSMETIC):
            continue
        out.append(m)
    return out


_ARMOUR = {"grade1": "Lightweight Alloy", "grade2": "Reinforced Alloy", "grade3": "Military Grade Composite",
           "mirrored": "Mirrored Surface Composite", "reactive": "Reactive Surface Composite"}


def module_label(item):
    if not item:
        return ""
    m = re.search(r"_armour_(grade\d|mirrored|reactive)$", item.lower())
    if m:
        return _ARMOUR.get(m.group(1), "Bulkheads")
    mod = ship_db().module(item)
    if mod is None:
        out = ship_data()["outfitting"].get(item.lower())
        if out:
            cls, rating, name, mount = out
            return ("%s%s %s" % (cls, rating, name)) + (" (%s)" % mount if mount else "")
        return item.replace("_", " ")
    mount = {"F": "Fixed", "G": "Gimballed", "T": "Turret"}.get(mod.mount or "", "")
    head = ("%s%s " % (mod.cls, mod.rating)) if mod.cls is not None and mod.rating else ""
    return (head + (mod.name or item)) + (" (%s)" % mount if mount else "")


def stored_to_module(it):
    name = str(it.get("Name") or "").strip("$").replace("_name;", "").lower()
    rec = {"item": name, "slot": "", "engineering": {}}
    if it.get("EngineerModifications"):
        rec["engineering"] = {"BlueprintName": it["EngineerModifications"], "Level": it.get("Level") or 0,
                              "Quality": it.get("Quality") or 0}
    return rec


class ShipMixin:
    """Ship materials, fleet and builds; mixed into Tracker."""

    def _ship_init(self):
        self.ship_mats = {}
        self.fleet = {}            # ShipID -> {id, type, name, ident, modules}
        self.cur_ship = None
        self.stored = []
        self.eng_rank = {}
        self.pos = None
        self.sys_pos = {}
        self.traders = {}          # MarketID -> {station, system, economy}
        self.trader_kind = {}      # MarketID -> raw|mfc|enc, from trades made there
        self.ship_targets_path = os.path.join(os.path.dirname(self.state_path), "ship_targets.json")
        try:
            with open(self.ship_targets_path, encoding="utf-8") as f:
                self.ship_targets = json.load(f)
        except (OSError, ValueError):
            self.ship_targets = {}

    def _save_ship_targets(self):
        os.makedirs(os.path.dirname(self.ship_targets_path), exist_ok=True)
        tmp = self.ship_targets_path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(self.ship_targets, f, indent=1)
        os.replace(tmp, self.ship_targets_path)

    # ---------- events
    def _mat(self, name, delta):
        k = str(name or "").lower()
        if not k:
            return
        mat = ship_db().material(k)
        cap = CAPS.get(mat.grade, 300) if mat else 300
        self.ship_mats[k] = max(0, min(cap, self.ship_mats.get(k, 0) + int(delta or 0)))

    def _ship_event(self, e):
        ev = e.get("event")
        if ev == "Materials":
            self.ship_mats = {}
            for grp in ("Raw", "Manufactured", "Encoded"):
                for x in e.get(grp) or []:
                    self.ship_mats[str(x.get("Name")).lower()] = int(x.get("Count") or 0)
        elif ev == "MaterialCollected":
            self._mat(e.get("Name"), e.get("Count", 1))
        elif ev == "MaterialDiscarded":
            self._mat(e.get("Name"), -int(e.get("Count", 1)))
        elif ev == "MaterialTrade":
            pd, rc = e.get("Paid") or {}, e.get("Received") or {}
            self._mat(pd.get("Material"), -int(pd.get("Quantity") or 0))
            self._mat(rc.get("Material"), int(rc.get("Quantity") or 0))
            kind = _TRADER_TYPE.get(str(e.get("TraderType") or "").lower())
            if kind and e.get("MarketID"):
                self.trader_kind[e["MarketID"]] = kind
        elif ev == "EngineerCraft":
            for x in e.get("Ingredients") or []:
                self._mat(x.get("Name"), -int(x.get("Count") or 0))
            observe_craft(e)
            ship = self.fleet.get(self.cur_ship)
            if ship:
                for m in ship["modules"]:
                    if str(m.get("Slot")).lower() == str(e.get("Slot")).lower():
                        en = dict(m.get("Engineering") or {})
                        en.update({"BlueprintName": e.get("BlueprintName"), "Level": e.get("Level"),
                                   "Quality": e.get("Quality", 0)})
                        if e.get("ApplyExperimentalEffect"):
                            en["ExperimentalEffect"] = e["ApplyExperimentalEffect"]
                        m["Engineering"] = en
        elif ev == "Synthesis":
            for x in e.get("Materials") or []:
                self._mat(x.get("Name"), -int(x.get("Count") or 0))
        elif ev == "TechnologyBroker":
            for x in e.get("Materials") or []:
                if str(x.get("Category") or "").lower() in ("raw", "manufactured", "encoded", ""):
                    self._mat(x.get("Name"), -int(x.get("Count") or 0))
        elif ev == "EngineerContribution":
            if e.get("Type") == "Materials":
                self._mat(e.get("Material"), -int(e.get("Quantity") or 0))
        elif ev == "MissionCompleted":
            for x in e.get("MaterialsReward") or []:
                self._mat(x.get("Name"), int(x.get("Count") or 0))
        elif ev == "ScientificResearch":
            self._mat(e.get("Name"), -int(e.get("Count") or 0))
        elif ev == "Loadout":
            sid = e.get("ShipID")
            self.fleet[sid] = {"id": sid, "type": str(e.get("Ship") or "").lower(), "name": e.get("ShipName") or "",
                               "ident": e.get("ShipIdent") or "", "modules": list(e.get("Modules") or [])}
            self.cur_ship = sid
        elif ev in ("LoadGame", "ShipyardSwap"):
            if e.get("ShipID") is not None:
                self.cur_ship = e["ShipID"]
        elif ev == "ShipyardSell":
            self.fleet.pop(e.get("SellShipID"), None)
        elif ev == "SellShipOnRebuy":
            self.fleet.pop(e.get("SellShipId"), None)
        elif ev == "StoredModules":
            self.stored = [stored_to_module(x) for x in e.get("Items") or []]
        if ev in ("Docked",) and "materialtrader" in [str(s).lower() for s in e.get("StationServices") or []]:
            if e.get("MarketID"):
                self.traders[e["MarketID"]] = {"station": e.get("StationName"), "system": e.get("StarSystem"),
                                               "economy": e.get("StationEconomy_Localised") or ""}
        if ev in ("Location", "FSDJump", "CarrierJump") and e.get("StarPos"):
            self.sys_pos[e.get("StarSystem")] = e["StarPos"]
            self.pos = e["StarPos"]
        if ev == "EngineerProgress":
            for x in e.get("Engineers") or [e]:
                if x.get("Engineer") and x.get("Rank") is not None:
                    self.eng_rank[x["Engineer"]] = int(x["Rank"])

    # ---------- builds
    def ship_label(self, sid):
        s = self.fleet.get(sid) or self.fleet.get(int(sid)) if str(sid).lstrip("-").isdigit() else None
        if not s:
            return "ship %s" % sid
        hull = ship_db().ship(s["type"])
        return "%s (%s)" % (s["name"] or s["ident"] or "unnamed", hull.name if hull else s["type"])

    def ship_build_preview(self, text):
        build, warns = parse_build(text, fetch=resolve_short_link, db=ship_db())
        if not fitted_only(build.get("modules")):
            raise ValueError("That build has no modules in it; check the link was copied whole.")
        hull = ship_db().ship(build.get("ship") or "")
        owned = [{"id": sid, "label": self.ship_label(sid)} for sid, s in self.fleet.items()
                 if s["type"] == str(build.get("ship") or "").lower()]
        mods = sorted(fitted_only(build.get("modules")), key=lambda m: slot_order(m.get("slot")))
        items = []
        for m in mods:
            en = m.get("engineering") or {}
            line = module_label(m.get("item"))
            if en.get("BlueprintName"):
                line += " · %s G%s" % (blueprint_name(en["BlueprintName"], ship_db(), m.get("item")), en.get("Level"))
            if en.get("ExperimentalEffect"):
                line += " + " + effect_name(en["ExperimentalEffect"], ship_db())
            items.append({"recipe": m.get("slot"), "label": "%s: %s" % (slot_label(m.get("slot")), line), "qty": 1, "known": True})
        return {"type": "ship", "name": build.get("name") or (hull.name if hull else "build"), "hull": hull.name if hull else build.get("ship"),
                "ships": owned, "items": items, "warnings": warns, "build": build}

    def add_ship_target(self, preview, ship_id):
        with self.lock:
            build = preview["build"]
            if ship_id in (None, "", "plan"):
                key = "plan:%d" % int(time.time() * 1000)
                sid = None
            else:
                sid = int(ship_id)
                key = "ship:%d" % sid
            self.ship_targets[key] = {"build": build, "ship_id": sid, "name": preview["name"],
                                      "added": time.strftime("%Y-%m-%d %H:%M")}
            self._save_ship_targets()
            self._recompute()

    def remove_ship_target(self, key):
        with self.lock:
            if self.ship_targets.pop(key, None) is not None:
                self._save_ship_targets()
                self._recompute()

    # ---------- engineers
    def _who(self, item, grade):
        mod = ship_db().module(item)
        caps = ship_data()["eddb"].get("engineers_by_mtype", {}).get(mod.mtype if mod else "", {})
        out = []
        for name, mx in caps.items():
            if mx < grade:
                continue
            prog = self.eng.get(name) or "not met"
            rank = self.eng_rank.get(name, 0)
            out.append({"name": name, "max": mx, "progress": prog, "rank": rank,
                        "system": ship_data()["engineers"].get(name, {}).get("system", "")})
        out.sort(key=lambda w: (w["progress"] == "Unlocked", w["rank"] >= grade, w["rank"],
                                PROGRESS_RANK.get(w["progress"], 0), w["max"]), reverse=True)
        return out

    # ---------- the view
    def _ship_view(self):
        db = ship_db()
        targets, rows_all, recipes = [], {}, {}
        for key, t in sorted(self.ship_targets.items(), key=lambda kv: kv[1].get("name", "")):
            sid = t.get("ship_id")
            ship = self.fleet.get(sid) if sid is not None else None
            current = from_loadout({"Ship": ship["type"], "Modules": ship["modules"]})["modules"] if ship else []
            steps = delta(fitted_only(current), {"modules": fitted_only(t["build"].get("modules"))}, self.stored)
            steps.sort(key=lambda s: slot_order(s.slot))
            needs, unknown = step_materials(steps, db)
            hull = db.ship(t["build"].get("ship") or "")
            label = self.ship_label(sid) if sid is not None else "%s (planned %s)" % (t["name"], hull.name if hull else "")
            jobs = []
            for st in steps:
                if st.remove:
                    jobs.append({"slot": slot_label(st.slot), "kind": "remove", "text": "remove " + module_label(st.current)})
                    continue
                top = max([g for g, _r in st.grades] or [0])
                who = self._who(st.item, max(top, 1)) if (st.grades or st.effect) else []
                rolls = sum(r for _g, r in st.grades)
                j = {"slot": slot_label(st.slot), "module": module_label(st.item), "fit": st.module,
                     "blueprint": blueprint_name(st.blueprint, db, st.item) if st.grades else "",
                     "span": grade_span(st.grades), "rolls": rolls,
                     "effect": effect_name(st.effect, db) if st.effect else "",
                     "who": who[:6]}
                jobs.append(j)
                for g, r in st.grades:
                    rk = "%s|%s|G%d" % (j["blueprint"], st.item.split("_")[0], g)
                    mats = recipe(db, st.blueprint, g, st.item) or {}
                    rc = recipes.setdefault(rk, {"label": "%s G%d" % (j["blueprint"], g), "group": (db.module(st.item).mtype if db.module(st.item) else ""),
                                                 "what": db.mtypes.get(db.module(st.item).mtype, {}).get("name", "") if db.module(st.item) else "",
                                                 "per": {}, "rolls": 0, "per_target": {}})
                    rc["per"] = {(db.material(k).name if db.material(k) else k): v for k, v in mats.items()}
                    rc["rolls"] += r
                    rc["per_target"][key] = rc["per_target"].get(key, 0) + r
                if st.effect:
                    mats = effect_recipe(db, st.effect) or {}
                    rk = "fx|" + st.effect
                    rc = recipes.setdefault(rk, {"label": "%s (experimental)" % j["effect"], "group": "", "what": "",
                                                 "per": {}, "rolls": 0, "per_target": {}})
                    rc["per"] = {(db.material(k).name if db.material(k) else k): v for k, v in mats.items()}
                    rc["rolls"] += 1
                    rc["per_target"][key] = rc["per_target"].get(key, 0) + 1
            for n in needs.values():
                r = rows_all.setdefault(n.key, {"key": n.key, "material": n.name, "kind": n.kind, "grade": n.grade,
                                                "group": n.group, "cap": CAPS.get(n.grade, 0), "need": 0, "per": {}})
                r["need"] += n.need
                r["per"][key] = r["per"].get(key, 0) + n.need
            targets.append({"key": key, "label": label, "name": t["name"], "ship_id": sid, "owned": ship is not None,
                            "source": t["build"].get("source", ""), "url": t["build"].get("url", ""), "added": t.get("added"),
                            "jobs": jobs, "unknown": unknown,
                            "missing": sid is not None and ship is None})
        held = {k: v for k, v in self.ship_mats.items()}
        rows = []
        for r in rows_all.values():
            r["have"] = held.get(r["key"], 0)
            rows.append(r)
        korder = {"raw": 0, "mfc": 1, "enc": 2}
        rows.sort(key=lambda r: (korder.get(r["kind"], 9), r["group"], r["grade"], r["material"]))
        need_objs = [Need(r["key"], r["material"], r["kind"], r["grade"], r["group"], need=r["need"], have=r["have"]) for r in rows]
        trades, left = plan_trades(need_objs, held, db)
        need_of = {r["key"]: r["need"] for r in rows}
        spare = []
        for k, have in held.items():
            mat = db.material(k)
            s = have - need_of.get(k, 0)
            if mat and s > 0:
                spare.append({"material": mat.name, "kind": mat.kind, "grade": mat.grade, "group": mat.group,
                              "have": have, "need": need_of.get(k, 0), "spare": s, "cap": CAPS.get(mat.grade, 0)})
        spare.sort(key=lambda r: (korder.get(r["kind"], 9), -r["spare"]))
        traders = {"raw": [], "mfc": [], "enc": []}
        for mid, t in self.traders.items():
            kind = self.trader_kind.get(mid)
            guess = False
            if not kind:
                kind = _ECON_TRADER.get(t["economy"])
                guess = True
            if not kind:
                continue
            pos = self.sys_pos.get(t["system"])
            ly = math.dist(pos, self.pos) if (pos and self.pos and hasattr(math, "dist")) else (
                sum((a - b) ** 2 for a, b in zip(pos, self.pos)) ** 0.5 if pos and self.pos else None)
            traders[kind].append({"station": t["station"], "system": t["system"], "ly": ly, "guess": guess})
        for k in traders:
            traders[k].sort(key=lambda x: (x["ly"] is None, x["ly"] or 0))
            traders[k] = traders[k][:3]
        owned = [{"id": sid, "label": self.ship_label(sid)} for sid in sorted(self.fleet, key=lambda s: self.fleet[s]["name"] or "")]
        return {"targets": targets, "rows": rows, "spare": spare, "owned": owned,
                "trades": [t.__dict__ for t in trades], "left": [{"material": n.name, "kind": n.kind, "need": n.need} for n in left],
                "traders": traders, "recipes": sorted(recipes.values(), key=lambda r: (r["what"], r["label"]))}


class Tracker(ShipMixin):
    def __init__(self, logs, plan_path, state_path):
        self.logs = logs or None
        self.plan_path = plan_path
        self.state_path = state_path
        self.lock = threading.Lock()
        self.scan_lock = threading.RLock()
        self._reset_journal_state()
        self.version = 0
        self.snapshot = None
        self.import_path = os.path.join(os.path.dirname(state_path), "import.json")
        self.saved_plan_path = os.path.join(os.path.dirname(state_path), "plan.json")
        self.logs_path = os.path.join(os.path.dirname(state_path), "logs.json")
        self.plan = self._load_plan()
        self.manual = self._load_state()
        self._ship_init()
        self.recipes = self._load_recipes()
        self.imp = self._load_import()

    def _reset_journal_state(self):
        """Forget everything read from a journal folder (before reading another)."""
        self.offsets = {}
        self.json_mtimes = {}
        self.inst = {}          # id -> {base, cls, mods, kind}
        self.eng = {}           # engineer -> progress
        self.where = {}
        self.last_event = None
        self.inventory = {}     # norm name -> {name, kind, count}
        self.unknown_mods = set()
        if hasattr(self, "ship_targets"):
            targets = self.ship_targets
            self._ship_init()
            self.ship_targets = targets

    @staticmethod
    def check_logs(path):
        """The folder as a usable journal folder, or a ValueError saying why not."""
        p = os.path.expanduser((path or "").strip().strip('"'))
        if not p or not os.path.isdir(p):
            raise ValueError("That folder doesn't exist: %s" % (p or "(none given)"))
        if not (glob.glob(os.path.join(p, "Journal*.log")) or os.path.exists(os.path.join(p, "ShipLocker.json"))):
            raise ValueError("No Journal*.log files in %s; pick the folder the game writes its journals to." % p)
        return os.path.abspath(p)

    def saved_logs(self):
        try:
            with open(self.logs_path, encoding="utf-8") as f:
                return json.load(f).get("logs")
        except (OSError, ValueError):
            return None

    def set_logs(self, path, remember=True):
        """Watch another journal folder: read it from scratch."""
        path = self.check_logs(path)
        with self.scan_lock:
            with self.lock:
                self.logs = path
                self._reset_journal_state()
                if remember:
                    os.makedirs(os.path.dirname(self.logs_path), exist_ok=True)
                    with open(self.logs_path, "w", encoding="utf-8") as f:
                        json.dump({"logs": path}, f)
            self.scan(first=True)
        return path

    # ---------- files
    def _plan_file(self):
        """The plan file in use: --plan, else one loaded on the page, else none."""
        if self.plan_path:
            return self.plan_path
        return self.saved_plan_path if os.path.exists(self.saved_plan_path) else None

    def _load_plan(self):
        path = self._plan_file()
        plan = json.loads(json.dumps(EMPTY_PLAN))
        if path:
            with open(path, encoding="utf-8") as f:
                plan.update(json.load(f))
        return plan

    def has_plan(self):
        return bool(self.plan.get("items"))

    @staticmethod
    def check_plan(obj):
        if not isinstance(obj, dict) or not isinstance(obj.get("items"), list) or not obj["items"]:
            raise ValueError("That JSON has no plan items (expected the onfoot_plan.json format).")
        for it in obj["items"]:
            for k in ("name", "module", "family"):
                if k not in it:
                    raise ValueError("Plan item %r is missing '%s'." % (it.get("name", "?"), k))
        return obj

    def load_plan_text(self, text):
        """Make a pasted or uploaded plan the target (kept for next time)."""
        obj = self.check_plan(json.loads(text))
        with self.lock:
            os.makedirs(os.path.dirname(self.saved_plan_path), exist_ok=True)
            with open(self.saved_plan_path, "w", encoding="utf-8") as f:
                json.dump(obj, f, indent=1)
            self.plan_path = None
            self.plan = self._load_plan()
            self.imp = None
            self._save_import()
            self._recompute()

    def clear_target(self):
        """Back to no target: drop the import and any plan loaded on the page."""
        with self.lock:
            self.imp = None
            self._save_import()
            if not self.plan_path:
                try:
                    os.remove(self.saved_plan_path)
                except OSError:
                    pass
            self.plan = self._load_plan()
            self._recompute()

    def _load_state(self):
        try:
            with open(self.state_path, encoding="utf-8") as f:
                return set(json.load(f).get("done", []))
        except (OSError, ValueError):
            return set()

    def _load_recipes(self):
        """The built-in EDOMH table, unless an edomh_recipes.json sits next to the script."""
        p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "edomh_recipes.json")
        try:
            with open(p, encoding="utf-8") as f:
                return json.load(f)
        except (OSError, ValueError):
            return EDOMH_RECIPES

    def _load_import(self):
        try:
            with open(self.import_path, encoding="utf-8") as f:
                return json.load(f)
        except (OSError, ValueError):
            return None

    def _save_import(self):
        os.makedirs(os.path.dirname(self.import_path), exist_ok=True)
        if self.imp is None:
            try:
                os.remove(self.import_path)
            except OSError:
                pass
            return
        tmp = self.import_path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(self.imp, f, indent=1)
        os.replace(tmp, self.import_path)

    def _snapshot_gear(self):
        return {str(k): {"cls": v["cls"], "mods": sorted(v["mods"])} for k, v in self.inst.items()}

    def preview_import(self, text):
        """Decode without committing. Returns a preview dict."""
        R = self.recipes["recipes"]
        st = text.strip()
        ship_text = self._ship_text(st)
        if ship_text:
            return self.ship_build_preview(ship_text)
        if re.match(r"https?://(www\.)?link\.edomh\.nl/", st, re.I):
            text = st = resolve_short_link(st.split()[0])   # already followed: on-foot link
        if st.startswith("{"):
            try:
                obj = json.loads(st)
            except ValueError as ex:
                raise ValueError("That isn't valid JSON (%s)" % ex)
            if isinstance(obj, dict) and "items" in obj and "wishlist" not in obj and "loadoutSet" not in obj:
                self.check_plan(obj)
                rows = [{"recipe": it["name"], "label": "%s: %s" % (it["name"], ", ".join(it.get("add", [])) or "class only"),
                         "qty": len(it.get("add", [])), "known": True} for it in obj["items"]]
                return {"type": "plan", "name": "Plan (%d items)" % len(obj["items"]), "items": rows}
        export = parse_export(text)
        if export:
            return {"type": "export", "name": "EDOMH export", "materials": export,
                    "items": [{"recipe": m, "label": m, "qty": n, "known": True} for m, n in export.items()]}
        kind, wl = decode_edomh(text)
        try:
            os.makedirs(os.path.dirname(self.import_path), exist_ok=True)
            with open(os.path.join(os.path.dirname(self.import_path), "last-decoded.json"), "w", encoding="utf-8") as f:
                json.dump(wl, f, indent=1)
        except OSError:
            pass
        if kind == "loadout":
            known = set(R) | {"NONE"}
            recipes, desc = loadout_to_recipes(wl, known)
            if not recipes:
                raise ValueError("That loadout has no class steps or missing mods left.")
            ls = wl.get("loadoutSet") or wl
            return {"type": "wishlist", "source": "loadout", "name": ls.get("name") or "EDOMH loadout", "recipes": recipes,
                    "loadout_items": desc,
                    "items": [{"recipe": r, "label": recipe_label(r), "qty": n, "known": r in R} for r, n in sorted(recipes.items())]}
        w = wl.get("wishlist", wl) if isinstance(wl, dict) else {}
        items = {}
        horizons = {"module", "experimental", "synthesis", "techbroker", "engineer"}
        for it in (w.get("items") or []):
            if not isinstance(it, dict):
                continue
            if any(str(x).lower() in horizons for x in _strings(it.get("type"))):
                continue
            # recipeName may be a plain string or wrapped with type info (list or object)
            r = next((x.upper() for x in _strings(it.get("recipeName")) if x.upper() in R), None)
            if r is None:
                raw = next(iter(_strings(it.get("recipeName"))), None)
                r = raw.upper() if raw else None
            if r:
                q = it.get("quantity", 1)
                items[r] = items.get(r, 0) + (int(q) if isinstance(q, (int, float, str)) and str(q).isdigit() else 1)
        if not items:
            raise ValueError("No on-foot recipes found in that wishlist.")
        return {"type": "wishlist", "name": w.get("name") or "EDOMH wishlist", "recipes": items,
                "items": [{"recipe": r, "label": recipe_label(r), "qty": n, "known": r in R} for r, n in sorted(items.items())]}

    @staticmethod
    def _ship_text(st):
        """The text as a ship build source, or None when it is something else."""
        low = st.lower()
        if re.match(r"(https?://)?([a-z0-9-]+\.)*(edsy\.org|coriolis\.io|coriolis\.edcd\.io|orbis\.zone)\b", low):
            return st
        if low.startswith("edomh://ship"):
            return st
        if re.match(r"https?://(www\.)?link\.edomh\.nl/", low):
            target = resolve_short_link(st.split()[0])
            return target if target.lower().startswith("edomh://ship") else None
        if st.startswith("["):
            return st
        if st.startswith("{"):
            try:
                obj = json.loads(st)
            except ValueError:
                return None
            if isinstance(obj, dict) and ("Modules" in obj or "shipConfiguration" in obj
                                          or ("header" in obj and "data" in obj) or obj.get("event") == "Loadout"):
                return st
        return None

    def commit_import(self, preview, link):
        with self.lock:
            self.imp = {"type": preview["type"], "name": preview["name"], "link": link if link.startswith(("http", "edomh")) else "",
                        "imported": time.strftime("%Y-%m-%d %H:%M"), "recipes": preview.get("recipes", {}),
                        "materials": preview.get("materials", {}), "baseline": self._snapshot_gear(), "done": {}, "adjust": {}}
            self._save_import()
            self._recompute()

    def clear_import(self):
        with self.lock:
            self.imp = None
            self._save_import()
            self._recompute()

    def adjust(self, recipe, delta):
        with self.lock:
            if not self.imp or recipe not in self.imp.get("recipes", {}):
                return
            a = self.imp.setdefault("adjust", {})
            a[recipe] = a.get(recipe, 0) + (1 if delta > 0 else -1)
            self._save_import()
            self._recompute()

    def _credit_work(self):
        """Count class steps and new mods seen since the import (or since the last scan)."""
        if not self.imp or self.imp.get("type") != "wishlist":
            return False
        base = self.imp.setdefault("baseline", {})
        done = self.imp.setdefault("done", {})
        changed = False
        cur = self._snapshot_gear()
        for iid, now in cur.items():
            was = base.get(iid)
            if was is None:
                base[iid] = now          # new item (bought or first seen): not work done
                changed = True
                continue
            inst = self.inst.get(int(iid)) or self.inst.get(iid)
            for c in range(was["cls"] + 1, now["cls"] + 1):
                r = step_recipe(inst, c)
                if r:
                    done[r] = done.get(r, 0) + 1
            for m in set(now["mods"]) - set(was["mods"]):
                r = mod_recipe(inst, m)
                if r:
                    done[r] = done.get(r, 0) + 1
            if now != was:
                base[iid] = now
                changed = True
        for iid in list(base):
            if iid not in cur:
                del base[iid]
                changed = True
        if changed:
            self._save_import()
        return changed

    def _save_state(self):
        os.makedirs(os.path.dirname(self.state_path), exist_ok=True)
        tmp = self.state_path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"done": sorted(self.manual)}, f, indent=1)
        os.replace(tmp, self.state_path)

    def toggle(self, job_id):
        with self.lock:
            if job_id in self.manual:
                self.manual.discard(job_id)
            else:
                self.manual.add(job_id)
            self._save_state()
            self._recompute()

    # ---------- journal
    def _event(self, e):
        ev = e.get("event")
        self.last_event = e.get("timestamp", self.last_event)
        self._ship_event(e)
        if ev == "BuySuit":
            base, cls = suit_base(e.get("Name"))
            self.inst[e["SuitID"]] = {"base": base, "cls": cls or e.get("Class") or 1,
                                      "mods": list(e.get("SuitMods") or []), "kind": "suit"}
        elif ev == "BuyWeapon":
            self.inst[e["SuitModuleID"]] = {"base": (e.get("Name") or "").lower(), "cls": e.get("Class") or 1,
                                            "mods": list(e.get("WeaponMods") or []), "kind": "weapon"}
        elif ev == "SellSuit":
            self.inst.pop(e.get("SuitID"), None)
        elif ev == "SellWeapon":
            self.inst.pop(e.get("SuitModuleID"), None)
        elif ev == "UpgradeSuit":
            i = self.inst.get(e.get("SuitID"))
            if i and e.get("Class"):
                i["cls"] = max(i["cls"], e["Class"])
        elif ev == "UpgradeWeapon":
            i = self.inst.get(e.get("SuitModuleID"))
            if i and e.get("Class"):
                i["cls"] = max(i["cls"], e["Class"])
        elif ev in ("SuitLoadout", "SwitchSuitLoadout", "CreateSuitLoadout"):
            if e.get("SuitID"):
                base, cls = suit_base(e.get("SuitName"))
                i = self.inst.setdefault(e["SuitID"], {"base": base, "cls": cls or 1, "mods": [], "kind": "suit"})
                i["base"] = base
                if cls:
                    i["cls"] = max(i["cls"], cls)
                i["mods"] = list(e.get("SuitMods") or [])
            for m in e.get("Modules") or []:
                self._weapon_seen(m)
        elif ev == "LoadoutEquipModule":
            self._weapon_seen(e)
        elif ev == "EngineerProgress":
            for x in e.get("Engineers") or [e]:
                if x.get("Engineer") and x.get("Progress"):
                    self.eng[x["Engineer"]] = x["Progress"]
        elif ev == "Docked":
            self.where = {"system": e.get("StarSystem"), "station": e.get("StationName"), "docked": True}
        elif ev == "Undocked":
            self.where["docked"] = False
        elif ev in ("Location", "FSDJump", "CarrierJump"):
            self.where = {"system": e.get("StarSystem"), "station": e.get("StationName") if e.get("Docked") else None,
                          "docked": bool(e.get("Docked"))}

    def _weapon_seen(self, m):
        mid = m.get("SuitModuleID")
        if not mid or not (m.get("ModuleName") or "").lower().startswith("wpn_"):
            return
        i = self.inst.setdefault(mid, {"base": m["ModuleName"].lower(), "cls": 1, "mods": [], "kind": "weapon"})
        i["base"] = m["ModuleName"].lower()
        if m.get("Class"):
            i["cls"] = max(i["cls"], m["Class"])
        i["mods"] = list(m.get("WeaponMods") or [])

    def _read_journal(self, path):
        pos = self.offsets.get(path, 0)
        try:
            size = os.path.getsize(path)
        except OSError:
            return False
        if size < pos:
            pos = 0
        if size == pos:
            return False
        with open(path, "rb") as f:
            f.seek(pos)
            chunk = f.read(size - pos)
        end = chunk.rfind(b"\n")
        if end < 0:
            return False
        self.offsets[path] = pos + end + 1
        changed = False
        for raw in chunk[: end + 1].splitlines():
            line = raw.decode("utf-8", "replace").replace('"event": "', '"event":"')
            if not any(mk in line for mk in EVENT_MARKERS):
                continue
            try:
                self._event(json.loads(raw))
                changed = True
            except (ValueError, KeyError, TypeError):
                continue
        return changed

    def _read_inventory(self):
        changed = False
        for fn in ("ShipLocker.json", "Backpack.json"):
            p = os.path.join(self.logs, fn)
            try:
                mt = os.stat(p).st_mtime_ns
            except OSError:
                continue
            if self.json_mtimes.get(fn) != mt:
                self.json_mtimes[fn] = mt
                changed = True
        if not changed:
            return False
        inv = {}
        kinds = {"Items": "goods", "Components": "component", "Data": "data", "Consumables": "consumable"}
        plan_names = {norm(k): k for k in self.recipes.get("kinds", {})}
        plan_names.update({norm(k): k for k in self.plan.get("kinds", {})})
        for fn in ("ShipLocker.json", "Backpack.json"):
            try:
                with open(os.path.join(self.logs, fn), encoding="utf-8") as f:
                    d = json.load(f)
            except (OSError, ValueError):
                continue
            for cat, kind in kinds.items():
                for x in d.get(cat) or []:
                    key = norm(x.get("Name"))
                    loc = x.get("Name_Localised")
                    name = plan_names.get(norm(loc)) or plan_names.get(key) or loc or x.get("Name", "").title()
                    k2 = norm(name)
                    rec = inv.setdefault(k2, {"name": name, "kind": kind, "count": 0})
                    rec["count"] += int(x.get("Count", 0))
        self.inventory = inv
        return True

    def scan(self, first=False):
        with self.scan_lock:
            return self._scan(first)

    def _scan(self, first=False):
        if not self.logs:
            if self.snapshot is None:
                with self.lock:
                    self._recompute()
            return False
        changed = False
        files = sorted(glob.glob(os.path.join(self.logs, "Journal*.log")))
        if first:
            for p in files:
                self._read_journal(p)
            changed = True
        else:
            for p in files[-2:]:
                changed |= self._read_journal(p)
            for p in files:
                if p not in self.offsets:
                    changed |= self._read_journal(p)
        changed |= self._read_inventory()
        path = self._plan_file()
        try:
            mt = os.stat(path).st_mtime_ns if path else None
        except OSError:
            mt = None
        if getattr(self, "_plan_mt", "unset") not in ("unset", mt):
            try:
                self.plan = self._load_plan()
                changed = True
            except (OSError, ValueError) as ex:
                print("plan reload failed:", ex, file=sys.stderr)
        self._plan_mt = mt
        if changed:
            with self.lock:
                self._credit_work()
                self._recompute()
        return changed

    # ---------- plan maths
    def _have(self, name):
        r = self.inventory.get(norm(name))
        return r["count"] if r else 0

    def _import_jobs(self, add, jobs, warnings, extra_stops):
        P, imp = self.plan, self.imp
        R = self.recipes.get("recipes", {})
        engs = P["engineers"]
        if imp["type"] == "export":
            extra_stops["E"] = "EDOMH export (no per-stop split)"
            for m, n in imp.get("materials", {}).items():
                add(m, "E", n)
            jobs.append({"id": "imp|export", "stop": "E", "item": "EDOMH export", "imported": True, "fixed": True,
                         "work": "Fixed totals from the text export; re-import to refresh", "done": False, "mats": {}})
            return
        order = [e for e, _ in sorted(engs.items(), key=lambda x: x[1]["stop"])]
        done_map, adj = imp.get("done", {}), imp.get("adjust", {})
        for r, qty in sorted(imp.get("recipes", {}).items()):
            rec = R.get(r)
            if not rec:
                warnings.append("Unknown EDOMH recipe '%s' (x%d) skipped" % (r, qty))
                continue
            if rec["cat"] == "unlock":
                if r.startswith("ENGINEER_D"):
                    continue    # Colonia unlocks: the tracker's own unlock list covers these
                auto = self._step_done(rec)
                left = 0 if auto else max(0, qty - adj.get(r, 0))
                mats = rec.get("mats", {})
                if rec.get("mode") in ("total", "oneof") and mats:
                    mats = {" or ".join(mats): rec.get("total") or max(mats.values())}
                extra_stops["U"] = "Engineer unlocks"
                for m, n in mats.items():
                    add(m, "U", n * left)
                jobs.append({"id": "imp|" + r, "stop": "U", "item": self._step_item(rec), "recipe": r, "qty": qty, "left": left,
                             "work": self._step_work(rec, mats),
                             "mats": mats, "done": left == 0, "imported": True, "auto": auto})
                continue
            if rec["cat"] == "upgrade":
                stop, eng = P["upgrade_stop"]["stop"], None
            else:
                eng = next((e for e in order if e in rec.get("engineers", [])), None)
                if eng:
                    stop = engs[eng]["stop"]
                else:
                    eng = self._pick_engineer(rec.get("engineers") or ["?"])
                    stop = eng
                    extra_stops[eng] = ENGINEER_SYSTEMS.get(eng, "")
            got = done_map.get(r, 0)
            left = max(0, qty - got - adj.get(r, 0))
            self._book[r] = {"recipe": r, "label": recipe_label(r), "cat": rec["cat"], "per": dict(rec["mats"]),
                             "qty": qty, "left": left, "stop": stop, "engineer": eng}
            for m, n in rec["mats"].items():
                add(m, stop, n * left)
            jobs.append({"id": "imp|" + r, "stop": stop, "item": recipe_label(r), "recipe": r, "qty": qty, "left": left,
                         "seen": got, "adj": adj.get(r, 0), "engineer": eng, "work": "", "mats": rec["mats"],
                         "done": left == 0, "imported": True})

    def _book_add(self, r, cat, per, done, stop, eng):
        """One roll of recipe r for the recipe view (done rolls count in qty only)."""
        b = self._book.setdefault(r, {"recipe": r, "label": recipe_label(r), "cat": cat, "per": dict(per),
                                      "qty": 0, "left": 0, "stop": stop, "engineer": eng})
        b["qty"] += 1
        if not done:
            b["left"] += 1

    def _pick_engineer(self, names):
        """No plan says who: the one you're furthest along with, else EDOMH's first."""
        return max(names, key=lambda e: (PROGRESS_RANK.get(self.eng.get(e), 0), -names.index(e)))

    def _step_done(self, rec):
        """Whether EngineerProgress has settled an EDOMH unlock step."""
        dw = rec.get("done_when", {})
        return self.eng.get(dw.get("engineer")) in STEP_DONE.get(dw.get("state"), STEP_DONE["Unlocked"])

    @staticmethod
    def _step_item(rec):
        dw = rec.get("done_when", {})
        verb = "Find" if dw.get("state") == "Known" else "Unlock"
        return "%s %s" % (verb, dw.get("engineer", "?"))

    @staticmethod
    def _step_work(rec, mats):
        if rec.get("task"):
            return UNLOCK_TASKS.get(rec["task"], rec["task"].replace("ingredient.", ""))
        return ", ".join("%d %s" % (n, m) for m, n in mats.items())

    def _unlock_steps(self, add, jobs, extra_stops):
        """Every on-foot engineer unlock step not yet settled, whether or not
        the target asks for it, so what they take is never counted spare.
        The plan's own Colonia unlock list stands in for EDOMH's Colonia steps."""
        seen = {j.get("recipe") for j in jobs if j.get("recipe")}
        colonia = bool(self.plan.get("unlocks"))
        for r, rec in sorted(self.recipes.get("recipes", {}).items()):
            if rec.get("cat") != "unlock" or r in seen:
                continue
            if colonia and r.startswith("ENGINEER_D"):
                continue
            mats = rec.get("mats", {})
            if rec.get("mode") in ("total", "oneof") and mats:
                mats = {" or ".join(mats): rec.get("total") or max(mats.values())}
            jid = "unlock|" + r
            auto = self._step_done(rec)
            done = auto or jid in self.manual
            extra_stops["U"] = "Engineer unlocks"
            jobs.append({"id": jid, "stop": "U", "item": self._step_item(rec), "recipe": r,
                         "work": self._step_work(rec, mats), "mats": mats, "done": done,
                         "manual": (jid in self.manual) and not auto, "auto": auto, "unlock": True})
            if not done:
                for m, n in mats.items():
                    add(m, "U", n)

    def _recompute(self):
        P = self.plan
        steps = P["upgrade_step_cost"]
        target = P.get("target_class", 5)
        engs = P["engineers"]
        need = {}           # material -> {stop: n}
        self._book = {}     # recipe -> per-roll costs and roll counts, for the recipe view
        jobs = []
        warnings = []
        used = set()

        def add(mat, stop, n):
            if n:
                need.setdefault(mat, {}).setdefault(stop, 0)
                need[mat][stop] += n

        extra_stops = {}
        if self.imp:
            self._import_jobs(add, jobs, warnings, extra_stops)
        else:
            for it in P["items"]:
                keep = set(it.get("keep", []))
                want = set(it.get("add", []))
                cands = [(iid, i) for iid, i in self.inst.items()
                         if i["base"] == it["module"] and iid not in used]
                best = None
                for iid, i in cands:
                    mods = {canon_mod(m) for m in i["mods"]}
                    score = 2 * len(keep & mods) + len(want & mods) - 5 * len(mods - keep - want)
                    key = (score, i["cls"], iid)
                    if best is None or key > best[0]:
                        best = (key, iid, i, mods)
                if best:
                    _, iid, inst, mods = best
                    used.add(iid)
                    cls, owned = inst["cls"], True
                    for m in inst["mods"]:
                        if canon_mod(m) == m:
                            self.unknown_mods.add(m)
                else:
                    cls, owned, mods = it.get("buy_class", 3), False, set()
                item = {"name": it["name"], "class": cls, "owned": owned, "mods": sorted(mods)}
                # class upgrade
                jid = it["name"] + "|upgrade"
                if cls < target:
                    fam = P["upgrade_families"][it["family"]]
                    mats = {}
                    for c in range(cls + 1, target + 1):
                        a, b = steps[str(c)]
                        for m in fam["per_step"]:
                            mats[m] = mats.get(m, 0) + a
                        for m in fam["components"]:
                            mats[m] = mats.get(m, 0) + b
                    work = ("Buy at class %d, then upgrade to %d" % (cls, target)) if not owned else ("Upgrade class %d to %d" % (cls, target))
                    done = jid in self.manual
                    for c in range(cls + 1, target + 1):
                        a, b = steps[str(c)]
                        per = {m: a for m in fam["per_step"]}
                        for m in fam["components"]:
                            per[m] = per.get(m, 0) + b
                        self._book_add("%s_%d_%d" % (PLAN_FAMILY.get(it["family"], it["family"].upper()), c - 1, c),
                                       "upgrade", per, done, P["upgrade_stop"]["stop"], None)
                    jobs.append({"id": jid, "stop": P["upgrade_stop"]["stop"], "item": it["name"], "work": work,
                                 "mats": mats, "done": done, "manual": done})
                    if not done:
                        for m, n in mats.items():
                            add(m, P["upgrade_stop"]["stop"], n)
                for k in sorted(keep - mods):
                    warnings.append("%s: expected fitted mod '%s' not seen (%s)" % (it["name"], k, it.get("note", "")))
                for m in sorted(want):
                    jid = it["name"] + "|" + m
                    eng = P["mod_engineer"].get(m)
                    stop = engs.get(eng, {}).get("stop", "?")
                    auto = m in mods
                    done = auto or jid in self.manual
                    rec = P["recipes"].get(m, {})
                    self._book_add(plan_mod_recipe(m, it["family"]), "mod", rec, done, stop, eng)
                    jobs.append({"id": jid, "stop": stop, "item": it["name"], "work": m, "engineer": eng,
                                 "mats": rec, "done": done, "manual": (jid in self.manual) and not auto, "auto": auto})
                    if not done:
                        for mat, n in rec.items():
                            add(mat, stop, n)
                extra = mods - keep - want
                if extra:
                    warnings.append("%s: carries mods outside the plan: %s" % (it["name"], ", ".join(sorted(extra))))
        # unlocks
        for u in P.get("unlocks", []):
            dw = u.get("done_when") or {}
            auto = self.eng.get(dw.get("engineer")) in dw.get("progress", DONE_PROGRESS)
            done = auto or u["id"] in self.manual
            mats = dict(u.get("materials", {}))
            if u.get("any_of"):
                mats[" or ".join(u["any_of"])] = u["count"]
            jobs.append({"id": u["id"], "stop": u["stop"], "item": "Unlock " + u["engineer"] if not u["id"].startswith("ref") else "Referral for Yi Shen",
                         "work": u["what"], "mats": mats, "done": done, "manual": (u["id"] in self.manual) and not auto,
                         "auto": auto, "unlock": True})
            if not done:
                for m, n in mats.items():
                    add(m, u["stop"], n)
        self._unlock_steps(add, jobs, extra_stops)

        def have_of(m):
            if " or " in m:
                return sum(self._have(x) for x in m.split(" or "))
            return self._have(m)

        kinds = dict(self.recipes.get("kinds", {}))
        kinds.update(P.get("kinds", {}))
        rows = []
        for m, per in need.items():
            tot = sum(per.values())
            kind = kinds.get(m) or (self.inventory.get(norm(m), {}).get("kind")) or ("data" if " or " in m else "?")
            rows.append({"material": m, "kind": kind, "have": have_of(m), "need": tot, "per": per})
        need_tot = {norm(r["material"]): r["need"] for r in rows if " or " not in r["material"]}
        for r in rows:
            if " or " not in r["material"]:
                continue
            # Any of these will do: reserve from what is held beyond the fixed
            # needs, the largest holding first, and the rest from the first.
            alts = r["material"].split(" or ")
            left = r["need"]
            free = {x: max(0, self._have(x) - need_tot.get(norm(x), 0)) for x in alts}
            for x in sorted(alts, key=lambda x: -free[x]):
                take = min(left, free[x])
                if take:
                    need_tot[norm(x)] = need_tot.get(norm(x), 0) + take
                    left -= take
            if left:
                need_tot[norm(alts[0])] = need_tot.get(norm(alts[0]), 0) + left
        spare = []
        for k, rec in self.inventory.items():
            s = rec["count"] - need_tot.get(k, 0)
            if s > 0:
                spare.append({"material": rec["name"], "kind": rec["kind"], "have": rec["count"],
                              "need": need_tot.get(k, 0), "spare": s})
        totals = {}
        for rec in self.inventory.values():
            totals[rec["kind"]] = totals.get(rec["kind"], 0) + rec["count"]
        stops = [{"code": P["upgrade_stop"]["stop"], "label": P["upgrade_stop"]["where"]}]
        for e, v in sorted(engs.items(), key=lambda x: x[1]["stop"]):
            stops.append({"code": v["stop"], "label": "%s (%s)" % (e, v["system"]),
                          "progress": self.eng.get(e, "not met")})
        for code, label in extra_stops.items():
            stops.append({"code": code, "label": label})
        order = [x["code"] for x in stops]
        book = sorted(self._book.values(), key=lambda b: (order.index(b["stop"]) if b["stop"] in order else 99,
                                                          b["cat"] != "upgrade", b["label"]))
        imp = None
        if self.imp:
            imp = {"type": self.imp["type"], "name": self.imp["name"], "imported": self.imp.get("imported"),
                   "link": self.imp.get("link", "")}
        if self.unknown_mods:
            warnings.append("Unrecognised mod codes in the journal: " + ", ".join(sorted(self.unknown_mods)))
        try:
            ships = self._ship_view()
        except Exception as ex:  # keep the on-foot view alive
            ships = {"error": "%s: %s" % (type(ex).__name__, ex)}
        self.version += 1
        self.snapshot = {
            "ships": ships, "logs": self.logs,
            "version": self.version, "updated": time.strftime("%H:%M:%S"), "last_event": self.last_event,
            "where": self.where, "stops": stops, "rows": rows, "spare": spare, "jobs": jobs,
            "totals": totals, "component_cap": COMPONENT_CAP, "warnings": warnings, "import": imp,
            "recipes": book, "plan": {"loaded": self.has_plan(), "name": os.path.basename(self._plan_file() or "")},
        }

    def state(self):
        with self.lock:
            return self.snapshot


# ---------- web
PAGE = r"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>ED Engineering Live</title>
<style>
:root{--bg:#0d1014;--panel:#151a20;--line:#252c35;--text:#d6dde5;--dim:#7d8894;--acc:#ff9d2e;--bad:#ff5d5d;--good:#5fd38d;--data:#6cb6ff;--goods:#e3c26b;--comp:#c99bff}
*{box-sizing:border-box}html,body{margin:0;background:var(--bg);color:var(--text);font:14px/1.35 "Inter","Segoe UI",system-ui,sans-serif}
header{display:flex;gap:18px;align-items:center;padding:10px 16px;border-bottom:1px solid var(--line);flex-wrap:wrap}
h1{font-size:16px;margin:0;letter-spacing:.06em;text-transform:uppercase;color:var(--acc)}
.meta{color:var(--dim);font-size:12px}.live{width:8px;height:8px;border-radius:50%;background:var(--bad);display:inline-block;margin-right:6px}
.live.on{background:var(--good);box-shadow:0 0 8px var(--good)}
main{display:grid;grid-template-columns:1fr 1fr;gap:12px;padding:12px}
@media(max-width:900px){main{grid-template-columns:1fr}}
section{background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:12px;min-width:0}
h2{font-size:13px;margin:0 0 8px;text-transform:uppercase;letter-spacing:.08em;color:var(--dim);display:flex;justify-content:space-between;gap:8px}
h2 b{color:var(--text)}
.chips{display:flex;gap:6px;flex-wrap:wrap;margin-bottom:10px}
.chip{border:1px solid var(--line);background:transparent;color:var(--text);border-radius:14px;padding:3px 10px;cursor:pointer;font:inherit;font-size:12px}
.chip.on{background:var(--acc);color:#111;border-color:var(--acc)}
table{width:100%;border-collapse:collapse;font-variant-numeric:tabular-nums}
th,td{padding:3px 6px;text-align:left;border-bottom:1px solid var(--line);white-space:nowrap}
th{color:var(--dim);font-weight:500;font-size:12px}td.n,th.n{text-align:right}
td.mat{white-space:normal}
.short{color:var(--bad);font-weight:600}.ok{color:var(--good)}
.k{font-size:11px;padding:1px 6px;border-radius:9px;border:1px solid}
.k.data{color:var(--data);border-color:var(--data)}.k.goods{color:var(--goods);border-color:var(--goods)}.k.component{color:var(--comp);border-color:var(--comp)}
.sub{margin-top:14px}.note{color:var(--dim);font-size:12px;margin:4px 0 0}
.bar{height:6px;background:var(--line);border-radius:3px;overflow:hidden;width:160px;display:inline-block;vertical-align:middle;margin-left:6px}
.bar i{display:block;height:100%;background:var(--acc)}
.jgrp{display:flex;gap:10px;align-items:baseline;margin:12px 0 2px;padding-bottom:3px;border-bottom:1px solid var(--acc)}
.jgrp .jcode{color:#111;background:var(--acc);border-radius:4px;padding:0 6px;font-size:11px;font-weight:700}
.jgrp b{font-size:13px}.jgrp .meta{margin-left:auto}
.jrow{display:grid;grid-template-columns:22px minmax(0,1fr) auto 52px 54px;gap:8px;align-items:center;padding:3px 0;border-bottom:1px solid var(--line);font-size:13px}
.jrow.done{color:var(--dim)}.jrow.done .jtxt{text-decoration:line-through}
.jrow .jtxt{min-width:0;overflow-wrap:anywhere}.jrow .jinfo{color:var(--dim);font-size:12px;text-align:right}
.jrow .jcnt{text-align:right;font-variant-numeric:tabular-nums}.jrow .jbtn{display:flex;gap:4px;justify-content:flex-end}
.jobs input{accent-color:var(--acc);margin:0}

.warn{color:var(--goods);font-size:12px;margin:2px 0}
.tot{display:flex;gap:14px;flex-wrap:wrap;margin-bottom:10px;font-size:13px}.tot b{font-size:18px}
label.tg{font-size:12px;color:var(--dim);cursor:pointer}
.btn{border:1px solid var(--acc);background:transparent;color:var(--acc);border-radius:6px;padding:4px 12px;cursor:pointer;font:inherit;font-size:12px}
.btn.solid{background:var(--acc);color:#111}.btn.ghost{border-color:var(--line);color:var(--dim)}.btn:disabled{opacity:.4;cursor:default}
.target{font-size:12px;border:1px solid var(--line);border-radius:12px;padding:2px 10px}.target b{color:var(--acc)}
.push{margin-left:auto;display:flex;gap:8px;align-items:center}

.jobs .adj{border:1px solid var(--line);background:transparent;color:var(--text);border-radius:4px;width:24px;height:22px;cursor:pointer;font:inherit;line-height:1}
.modal{position:fixed;inset:0;background:rgba(0,0,0,.6);display:none;align-items:flex-start;justify-content:center;padding:60px 16px;z-index:10}
.modal.open{display:flex}.box{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:18px;width:min(640px,100%);max-height:calc(100vh - 120px);overflow:auto}
.box h3{margin:0 0 6px;font-size:15px}.box textarea{width:100%;min-height:90px;background:var(--bg);color:var(--text);border:1px solid var(--line);border-radius:6px;padding:8px;font:12px/1.4 ui-monospace,monospace;resize:vertical}
.row{display:flex;gap:8px;justify-content:flex-end;margin-top:10px;align-items:center}.err{color:var(--bad);font-size:13px;margin:8px 0 0}
.row .file{margin-right:auto}.empty{padding:28px 12px;text-align:center;color:var(--dim)}.empty b{color:var(--text)}
#book,.book{margin:0 12px 12px}#book summary,.book summary{cursor:pointer;list-style:none}#book summary::-webkit-details-marker,.book summary::-webkit-details-marker{display:none}
.book summary h2{justify-content:flex-start}.book summary h2 span{margin-left:auto}.book summary h2::before{content:"▸ ";color:var(--acc)}.book[open] summary h2::before{content:"▾ "}
.tabs{display:flex;gap:4px}.tab{border:1px solid var(--line);background:transparent;color:var(--dim);border-radius:6px;padding:4px 12px;cursor:pointer;font:inherit;font-size:13px}
.tab.on{color:#111;background:var(--acc);border-color:var(--acc)}
.k.raw{color:#7fd1a8;border-color:#7fd1a8}.k.mfc{color:var(--goods);border-color:var(--goods)}.k.enc{color:var(--data);border-color:var(--data)}
.tgt{margin:10px 0 4px;display:flex;gap:8px;align-items:baseline;flex-wrap:wrap}.tgt b{color:var(--acc)}.tgt .meta{margin-left:auto}
.job{display:grid;grid-template-columns:150px 1fr auto;gap:2px 10px;padding:4px 0;border-bottom:1px solid var(--line);font-size:13px}
.job .sl{color:var(--dim)}.job .wk{color:var(--text)}.job .who{color:var(--dim);font-size:12px;text-align:right}.job .who b{color:var(--good);font-weight:500}.job .who i{color:var(--goods);font-style:normal}
.tag{font-size:11px;border:1px solid var(--goods);color:var(--goods);border-radius:9px;padding:0 6px;margin-left:6px}
.trd{display:flex;justify-content:space-between;padding:3px 0;border-bottom:1px solid var(--line);font-size:13px}.trd span:last-child{color:var(--good)}
.over{color:var(--goods)}
#book summary h2{justify-content:flex-start}#book summary h2 span{margin-left:auto}
#book summary h2::before{content:"▸ ";color:var(--acc)}#book[open] summary h2::before{content:"▾ "}
.cards{display:grid;grid-template-columns:repeat(auto-fill,minmax(300px,1fr));gap:10px;margin-top:8px}
.card{border:1px solid var(--line);border-radius:8px;padding:8px 10px}.card.done{opacity:.45}
.card h4{margin:0;font-size:13px;display:flex;justify-content:space-between;gap:8px}.card h4 span{color:var(--dim);font-weight:400;white-space:nowrap}
.card .sub2{color:var(--dim);font-size:12px;margin:2px 0 6px}
</style></head><body>
<header><h1>ED Engineering</h1><nav class="tabs"><button class="tab" data-v="onfoot">On foot</button><button class="tab" data-v="ships">Ships</button></nav><span class="meta"><span id="live" class="live"></span><span id="upd">connecting…</span></span>
<span class="meta" id="where"></span><span class="meta" id="locker"></span><button class="btn ghost" id="logsbtn" title="Journal folder">Journal folder</button>
<span class="push"><span class="target" id="target"></span><button class="btn ghost" id="useplan" style="display:none">Use plan</button><button class="btn ghost" id="cleartgt" style="display:none">Clear</button><button class="btn" id="importbtn">Load target</button></span></header>
<div class="modal" id="logsmodal"><div class="box">
 <h3>Where are your journals?</h3>
 <p class="note">Choose the folder Elite Dangerous writes its journals to (the one with Journal*.log, ShipLocker.json and Backpack.json). On Windows that's usually Saved Games\Frontier Developments\Elite Dangerous in your user folder; under Steam Proton it's the same path inside the game's compatdata prefix. It's remembered for next time.</p>
 <div class="row" style="justify-content:flex-start"><button class="btn solid" id="logsbrowse">Browse…</button><span class="note">opens a folder picker on this computer</span></div>
 <p class="note" style="margin-top:12px">Or type or paste the path:</p>
 <input id="logspath" style="width:100%;background:var(--bg);color:var(--text);border:1px solid var(--line);border-radius:6px;padding:7px;font:12px ui-monospace,monospace" placeholder="/home/you/…/Elite Dangerous">
 <div id="logserr" class="err"></div>
 <div class="row"><button class="btn ghost" id="logscancel">Cancel</button><button class="btn solid" id="logsuse">Use this folder</button></div>
</div></div>
<div class="modal" id="modal"><div class="box">
 <h3>Load a target</h3>
 <p class="note"><b>Ships:</b> an EDSY, Coriolis or EDOMH ship link, or SLEF JSON; you pick which of your ships it is for. <b>On foot:</b> as below.</p>
 <p class="note">Paste an EDOMH wishlist or on-foot loadout link (https://link.edomh.nl/… or edomh://…); class steps and mods you add from then on are counted off automatically. Or open a plan file (onfoot_plan.json format), which is kept for next time. EDOMH's text export of a wishlist also works, as fixed material totals with no progress tracking.</p>
 <textarea id="imptext" placeholder="https://link.edomh.nl/…"></textarea>
 <div id="imperr" class="err"></div>
 <div id="impprev"></div>
 <div class="row"><label class="btn ghost file">Open file…<input type="file" id="impfile" accept=".json,.txt,application/json,text/plain" hidden></label><button class="btn ghost" id="impcancel">Cancel</button><button class="btn" id="imppreview">Preview</button><button class="btn solid" id="impgo" disabled>Replace target</button></div>
</div></div>
<div id="v-onfoot">
<main>
<section id="left">
 <h2><b>Still short</b><label class="tg"><input type="checkbox" id="covered"> show covered</label></h2>
 <div class="chips" id="stops"></div>
 <div class="tot" id="tot"></div>
 <table><thead><tr><th>Material</th><th>Kind</th><th class="n">Have</th><th class="n">Need</th><th class="n">Short</th></tr></thead><tbody id="short"></tbody></table>
 <div class="sub"><h2><b>Jobs</b><span id="jobcount"></span></h2><div class="jobs" id="jobs"></div>
 <p class="note">Ticks happen by themselves when the journal shows the mod, class or unlock. Tick by hand for anything it hasn't caught yet; a mod shows up in the journal once that item appears in a loadout.</p>
 <div id="warn"></div></div>
</section>
<section id="right">
 <h2><b>Barter away</b><span>components the target doesn't need</span></h2>
 <table><thead><tr><th>Component</th><th class="n">Have</th><th class="n">Target</th><th class="n">Spare</th></tr></thead><tbody id="away"></tbody></table>
 <div class="sub"><h2><b>Barter for</b><span>components you're short (whole target)</span></h2>
 <table><thead><tr><th>Component</th><th class="n">Have</th><th class="n">Need</th><th class="n">Short</th></tr></thead><tbody id="for"></tbody></table></div>
 <div class="sub"><h2><b>Sell</b><span>goods and data the target doesn't need</span></h2>
 <table><thead><tr><th>Item</th><th>Kind</th><th class="n">Have</th><th class="n">Target</th><th class="n">Spare</th></tr></thead><tbody id="sell"></tbody></table>
 <p class="note">Bartenders barter components only; goods and data sell for credits (illegal items only in Anarchy systems). Goods and data you're short come from settlements and missions.</p></div>
</section>
</main>
<details id="book" open><summary><h2><b>Recipes</b><span id="bookcount"></span></h2></summary>
 <p class="note">What one roll of each recipe takes, and what all the rolls still to do take. Red: you're short of that material for the whole target. Follows the stop chip.</p>
 <div class="cards" id="cards"></div></details>
</div>
<div id="v-ships" style="display:none">
<main>
<section>
 <h2><b>Still short</b><label class="tg"><input type="checkbox" id="scovered"> show covered</label></h2>
 <div class="chips" id="schips"></div>
 <div class="tot" id="stot"></div>
 <table><thead><tr><th>Material</th><th>Kind</th><th class="n">G</th><th class="n">Have</th><th class="n">Need</th><th class="n">Short</th></tr></thead><tbody id="sshort"></tbody></table>
 <div class="sub"><h2><b>Work left</b><span id="sjobcount"></span></h2><div id="sjobs"></div>
 <p class="note">Rolls per grade: G1 one, G5 five. Work drops off as the journal's Loadout shows it done. "who": the engineer furthest along who works that module to the grade, then others; experimentals are applied in person.</p></div>
</section>
<section>
 <h2><b>Material trader</b><span>trades that cover what every build is short of</span></h2>
 <div id="strades"></div>
 <div class="sub"><h2><b>Still to collect</b><span>what no trade covers</span></h2>
 <table><thead><tr><th>Material</th><th>Kind</th><th class="n">Short</th></tr></thead><tbody id="sleft"></tbody></table></div>
 <div class="sub"><h2><b>Spare</b><span>held beyond every build</span></h2>
 <table><thead><tr><th>Material</th><th>Kind</th><th class="n">G</th><th class="n">Have</th><th class="n">Builds</th><th class="n">Spare</th></tr></thead><tbody id="sspare"></tbody></table></div>
</section>
</main>
<details id="sbook" class="book" open><summary><h2><b>Recipes</b><span id="sbookcount"></span></h2></summary>
 <p class="note">What one roll of each blueprint grade or experimental takes, and what all its rolls still to do take. Follows the ship chip.</p>
 <div class="cards" id="scards"></div></details>
</div>
<script>
let S=null, stop=localStorageGet('stop')||'all', askedOnce=false;
function localStorageGet(k){try{return localStorage.getItem(k)}catch(e){return null}}
function localStorageSet(k,v){try{localStorage.setItem(k,v)}catch(e){}}
const $=id=>document.getElementById(id);
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const kind=k=>`<span class="k ${esc(k)}">${esc(k)}</span>`;
$('covered').checked=localStorageGet('covered')==='1';
$('covered').onchange=()=>{localStorageSet('covered',$('covered').checked?'1':'0');render()};
function render(){
 if(!S)return;
 const imp=S.import, pl=S.plan||{}, none=!imp&&!pl.loaded;
 $('logsbtn').title=S.logs||'No journal folder chosen';$('logscancel').style.display=S.logs?'':'none';
 if(!S.logs){if(!LM.classList.contains('open'))openLogs();$('upd').textContent='no journal folder chosen';return}
 $('upd').textContent='updated '+S.updated+(S.last_event?' · last event '+S.last_event.replace('T',' ').replace('Z',' UTC'):'');
 const w=S.where||{};$('where').textContent=w.system?((w.docked&&w.station)?w.station+', ':'')+w.system:'';
 const c=(S.totals||{}).component||0;$('locker').innerHTML=`components ${c}/${S.component_cap}<span class="bar"><i style="width:${Math.min(100,c/S.component_cap*100)}%"></i></span>`;
 const chips=[{code:'all',label:'All stops'}].concat(S.stops);
 $('stops').innerHTML=chips.map(s=>`<button class="chip ${s.code===stop?'on':''}" data-s="${esc(s.code)}" title="${esc(s.progress||'')}">${s.code==='all'?'All':esc(s.code)} <span style="opacity:.7">${s.code==='all'?'':esc(s.label)}</span></button>`).join('');
 document.querySelectorAll('.chip').forEach(b=>b.onclick=()=>{stop=b.dataset.s;localStorageSet('stop',stop);render()});
 const rows=S.rows.map(r=>{const n=stop==='all'?r.need:(r.per[stop]||0);return {...r,n,s:Math.max(0,n-r.have)}}).filter(r=>r.n>0&&($('covered').checked||r.s>0));
 rows.sort((a,b)=>b.s-a.s||a.material.localeCompare(b.material));
 if(none){$('short').innerHTML='<tr><td colspan="5"><div class="empty"><b>No target loaded.</b><br>Choose <b>Load target</b> and paste an EDOMH link, or open a plan file.<br>Until then, only engineer unlock steps count.</div></td></tr>'}
 else $('short').innerHTML=rows.map(r=>`<tr><td class="mat">${esc(r.material)}</td><td>${kind(r.kind)}</td><td class="n">${r.have}</td><td class="n">${r.n}</td><td class="n ${r.s?'short':'ok'}">${r.s||'✓'}</td></tr>`).join('')||'<tr><td colspan="5" class="ok">Nothing short here.</td></tr>';
 const t={data:0,goods:0,component:0};S.rows.forEach(r=>{const n=stop==='all'?r.need:(r.per[stop]||0);const s=Math.max(0,n-r.have);const k=t[r.kind]!==undefined?r.kind:'data';t[k]+=s});
 $('tot').innerHTML=`<span>data short <b class="${t.data?'short':'ok'}">${t.data}</b></span><span>goods short <b class="${t.goods?'short':'ok'}">${t.goods}</b></span><span>components short <b class="${t.component?'short':'ok'}">${t.component}</b></span>`;
 $('target').innerHTML=imp?`Target: <b>${esc(imp.name)}</b> <span style="opacity:.7">(EDOMH${imp.type==='export'?' export':''}, ${esc(imp.imported||'')})</span>`:pl.loaded?`Target: <b>plan</b> <span style="opacity:.7">(${esc(pl.name)})</span>`:'Target: <b>none</b>';
 $('useplan').style.display=imp&&pl.loaded?'':'none';
 $('cleartgt').style.display=none?'none':'';
 if(none&&!askedOnce&&!((S.ships||{}).targets||[]).length&&!LM.classList.contains('open')){askedOnce=true;openModal()}
 const jobs=S.jobs.filter(j=>stop==='all'||j.stop===stop);
 if(imp&&imp.type==='wishlist'){const q=jobs.filter(j=>j.imported).reduce((a,j)=>a+(j.qty||0),0),l=jobs.filter(j=>j.imported).reduce((a,j)=>a+(j.left||0),0);$('jobcount').textContent=l+' of '+q+' rolls left'}
 else{const left=jobs.filter(j=>!j.done).length;$('jobcount').textContent=left+' of '+jobs.length+' left'}
 const order=S.stops.map(s=>s.code);
 const groups=[];jobs.forEach(j=>{let g=groups.find(x=>x.code===j.stop);if(!g){g={code:j.stop,jobs:[]};groups.push(g)}g.jobs.push(j)});
 groups.sort((a,b)=>{const ia=order.indexOf(a.code),ib=order.indexOf(b.code);return (ia<0?99:ia)-(ib<0?99:ib)});
 $('jobs').innerHTML=groups.map(g=>{
  const so=S.stops.find(x=>x.code===g.code)||{label:''};
  const named=so.label&&so.label!==g.code&&g.code.length<=3;
  const title=named?so.label:g.code+(so.label&&so.label!==g.code?' · '+so.label:'');
  const imp=g.jobs.some(j=>j.imported&&j.recipe);
  const left=imp?g.jobs.reduce((a,j)=>a+(j.left||0),0):g.jobs.filter(j=>!j.done).length;
  const tot=imp?g.jobs.reduce((a,j)=>a+(j.qty||0),0):g.jobs.length;
  g.jobs.sort((a,b)=>(a.done-b.done)||String(a.item).localeCompare(String(b.item)));
  const head=`<div class="jgrp">${named?`<span class="jcode">${esc(g.code)}</span>`:''}<b>${esc(title)}</b>${so.progress&&so.progress!=='not met'?`<span class="note">${esc(so.progress)}</span>`:''}<span class="meta">${left} of ${tot} ${imp?'rolls ':''}left</span></div>`;
  return head+g.jobs.map(j=>{
   if(j.imported&&j.recipe){const t=[j.seen?j.seen+' seen in journal':'',j.adj?j.adj+' by hand':''].filter(Boolean).join(', ');
    return `<div class="jrow ${j.done?'done':''}"><span></span><span class="jtxt">${esc(j.item)}${j.work?': '+esc(j.work):''}</span><span class="jinfo">${esc(t)}</span><span class="jcnt">${j.left}/${j.qty}</span><span class="jbtn">${j.auto?'':`<button class="adj" data-r="${esc(j.recipe)}" data-d="1" title="one done (by hand)">−</button><button class="adj" data-r="${esc(j.recipe)}" data-d="-1" title="undo one">+</button>`}</span></div>`}
   if(j.fixed)return `<div class="jrow"><span></span><span class="jtxt">${esc(j.item)}: ${esc(j.work)}</span><span></span><span></span><span></span></div>`;
   const who=j.engineer&&j.engineer!==g.code?j.engineer:'';
   return `<div class="jrow ${j.done?'done':''}"><input type="checkbox" ${j.done?'checked':''} ${j.auto?'disabled title="seen in the journal"':''} data-id="${esc(j.id)}"><span class="jtxt">${esc(j.item)}: ${esc(j.work)}</span><span class="jinfo">${esc(who)}</span><span></span><span></span></div>`}).join('')}).join('');
 document.querySelectorAll('.jobs input').forEach(i=>i.onchange=()=>post('/toggle',{id:i.dataset.id}));
 document.querySelectorAll('.jobs .adj').forEach(b=>b.onclick=()=>post('/adjust',{recipe:b.dataset.r,delta:+b.dataset.d}));
 $('warn').innerHTML=(S.warnings||[]).map(w=>`<p class="warn">⚠ ${esc(w)}</p>`).join('');
 const shortSet=new Set(S.rows.filter(r=>r.need>r.have).map(r=>r.material));
 const bk=(S.recipes||[]).filter(b=>stop==='all'||b.stop===stop);
 const bl=bk.reduce((a,b)=>a+b.left,0),bq=bk.reduce((a,b)=>a+b.qty,0);
 $('bookcount').textContent=bk.length?`${bk.length} recipes · ${bl} of ${bq} rolls left`:'';
 $('cards').innerHTML=bk.map(b=>{const m=Object.entries(b.per);
  return `<div class="card ${b.left?'':'done'}"><h4>${esc(b.label)}<span>${b.left} of ${b.qty} left</span></h4><div class="sub2">${esc(b.stop)}${b.engineer?' · '+esc(b.engineer):''}</div>
  <table><thead><tr><th>Material</th><th class="n">Per roll</th><th class="n">× ${b.left} left</th></tr></thead><tbody>${m.map(([k,v])=>`<tr><td class="mat ${b.left&&shortSet.has(k)?'short':''}">${esc(k)}</td><td class="n">${v}</td><td class="n">${v*b.left}</td></tr>`).join('')}
  <tr><td class="n" style="color:var(--dim)">total</td><td class="n">${m.reduce((a,[,v])=>a+v,0)}</td><td class="n">${m.reduce((a,[,v])=>a+v*b.left,0)}</td></tr></tbody></table></div>`}).join('')||'<p class="note">No recipes in the target.</p>';
 const sp=S.spare.slice().sort((a,b)=>b.spare-a.spare);
 $('away').innerHTML=sp.filter(r=>r.kind==='component').map(r=>`<tr><td class="mat">${esc(r.material)}</td><td class="n">${r.have}</td><td class="n">${r.need}</td><td class="n ok">${r.spare}</td></tr>`).join('')||'<tr><td colspan="4">None.</td></tr>';
 const bf=S.rows.filter(r=>r.kind==='component'&&r.need>r.have).sort((a,b)=>(b.need-b.have)-(a.need-a.have));
 $('for').innerHTML=bf.map(r=>`<tr><td class="mat">${esc(r.material)}</td><td class="n">${r.have}</td><td class="n">${r.need}</td><td class="n short">${r.need-r.have}</td></tr>`).join('')||'<tr><td colspan="4" class="ok">Nothing.</td></tr>';
 renderShips();
 $('sell').innerHTML=sp.filter(r=>r.kind==='data'||r.kind==='goods').sort((a,b)=>a.kind.localeCompare(b.kind)||b.spare-a.spare).map(r=>`<tr><td class="mat">${esc(r.material)}</td><td>${kind(r.kind)}</td><td class="n">${r.have}</td><td class="n">${r.need}</td><td class="n ok">${r.spare}</td></tr>`).join('')||'<tr><td colspan="5">None.</td></tr>';
}
let view=localStorageGet('view')||'onfoot', schip='all';
function setView(v){view=v;localStorageSet('view',v);document.querySelectorAll('.tab').forEach(t=>t.classList.toggle('on',t.dataset.v===v));
 $('v-onfoot').style.display=v==='onfoot'?'':'none';$('v-ships').style.display=v==='ships'?'':'none';
 document.querySelector('.push').style.display='flex';$('target').style.display=v==='onfoot'?'':'none';
 $('useplan').style.visibility=v==='onfoot'?'':'hidden';$('cleartgt').style.visibility=v==='onfoot'?'':'hidden'}
document.querySelectorAll('.tab').forEach(t=>t.onclick=()=>{setView(t.dataset.v);render()});
setView(view);
$('scovered').checked=localStorageGet('scovered')==='1';
$('scovered').onchange=()=>{localStorageSet('scovered',$('scovered').checked?'1':'0');renderShips()};
const KL={raw:'raw',mfc:'mfc',enc:'enc'};
function renderShips(){
 const V=S&&S.ships;if(!V)return;
 if(V.error){$('sjobs').innerHTML=`<p class="warn">⚠ Ships view failed: ${esc(V.error)}</p>`;return}
 const T=V.targets||[];if(schip!=='all'&&!T.some(t=>t.key===schip))schip='all';
 $('schips').innerHTML=[{key:'all',label:'All builds'}].concat(T).map(t=>`<button class="chip ${t.key===schip?'on':''}" data-k="${esc(t.key)}">${esc(t.label)}</button>`).join('');
 document.querySelectorAll('#schips .chip').forEach(b=>b.onclick=()=>{schip=b.dataset.k;renderShips()});
 const rows=V.rows.map(r=>{const n=schip==='all'?r.need:(r.per[schip]||0);return {...r,n,s:Math.max(0,n-r.have)}}).filter(r=>r.n>0&&($('scovered').checked||r.s>0));
 rows.sort((a,b)=>b.s-a.s||a.material.localeCompare(b.material));
 if(!T.length)$('sshort').innerHTML='<tr><td colspan="6"><div class="empty"><b>No ship builds loaded.</b><br>Choose <b>Load target</b> and paste an EDSY, Coriolis or EDOMH ship link, or SLEF.<br>Each build is set against a ship you own, or kept as planned.</div></td></tr>';
 else $('sshort').innerHTML=rows.map(r=>`<tr><td class="mat">${esc(r.material)}</td><td>${kind(KL[r.kind]||r.kind)}</td><td class="n">${r.grade}</td><td class="n">${r.have}</td><td class="n ${r.n>r.cap?'over':''}" title="${r.n>r.cap?'more than the '+r.cap+' you can hold: gather in batches':''}">${r.n}${r.n>r.cap?' ⚠':''}</td><td class="n ${r.s?'short':'ok'}">${r.s||'✓'}</td></tr>`).join('')||'<tr><td colspan="6" class="ok">Nothing short here.</td></tr>';
 const t={raw:0,mfc:0,enc:0};V.rows.forEach(r=>{const n=schip==='all'?r.need:(r.per[schip]||0);t[r.kind]=(t[r.kind]||0)+Math.max(0,n-r.have)});
 $('stot').innerHTML=`<span>raw short <b class="${t.raw?'short':'ok'}">${t.raw}</b></span><span>manufactured short <b class="${t.mfc?'short':'ok'}">${t.mfc}</b></span><span>encoded short <b class="${t.enc?'short':'ok'}">${t.enc}</b></span>`;
 const shown=T.filter(x=>schip==='all'||x.key===schip);
 let nj=0,nr=0;
 $('sjobs').innerHTML=shown.map(tg=>{nj+=tg.jobs.length;
  const head=`<div class="tgt"><b>${esc(tg.label)}</b><span class="note">${esc(tg.name)}${tg.source?' · '+esc(tg.source):''}${tg.missing?' · <span class="short">not in your fleet any more</span>':''}</span><span class="meta">${tg.jobs.length} slot${tg.jobs.length===1?'':'s'} left <button class="btn ghost" data-rm="${esc(tg.key)}" style="padding:1px 8px;margin-left:6px">Remove</button></span></div>`;
  const body=tg.jobs.map(j=>{nr+=j.rolls||0;
   if(j.kind==='remove')return `<div class="job"><span class="sl">${esc(j.slot)}</span><span class="wk">${esc(j.text)}</span><span></span></div>`;
   const w=j.who||[],best=w[0];
   const whoTxt=best?`<${best.progress==='Unlocked'?'b':'i'}>${esc(best.name)}</${best.progress==='Unlocked'?'b':'i'}> ${esc(best.system)}${best.progress!=='Unlocked'?' ('+esc(best.progress)+')':''}${w.length>1?' +'+(w.length-1):''}`:'';
   const title=w.map(x=>`${x.name} (${x.system}) G${x.max} · ${x.progress}${x.rank?' rank '+x.rank:''}`).join('\n');
   const work=[j.span?`${esc(j.span)} ${esc(j.blueprint)} · ${j.rolls} roll${j.rolls===1?'':'s'}`:'',j.effect?'+ '+esc(j.effect):''].filter(Boolean).join(' ');
   return `<div class="job"><span class="sl">${esc(j.slot)}</span><span class="wk">${esc(j.module)}${j.fit?`<span class="tag">${esc(j.fit==='purchase'?'buy':'from storage')}</span>`:''}${work?'<br><span class="note">'+work+'</span>':''}</span><span class="who" title="${esc(title)}">${whoTxt}</span></div>`}).join('')||'<p class="note ok">Matches its build.</p>';
  return head+body}).join('');
 document.querySelectorAll('[data-rm]').forEach(b=>b.onclick=()=>{if(confirm('Remove this build?'))post('/ships/remove',{key:b.dataset.rm})});
 $('sjobcount').textContent=T.length?`${nj} slots · ${nr} rolls`:'';
 const tr=V.trades||[],byk={};tr.forEach(x=>(byk[x.kind]=byk[x.kind]||[]).push(x));
 const KN={raw:'Raw',mfc:'Manufactured',enc:'Encoded'};
 $('strades').innerHTML=['raw','mfc','enc'].filter(k=>byk[k]).map(k=>`<h2 style="margin-top:10px;margin-bottom:2px"><b>${KN[k]} trader</b></h2><p class="note" style="margin:0 0 4px">${(V.traders[k]||[]).map(x=>esc(x.station)+', '+esc(x.system)+(x.ly!=null?' · '+x.ly.toFixed(0)+' ly':'')+(x.guess?' (by economy)':'')).join(' — ')||'None docked at yet.'}</p>`+byk[k].map(x=>`<div class="trd"><span>${x.give_count} ${esc(x.give_name)}</span><span>→ ${x.get_count} ${esc(x.get_name)}</span></div>`).join('')).join('')||'<p class="note">No trades needed'+(T.length?'':' (no builds loaded)')+'.</p>';
 $('sleft').innerHTML=(V.left||[]).sort((a,b)=>b.need-a.need).map(x=>`<tr><td class="mat">${esc(x.material)}</td><td>${kind(x.kind)}</td><td class="n short">${x.need}</td></tr>`).join('')||'<tr><td colspan="3" class="ok">Nothing: trades cover it.</td></tr>';
 $('sspare').innerHTML=(V.spare||[]).map(x=>`<tr><td class="mat">${esc(x.material)}</td><td>${kind(x.kind)}</td><td class="n">${x.grade}</td><td class="n">${x.have}</td><td class="n">${x.need}</td><td class="n ok">${x.spare}</td></tr>`).join('')||'<tr><td colspan="6">None.</td></tr>';
 const shortSet=new Set(V.rows.filter(r=>r.need>r.have).map(r=>r.material));
 const bk=(V.recipes||[]).map(r=>({...r,left:schip==='all'?r.rolls:(r.per_target[schip]||0)})).filter(r=>r.left>0);
 $('sbookcount').textContent=bk.length?`${bk.length} recipes · ${bk.reduce((a,b)=>a+b.left,0)} rolls`:'';
 $('scards').innerHTML=bk.map(b=>{const m=Object.entries(b.per);
  return `<div class="card"><h4>${esc(b.label)}<span>${b.left} roll${b.left===1?'':'s'}</span></h4><div class="sub2">${esc(b.what||'')}</div>
  <table><thead><tr><th>Material</th><th class="n">Per roll</th><th class="n">× ${b.left}</th></tr></thead><tbody>${m.map(([k,v])=>`<tr><td class="mat ${shortSet.has(k)?'short':''}">${esc(k)}</td><td class="n">${v}</td><td class="n">${v*b.left}</td></tr>`).join('')}</tbody></table></div>`}).join('')||'<p class="note">No recipes.</p>';
}
function post(u,b){return fetch(u,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(b||{})}).then(r=>r.json().catch(()=>({})))}
const M=$('modal'), LM=$('logsmodal');
function openLogs(){LM.classList.add('open');$('logserr').textContent='';$('logspath').value=(S&&S.logs)||''}
$('logsbtn').onclick=openLogs;
$('logscancel').onclick=()=>LM.classList.remove('open');
async function logsDone(r){if(r.error){$('logserr').textContent=r.error;return}if(r.cancelled)return;LM.classList.remove('open')}
$('logsbrowse').onclick=async()=>{$('logserr').textContent='Waiting for the folder picker…';$('logsbrowse').disabled=true;
 try{const r=await post('/logs/browse');$('logserr').textContent='';if(r.logs)$('logspath').value=r.logs;await logsDone(r)}finally{$('logsbrowse').disabled=false}};
$('logsuse').onclick=async()=>{$('logserr').textContent='Reading journals…';$('logsuse').disabled=true;
 try{const r=await post('/logs/set',{path:$('logspath').value});$('logserr').textContent='';await logsDone(r)}finally{$('logsuse').disabled=false}};
$('logspath').onkeydown=e=>{if(e.key==='Enter')$('logsuse').click()};
function openModal(){M.classList.add('open');$('imperr').textContent='';$('impprev').innerHTML='';$('impgo').disabled=true;$('imptext').focus()}
$('importbtn').onclick=openModal;
$('impfile').onchange=e=>{const f=e.target.files[0];if(!f)return;f.text().then(t=>{$('imptext').value=t;$('impgo').disabled=true;$('imppreview').click()});e.target.value=''};
$('cleartgt').onclick=()=>{if(confirm('Clear the target? The page goes back to having nothing loaded.'))post('/target/clear')};
$('impcancel').onclick=()=>M.classList.remove('open');
M.onclick=e=>{if(e.target===M)M.classList.remove('open')};
document.addEventListener('keydown',e=>{if(e.key==='Escape'){M.classList.remove('open');if(S&&S.logs)LM.classList.remove('open')}});
$('imptext').oninput=()=>{$('impgo').disabled=true;$('impprev').innerHTML=''};
$('imppreview').onclick=async()=>{$('imperr').textContent='';$('impprev').innerHTML='<p class="note">Reading…</p>';
 const r=await post('/import/preview',{text:$('imptext').value});
 if(r.error){$('impprev').innerHTML='';$('imperr').textContent=r.error;return}
 const unk=r.items.filter(i=>!i.known).length;
 const unit={export:['materials','units'],plan:['items','mods'],wishlist:['recipes','rolls'],ship:['slots','modules']}[r.type];
 $('impprev').innerHTML=`<p class="note"><b>${esc(r.name)}</b>: ${r.items.length} ${unit[0]}, ${r.items.reduce((a,i)=>a+i.qty,0)} ${unit[1]}${unk?` · <span class="short">${unk} unknown</span>`:''}</p><table><thead><tr><th>${{export:'Material',plan:'Item',wishlist:'Recipe',ship:'Slot'}[r.type]}</th><th class="n">Qty</th></tr></thead><tbody>${r.items.map(i=>`<tr><td class="mat ${i.known?'':'short'}">${esc(i.label)}</td><td class="n">${i.qty}</td></tr>`).join('')}</tbody></table>`+(r.loadout_items?`<p class="note" style="margin-top:10px"><b>From the loadout:</b><br>${r.loadout_items.map(esc).join('<br>')}</p>`:'')
  +(r.type==='ship'?`<p class="note" style="margin-top:10px"><b>${esc(r.hull)}</b> build. Set it against: <select id="impship">${r.ships.map(o=>`<option value="${o.id}">${esc(o.label)}</option>`).join('')}<option value="plan">Planned (not owned yet)</option></select></p>`+(r.warnings&&r.warnings.length?`<p class="warn">${r.warnings.map(esc).join('<br>')}</p>`:''):'');
 if(r.type==='ship'){const n=$('impprev').querySelector('.note b');}
 $('impgo').disabled=false};
$('impgo').onclick=async()=>{const sel=$('impship');const r=await post('/import/commit',{text:$('imptext').value,ship_id:sel?sel.value:null});
 if(sel&&!r.error){setView('ships');render()}if(r.error){$('imperr').textContent=r.error;return}M.classList.remove('open')};
$('useplan').onclick=()=>{if(confirm('Drop the EDOMH import and go back to the plan?'))post('/import/clear')};
function connect(){
 const es=new EventSource('/events');
 es.onmessage=e=>{S=JSON.parse(e.data);$('live').classList.add('on');render()};
 es.onerror=()=>{$('live').classList.remove('on');$('upd').textContent='reconnecting…'};
}
connect();
</script></body></html>
"""


def pick_folder():
    """Open the system's folder picker (Tk) on this machine; '' if cancelled or unavailable."""
    import subprocess
    code = ("import tkinter as tk\nfrom tkinter import filedialog\nr=tk.Tk()\nr.withdraw()\n"
            "r.attributes('-topmost', True)\n"
            "print(filedialog.askdirectory(title='Choose your Elite Dangerous journal folder') or '')")
    try:
        out = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, timeout=600)
    except (OSError, subprocess.TimeoutExpired):
        raise ValueError("Couldn't open a folder dialog here; type or paste the folder path instead.")
    if out.returncode != 0:
        raise ValueError("Couldn't open a folder dialog (Tk isn't available); type or paste the folder path instead.")
    return out.stdout.strip()


def make_handler(tracker):
    class H(BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def _send(self, code, body, ctype):
            self.send_response(code)
            self.send_header("Content-Type", ctype)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            if self.path in ("/", "/index.html"):
                self._send(200, PAGE.encode(), "text/html; charset=utf-8")
            elif self.path == "/state.json":
                self._send(200, json.dumps(tracker.state()).encode(), "application/json")
            elif self.path == "/events":
                self.send_response(200)
                self.send_header("Content-Type", "text/event-stream")
                self.send_header("Cache-Control", "no-store")
                self.end_headers()
                seen = -1
                try:
                    while True:
                        st = tracker.state()
                        if st and st["version"] != seen:
                            seen = st["version"]
                            self.wfile.write(b"data: " + json.dumps(st).encode() + b"\n\n")
                            self.wfile.flush()
                        else:
                            self.wfile.write(b": ping\n\n")
                            self.wfile.flush()
                        time.sleep(POLL_SECONDS)
                except (BrokenPipeError, ConnectionResetError):
                    return
            else:
                self._send(404, b"not found", "text/plain")

        def _json(self, code, obj):
            self._send(code, json.dumps(obj).encode(), "application/json")

        def do_POST(self):
            try:
                n = int(self.headers.get("Content-Length", 0))
                body = json.loads(self.rfile.read(min(n, 200000)) or b"{}")
            except ValueError:
                return self._json(400, {"error": "bad request"})
            if self.path == "/toggle":
                job = body.get("id")
                if not isinstance(job, str) or len(job) > 200:
                    return self._json(400, {"error": "bad request"})
                tracker.toggle(job)
                return self._json(200, {"ok": True})
            if self.path == "/adjust":
                r, d = body.get("recipe"), body.get("delta")
                if not isinstance(r, str) or not isinstance(d, (int, float)):
                    return self._json(400, {"error": "bad request"})
                tracker.adjust(r, d)
                return self._json(200, {"ok": True})
            if self.path in ("/import/preview", "/import/commit"):
                text = body.get("text")
                if not isinstance(text, str) or not text.strip():
                    return self._json(200, {"error": "Paste a link or an export first."})
                try:
                    prev = tracker.preview_import(text)
                except Exception as ex:  # report decode/network problems to the page
                    hint = " The decoded link is saved in %s; send me that file and I'll match its format." % os.path.join(
                        os.path.dirname(tracker.import_path), "last-decoded.json") if not isinstance(ex, urllib.error.URLError) and "Paste an EDOMH" not in str(ex) else ""
                    return self._json(200, {"error": "Couldn't read that: %s.%s" % (ex, hint)})
                if self.path.endswith("commit"):
                    if prev["type"] == "ship":
                        tracker.add_ship_target(prev, body.get("ship_id"))
                    elif prev["type"] == "plan":
                        tracker.load_plan_text(text)
                    else:
                        tracker.commit_import(prev, text.strip().splitlines()[0])
                    return self._json(200, {"ok": True})
                prev = {k: v for k, v in prev.items() if k != "build"}
                return self._json(200, prev)
            if self.path == "/import/clear":
                tracker.clear_import()
                return self._json(200, {"ok": True})
            if self.path in ("/logs/browse", "/logs/set"):
                try:
                    path = pick_folder() if self.path.endswith("browse") else body.get("path")
                    if self.path.endswith("browse") and not path:
                        return self._json(200, {"cancelled": True})
                    return self._json(200, {"ok": True, "logs": tracker.set_logs(path)})
                except ValueError as ex:
                    return self._json(200, {"error": str(ex)})
            if self.path == "/ships/remove":
                key = body.get("key")
                if not isinstance(key, str):
                    return self._json(400, {"error": "bad request"})
                tracker.remove_ship_target(key)
                return self._json(200, {"ok": True})
            if self.path == "/target/clear":
                tracker.clear_target()
                return self._json(200, {"ok": True})
            return self._json(404, {"error": "not found"})
    return H


def main():
    ap = argparse.ArgumentParser(
        prog="ed-eng-live.py",
        description="Live engineering tracker for Elite Dangerous, on foot and ships. Watches the "
                    "journal folder and serves a page that updates as you play.",
        epilog="Then open http://HOST:PORT (http://127.0.0.1:8765 by default). Settings, targets "
               "and ship builds are kept in %s." % CONFIG_DIR)
    ap.add_argument("--logs", default=None, metavar="DIR", help="journal folder, remembered for next time (default: the one chosen last time)")
    ap.add_argument("--plan", default=None, metavar="FILE", help="on-foot plan file (onfoot_plan.json format) to load, reloaded when it changes (default: none; load a target on the page)")
    ap.add_argument("--state", default=STATE_FILE, metavar="FILE", help="where hand ticks are saved (default %(default)s)")
    ap.add_argument("--host", default="127.0.0.1", help="address to serve on (default %(default)s: this computer only)")
    ap.add_argument("--port", type=int, default=8765, help="port to serve on (default %(default)s)")
    ap.add_argument("--once", action="store_true", help="print a text summary of the on-foot target and exit; needs a journal folder chosen before, or --logs")
    a = ap.parse_args()
    new_cfg, old_cfg = os.path.expanduser(CONFIG_DIR), os.path.expanduser(OLD_CONFIG_DIR)
    if not os.path.isdir(new_cfg) and os.path.isdir(old_cfg):
        import shutil
        shutil.copytree(old_cfg, new_cfg)     # carry over ticks, import and plan
    t = Tracker(None, os.path.expanduser(a.plan) if a.plan else None, os.path.expanduser(a.state))
    logs = a.logs or t.saved_logs()
    if logs:
        try:
            logs = t.set_logs(logs, remember=bool(a.logs))
        except ValueError as ex:
            if a.once or a.logs:
                sys.exit(str(ex))
            print("Saved journal folder unusable (%s); choose one on the page." % ex, file=sys.stderr)
            logs = None
    if not logs:
        if a.once:
            sys.exit("No journal folder yet: pass --logs DIR, or choose one on the page first.")
        t.scan()
    if a.once:
        st = t.state()
        short = [r for r in st["rows"] if r["need"] > r["have"]]
        print("Short (%d materials):" % len(short))
        for r in sorted(short, key=lambda r: r["have"] - r["need"]):
            print("  %-36s %-9s have %4d  need %4d  short %4d" % (r["material"], r["kind"], r["have"], r["need"], r["need"] - r["have"]))
        print("Spare:")
        for r in sorted(st["spare"], key=lambda r: -r["spare"]):
            print("  %-36s %-9s spare %4d" % (r["material"], r["kind"], r["spare"]))
        print("Jobs left: %d of %d" % (sum(not j["done"] for j in st["jobs"]), len(st["jobs"])))
        for w in st["warnings"]:
            print("! " + w)
        return

    def poll():
        while True:
            time.sleep(POLL_SECONDS)
            try:
                t.scan()
            except Exception as ex:  # keep the watcher alive
                print("scan error:", ex, file=sys.stderr)
    threading.Thread(target=poll, daemon=True).start()
    srv = ThreadingHTTPServer((a.host, a.port), make_handler(t))
    srv.daemon_threads = True
    print("ed-eng-live: http://%s:%d  (%s; Ctrl-C to stop)" % (
        a.host, a.port, "watching " + logs if logs else "choose your journal folder on the page"))
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
