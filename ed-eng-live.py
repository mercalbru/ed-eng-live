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

  ed-eng-live.py [--logs DIR] [--plan FILE] [--port 8765] [--host 127.0.0.1] [--once] [--version]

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
    "ShipLocker", "Backpack", "BackpackChange",
)
#: On-foot inventory categories and the kind each holds.
INV_KINDS = {"Items": "goods", "Components": "component", "Data": "data", "Consumables": "consumable"}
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
    "c-q{3Ym?hJlI>q%_{-gmup>-7BzeBMUbc7aX<wJe-FqiCDp(S$#9MkTDcP>x@PEGv@CA?nk$@=e&W+xk?jprJ2Z_uCka+#qi*&KL"
    "fAN?9dhtEYi)_1j@s}5j@Yk>3ym=kJc==+zT^v@acpt~{Yw_=g#U@$9lNTR0`@1jcF3IvVzq`%;Oyj%DRZ<jOe71kyiQi<&!}<V!"
    "&&7)ue~Dkd$di4xd4yMQ;c+GD?P0%-ZnAW>c=ajCHv4pwZ02e7_f58!6b_sHi@$6RtJSZUf(GsLxJvg)wn`Vbhx{R#r?>NDvjJ9L"
    "v(2;01~?eGd}z7UlA=mfRLL?BAvk?7oIWl>^+9noD2~QuC=G_AL2xv#LTPXujTlGcI*<l&`3iCR3K_vyNIdKFcy~zhMV4%CZm%x3"
    "+hSiUMy2vlKu|Dh<b6w}78Kp&@F2QfW)J)5D$l;BQ6<>Gh~N~%aEb|a8ba`jA$G-(5fwvmilI2ggt{@Ic*Rh=V(5s9VK~JQoMJ))"
    "3t@Q0FuP*dh>GDj#l$$p1cy3~R}8l+hL5Kh>I%Np8GPvo!Iu&o4Ths}5lmwe_juew7iY8oa@cG@_}!<c4<D>CCjDu)mz$Q)^%{Cs"
    "(044N+idd`-R_h7Y?T$px}i9wP@Gai!yKiPK9B34yHB#a+ZMn|N!1FqXyxZF&9gP=Iax)&r^#-+8CDI$sfOTG6B_6!$I*y!G_Heb"
    "c+?Pg)DR!1hL|g`FlS(4BLo&ka5NZ>MrdGR6i0*NXoR{lV>lWFM<dj27{}3waWq2R#=zn-$sf00lKGQ${4>v;qaP_G5>ldnxlDF{"
    "iO9bi!21o&<u=c^qHXw`Z?_MlP<gxAXRjK$QIA<{Wag+H?(|$fg6DFAqrq@ALOqvL91V)25$d^|;b;&XjZn|!97iL@(Fpb2Ns#jp"
    "jPu;!oyX+X6PNQ$oX#^D!FeVGM}y&LggVcJ;%HDDjZo*AFdPknqY>&n6ON-1<7k9B&(vk2Q>TeeM=;ST!O>ti8lfgSr8pWCM<dik"
    "rwm7f;An)J=#=AV#5fwECOUJO=*(%Nvk^>mMsPG3jz*}7&M1xs#nA{g(HX<hAUGPKCOYFd8ZnMWsENLzg!FiPI;{5DRleP%m)p%g"
    "->&X{gHba;LB7YD##*oD&Ma0dCi<AIcj-Q=09K~4H*jMJZhxek?NO|R03070BlvvEWQNU_MzS(e47wB%N!hP(%))EYo1JehQi|aA"
    "B`xNM^eA4X2qdQv%kpM~w=5Q>BZ6Xd6{aH|X6-SG)AbS7&SN~YZ^Sy-*SJ~6`k$Vn4<90LhNjMGpCN=~u>>PoS^KLRMN4<Jk>bOT"
    "2J@pRewWAaBd<*hPi_wB>UO@}?yM_M9t!8W6Cos$QcS1>iOMjj7g$t^M5P$iODrlwq7n@16&95vQDY41H4>FLt%*3Si3C^^AxKn)"
    "LB(1Vp-5DULB(1VVMtVhLB(1V;YidNgNn5#>a-^6uqGN{O_U%}83q+=O_U;0DFzj5O_U)~2?iBwO_U>1V+<<RnwZm?n8TV_fHg6K"
    "L}eIMtTi!;M5P#1tTi!)L?swhtTi!?M2#`1SZm@=YvK-T;sMsg2@;iIP_fp;DH4@pP_fp;84{IXP_fp;ITAI-pkl3Q;<ToT!<r@m"
    ")-)kVRE9ytTGNCgQ7Hx$YfTe|L?swhtTjzI5;ex4Vy$WFw5F-Unx+BPG$lw>hC#(z)084nDFzj5O;d(MB^Xq!HBC7ZHO8P~t!d`8"
    "rkTT<W&zeTBS=(+LB(3rj3QAf1{G^fGloPZ7*wn^%{US@#-Jjt$-K|$A%jgo&(>^H?o2k-B20jWVs>)9^X<l(5!tADH%m%HN<d_K"
    "iFsF3zw``I`U_O)DGrb#055TXcy&{ky6Lg%X1LN5MCq?krRO-n7y)>V1H`MFyVT8(RreH6X6hm{J(3J@1sXCOXozp1F@`p+^p}F_"
    "TukR#Bi-B<Z4?TXm~D<z0|{cqP^>P3S<xU?6vgT?m=z0RMNq7+f?4q(Rxygzbto%>b1#N)FH}oLC=QS!055TXp8iZ-{!GX4XG(%t"
    "F%+v{f2K5u6-BWM_Gik1SP>MfV1K4Oh*gYY73|Lp=UxQiUZ}1T;W)q;0eFoA^z>)$@@GDVKXVeqilJBq`!lCOtSE|Aus?Ga#EPI;"
    "1^YASL9AjFt6+bgdRqI`W$n{3tbIy?STPi<U~8Y!AXXH`D%jemEQl3Bu?n{KDGy>5qgaJnJ9Q2A=<r~V`VRJ}bFe3pU|;iOQ#=eD"
    ";PbFYjQ3<ZtrmsT1_>m`aO5tIB1Z$sQ5?C;qsXy9as)^2>L_wNkX(!-cYO>wg7ZLz@IcgfkWw5VMF3vn0KHwFI$fTQ<?@sSl4Ce>"
    "N4Y$uf#fKT+)*x1Ss*!rBX^X`Qyxez#*sV9<r&Tc3Bm(WLq^JRfH4B_8VBg@^4#h2d@PseB#<1#kvq!eISnL7apaD2dCmgK5gfUr"
    "T%PklaxsqFQ7%9Ac8ICdA*N$F#FPY*V>oh0ImDC(lA}0sM>)il1(G8;az{DDln0WFapaD12<94ivf+Uz^Bs6H=fD$=vnY0Q<ZK;w"
    "?hvESRt!!LB#0J6(YgqyMT2Nj6s^l}S}cebLD9Mjr^SP4#VA_W!L$g@#~8xLP(w>baex#7c!>k_bZY8yYC4KjQxZgrp=gCWHKjqc"
    "D2i6NQ&Sd1i=b$QJ2mA&v|<#kaHnQCA0r4KLk%7o#{tF&z-t_!r&Dv6Q}a=rnv)<}3`Hy4sW}azMNzcEotm>CS_DNa+^IPaq7|cP"
    "g*)}s)8wZvlb?=a@>3E-i=k+RoBWgp(V{3?;U+(2L9_^pR=CMec@V7_MJw3kokxNa$2pt?c_b+NR|B};sfK}6T&EhEnVB|?++M-I"
    "QaEyaaC8bsmuK!t(cX#Wif9ub;=_mG_*@*phx+iLI6jw0@L@iD2#(Ly5q!80pBTsII-C!|*)wt4Ga1L83Gv~>aD0xiXF`4WP#m8l"
    "?3pkhJ_N_-2zw^nhfj>-bA&xpoIO*gJ=1aQnGzp949DjPd#2Qf55@60!k#Jf;X`nIj<9FSefY#UK1bLy!`U-)+A|x+o*D7s!*G0#"
    "uxCbn_)r|5BkY+mA3g-f=Lmad+=ow$;}dSr6X!G!951*%<Zv5bwp$KtC|lkm=6c>I`}s1u$kXHrH|;fXPWRa9F&w>%qv+9KdK5?R"
    "@+f*Nm>$8=yE=*<52hF6=v^O0?@jDO564Kkq*CW#AV33rlRABqj^&$_1k+<UdPn&trNQ(lj^0teNm(#Gf}?koZ&DsiFUHY3$~Sp{"
    "YjCG)@UdKjlVExbNAD=t;53*X#nC&;H8=~VM{x9xat+Rd>BTsDN4dr{z%`~$*O-pw8dDNXkKyPY<r-5OOpoH|9pxHR7EF)e=pE%6"
    "Qyxq&#?d>*HKvHcj<~MDem)Rlj8lrh(IMV+7>dqC7#-?Ohob0QhS6c(bO?&hRTv%aO(#atxelU3JxrOpOqm{S%9ME1VJJFbrc9|f"
    "9g3n8X3CU#(;+B2VWv#EH=P(oC(M+&hbeQHDf6REnG<h13`Hl*lsWaLLs4|XOqnxpIs`>0%#=CzrW2#+gqiZx!<45kQ=T4e%2VP^"
    "hoR_%nevo+)1fFjVWvD~-gF3xPM9fAxi_5{MJLFVXU_i4-#1U+(xOOL(5Fw6e7;o46sX=#`5lJN8z-GBabVv*S!bJM@Px7jf>}ov"
    "iXaUkNL>W!cm#O}LGB{R$0IlmAvkproQ_418m};dnKrnV?_IhP7pM&^HY*;TBgaxy)W|Y2h`kux-9l+LkDf$6=UK6a=ko|diFzr8"
    "Vz^xTDaCM8-VlSko21x#(zwW8{hlV@Q<O%SmqrMN%9Wo+xEF&M!{FMB0YSP7akvTzb`^qj6@qgWGJ>m^*3u17Vi+zLeoCQU3@C=d"
    "r6&X8#bD4`$??ugn3qNfhKirF67Izy#xU@6R*H01>Tp&X?5q^&tQ6<0bOdLm#7ij*!^O{8DfMDNF$^v}84xc9gU(8icUH>0G(s>`"
    "{G63?F9tD&fuFN7q_Z-Iv$9}kWk_dbIA>)eI4dJwN?{l-e$L9M7Xyl6aOuf_crh4sR(8CzGUlZbf}!H)tc-gxh%pTOoRuS;l{=i3"
    "2RkcAIxELHD<8pGIq^~o!*KC)R!+SbPz-}hPX@$`!JxD9<DHc=FO3ik6+dU?+>1esVc_Si6Qr|F9L_okcGd~fStmGWos8hD6XK;5"
    "hT-DptP|?RfMOV2dNLqh3<jNba=f!nn3qNfhKirFPPi9?7{kENS*J*6ojRO#8tkl7q_a+O&N>~zS*OHHDGbBK&snF`ivh(jxb$Q|"
    "yci5R>-2bMoiZ<t5DXPRXPt5{1~G<#pR>-8&N_2A>nzw=XGmwA;hc3gg0s$umr@vpi=VU3s22l@VQ}fmfOs(&bk^DN&N^dW8X*`e"
    "e$G1MUJPOk121Qd?X#Sh>1uV6Y@Y0sob!9^ET@na31KD%#D@VxF}Uz!Kz$fc6oX4Y2F!;6K{2@UW59hF#3%;WUJMA%5{b(aNw6gn"
    ";=_QU82DKtp*{>Kih-Xc66V8zpcwdBBH=y^ViW^EOQbkUq%KRO!Insg4+Dl`;Ae@H`Y@m<27Z=EnGXYkV&G?ql>0D<Q4IVnk>M<n"
    "xh#<dTOuPq3>b=mpCvNt!+@d~_*o)jJ`4zofuAKZ?!zEPG4QiQ(`vo#{0T%|Zr8iRUYwD>Pd1ArUudUTB<`+3^;uNOi)w);7O|7X"
    "+r{@}Gf#b4)Suy4plXA=ypjidB{vMD4!bnJ%nw<SzAcJOA2?yEL3}@#-$$*09<EQx8LH%d(STDQ1{B4>FB)*>!+@X|_(cQGeHg?j"
    "27b|Cg7bih%L69C9xx$33>b=mpCwMH4+Dx~;Ae>w=EH!X82DM@g!?dvQ4IVnaf-9Vsml_l!In5BJ`5O&fuAK#sSg8+V&G?qQ|7~f"
    "pcwdB;*|R^h*1puEOCaj#F@(yXTg>@BR&imih-Xc&ZrLqielhri8JQIfS?%oS>lZQFo;nMyeyHxu(8MB-2uATS+XfV|B_~#hb^4U"
    "uucU#TWT@iIa7<Z+&bT`Nsd0ldCtjWYU0R)ImRfC*T-`t0eU1ZJ(6+tNO&;E7{ze}J<<R@QkNd-xO${Km}89MID#HofF7Akk8E5$"
    "G9Jt^MsXZLk32w++@(i8t{yoL<`|<m9<N8|B?Z)RGXO<iQZVaZ1;C8cMW44n(tNi{^f;$>wdT8>dzY7x5`7k8jJWoS>Ee3=H}&xT"
    "`99AUk%I`qDu7{lT%Z*|vA7h2dx^$nSX`9euh6(0iyLEbud%q)ZQ#^l;55X*Dc-=TC$OJ^Q-W0h!|*^GIHg!zRQb^cP8k-LU~tg}"
    "PB|7g#^9n2+)&*2@D4XNSt7<JLK?C$V?$%6aapxa;789{Nz4%qSV%Nr_-Md9f&HQZBUlBXc%Y*JqgY&u!9_;{#;~{qgNu#^jAL<Q"
    "3@$nvaL;HEqx|kVFdFc{XyDB%EE;fkG~kYCz(b+|$43KSV83X<3046N!vh@+IK|>p3@$nvaE8St7+iET;2et^V{p;YVB$9LiNnAr"
    "AqGCd8~DT%*w4Tx1gijs;ej^r3B}@43@+NhCk%^AFt}&~pKvU0jKM`4_|$FSQ-^_1LkxV1H}I(^u%CfX3046N!vk&LQ;Nl<7+kc0"
    "PZ<`MU~tg}KIK^47=w#8@R{4dXAT3Og&6n@Z{RaeU_S$&5v&3jh6mcfXB3M|F}P?0pD`>h!Qi3|e8#c3F$NcF;KY=GzTP~-z3tZI"
    "^WK>P{<_Q$1*|$OjDRr)u)AvtfqK1JmWv-hr#TEi*5Z$7kP5++ogr9UAj?iMfD{3Ei3DUAK!O0gLIQFOV2l8~#sSh{`=!J7Oa1Ma"
    "4%;t9*e@N)eks9}ogr8t?UzyvAVmNo?UynPAVB~k?U!;4V2l7n+AlhNOk9ata(w!jc&Cp;Sp_AG2pe{GHtg)o-`N?#05Sw1(!&_V"
    "08#`X(!&_T01^Zs(!&_X0LBPFq=#`&4~tQ@9GH?NJkZ0uS%rBRANDXl>|xyB!+1=4fS;Z|e0ckqt<sC_wip5b(^K@}LnI|eQsiK("
    "$_YjV3_$_u^PFM;DFP7b^PFJ-2?7x5^PFP<V+0`5=O@EvJQ+5liN6_72nLWL0Fg#Bp%_4l07M$igkb;)0uX656OI9l5r9aenGPGx"
    "bl7O7{ze0rsbK)`-sQ>nZ2$b*ZlA4TW7|RoNIx272&@D}jikXqI3*Z;Fa!~#O;0HXkRkw)Ha%q+K!N~7+VqrT0AmCo(xzv_Ha#1*"
    ">6yPx&j<#PApns^Gou(liU33!&5U6H2?7vlG&7C?j1ho1qoJmp;CqmqFY@fWJumoBESx#In;iZvR_H$LqbniJ2p<o@|Mner_%2~}"
    "?I4q_Kb7cTZZCiPR}&$E)dxfA<HA!PBtRbwr;m#ueNe1EC`uofp8B8x`k**{Tn6cbVf8^!`ndAc2Mf>#!Rg~FNFN-lj~JzoYfpXf"
    "0DZ(beO!m=gSz7>b;VN}9#5%PJf+TfN{@}FlwkG2Q2OwUr<4TfgW>cM6i+F|>Vu;6;TcaU4bTV0=_4qfQijzBLFvOYo>CT|4}#N2"
    "P&}m^tB)9^56^f?d4N7*oIZl$DSFO?x@ITn@pC5Bd(I@3RZvEkGI!&{T#XM4Z+w_n<HMYd4?DK;VFarWhSG;;<HJaRJ{V3PL5&Zi"
    "Sbb2GK0F&AMg#Ogary{qd>F&(gP`=`+4wLPpbvu6M^NL#I94AqN*|t$590y)h;jM|YJ9k7;}fI8eBg8<<$;ZlH><G5hr1ge?rMB^"
    "c;myp8XxX#eE6}A4<}fCFqA$#8y`*r^uciY2x@#d#p;8i^x@g~a2lWwiql6><HH$N9|WZj&&G$d0DTagK7tw_&awK4QTp&~d^iu#"
    "M~u@)P~$Uk$J2=`o=(E!>BK9ZPMq;{a%?=E5Uf5JN*|u_bV363!EpKril-Bb)dxlC!!w>vXn;N_P9H(>bi%OuASiu!#?uK4&<DZk"
    "BPgCuI94AqN*|u_bixDl5##g`6i=t_csg~((`k4-oqEO7sWYBVkBz5Og4G8@>BBRgPDy}17)~ES@pMYD`k*L%c*fHy4bTV0=_4qf"
    "P8n7o1f>tpcsgYP`XD%c1jW-S$Lb?S>BBRgPI-VnVw^sL;_1vQpv{~CZFX!xn;Dkaxd|!H@5OpyIFP@)<POENTy<BTNiU@-EAMV@"
    "uk5TzfEpQ&UQisI(EvgeM<^%|%~${-f+G|Z31&QiP>drK;)=|4CECaAAq8vPZS%eDKD7C&a9)Qd#6*=G6EZ;~GYs+t9+{$%DF*ox"
    "kIc}>1cQ8qN9Jhc7=wI`MkWXgBMu8AK^8^`8ku2`@fJoX8ku5{@fJoH8kt~_@fJon8ac)w<1LILEQ~rVj0Ra4C1_-ZLB?AcrD$Y|"
    "LB?AcWoTrALB?Ac<!Iy>gN(N@^imS$TC~BAUrNHfmy(3C3YyJh4B?K<;f^fG9T`C*GYm4`9T`O<Qw%cR9T`I-6AUum9T`U>#~5V1"
    "J91BVj8TRkIJwSvpgVfA3Ufz}a7XTNM;_#koS=~z1{v>;oT8B_1{v>;oS~5k1{v>;oTHIr3^LvwCkP9hI4o=uWMLD6MrIgfyoF6D"
    "8ku5{@fJ2=Xk>yx##`8gqmg3_GTy?b2n(A!ENmKNVN-%eW*B6=g-t0MnPQOf7B*#QWP(A)TiBGNkz))p-oj=G3!6DCY!+l;GlE8D"
    "7-YPK%_tg~Vvz9`He+aHf<eYx*o>o*V+=Cd!kib#FvkTl40(Y}JTc^X4Sm$hZJuw7Y`giKZ?_MlaCy7gXRjK$5tf?m@XRZ?mp9Mu"
    "5BqIy%|q`N&OCH^vY{f($iZ=tW{-;}3G;E94pPKVF$}}$!c#HSj|0VUxb)<}{5TK{hbvDG+>ZmwKCb;Z5UisRhog{iM<KqBLOe-?"
    "I0_+tieVT|o{mDO9|wxz;OQuY`Efwiji;j!?#Cg<aPV{#iggs~a1<KuDAd<cs3(aKN1?<|F$}}W(@`k(<ABnOr=w8j$AMrtcsdH@"
    "ejH*92Tw;q&uehk3<5uXUW0qjYlN~2N~CgzjVjC$RakgbVZKp?d6Ec;DvbCk2F1xUsxa!ufnqp#Mis{VI1mg6&#1z<ABPyj!859G"
    "&!`fk{5NoVhV#Iv;>{{7s&H&n;f|=n!=noKjVit*LZS*Meu`ljPM%SPQ$G$A!@)DEaOTH>U^sY270&%Q#25~qQDuU4l!?PpCgF}U"
    "@pY7mCy5Y8nGiq4FbpS8N10GR4iv+|(@`eOj|0JQ@N|?3_u~*_ICwhB6zeEchoelx9cAk4C{s@oA&xR7eu`ljPM(f3rG6YJhJ&Z0"
    "Oqm}Cg5lulC{ymoA;xg<bd(v^QDzQDnT0#b%-2z7o+LsXWk&oI!!VpY9c4!SI8Y1+Pe++CKMn-L!P8M@+>b+y;o#>e6VnXcZMrG8"
    "d10NHbMFtSB$)6B3XdW1E>L(Bg+~#1mnb}j!XpU0D-<3_;l&8NYYZN7*b5o97vgI#grM*k0uN;`gre{$0uN;`grV>V0uN;`gro3c"
    "1Rly>sKZ|9u)R=Ud!Yn{#}IfZd!ZDCM-g}^d!Y=4M-X@@d!ZbK7bEac_QD+Y!iMdI`PvI3C_IM1L)i<XC_IY5L)i;sC_I9|L)i=C"
    "D7+Yfhq4#$uopgTFWlE&I6>ht1Rly>I7Q)61Rly>I78tP1Rly>I7i{d2t1U%OdR$y8Mc>+uf0qN3XdW1Q1&vRC_IY5L)puOq3{R-"
    "4`nYCj>3x(cqn_BI_zaSY%fz^dzlgx9z)=v>}5((cocz$vX?1C;SmHL%3h`%g%>06Q1&u&*vo9#US_`bG9xHFhQLGF%Z#G%C;|^<"
    "FEfV1BM3Z{z05cYFGk>D>}6`oPuv{R)z@V6WKB>!?4213AtMq(s`c5#usnN8T;Rk3PH^DN1WsMx)B#R$;4>3AbAdAlIKzP(m&H%H"
    "3!OXAIS!o~YklHEpE%GbIP{6J+NUn`sRMnA)I2d({LBSEbHLA#{>Du;|0bU4@SnDe!z#(;c8ZJS`D$AxX=~v5((LH(yPHJbCwuu@"
    "9gn|${YJ-ozk}T&%jDtVV{+KcmvF4r*KG5wKpy6+7V@<M`9Xmc0-{<%A2ohG>7!n+()m8$ZnF8M_;s4E)1)}$X^%iUHxsyN3AC~z"
    "U09zBF=^m^n(S}0%~Pv{L!PJm9+hR`R)&xj31I^Y0TOY)8WOmEFPo3WqY~$&GBIqD5~osK93CH^!31q_Kihp@nghR5F;Y_Wd6jI^"
    "eUd*%-_m6^hdY<wC!5E_$R;-4{X8C{@&Gn}Uc^I7cQ<*Oo?cbdQ&mB<0`)cRTa}3uLD6}qOkv?E%y1N96ovO86sRfIz~{v}`Mk|G"
    "`>XUJ-ON*)m#Z^+7AKctqDoFn;KkP$0-sr2Ti*c49UA~GDV)+Udi(yEp_K(9abFQ|WL>&iTvVqi3MQ}nW1&NFZ&rdj7?OgbN|Fhk"
    "c%U;3`h^cV^+2Z>^h+Of=7CNy=vO}I+ygzvpkI5SqnbA6YDm~P@tUEVwopc4p_-wZHil|LMpG5_R8<hIKz+HIHs)&D*s)C;o8c(L"
    "C<;MMn{$i1PpdMt#oaVy1$0AuB0s&IC!5VcbE4*EEX~QMWCOeV3+Tj`vP|#<56>|07k=;*4^J`hmwxaJ4^J@gSAOsu4<BRTuf5>?"
    "PFDzY1J~&aMz5F{y<)XJEL>jkQ2cQFg?iBN@5xhY*U`l29~L4EN8}=m2*nejI3kx}L>Qh3!4bI%Bf{}SVjPj{AR?&F*~HZqnvB!q"
    "n4mjnp^U;h8xvILY=Y_qjixH<sj47af%<ZF&L*zT+2q*H*<^;J5Thsrb<U>7h9J+@sjDG)LbL;a&0x#p?@68~n}K$6YHR~692knj"
    "g+B+1=Ri>$F8w($JO_f}aOKZ|<2l4A4%faMW~RFMBi+=!wogyw?jk9&c|ZUE(^(bQn`HtCutg*U4swWxINZHme3x=UID9^=iWKw!"
    "7cjV3@Ig&@szIp<CobvXijL;rH&2`GkIn7!uwTHxCGy=j;tBp$+-0#9yH2Dc{+1s0d9s3wP0Unik4oM576s^h?LkB9!Mj*YVzfdq"
    "G;Y+~RQYXmBXd+P9;}}w1N#4#tk*aNsK{mgL;0aEcE2(KzA?2ApT4|xwGO)<iL-T3+~DmdSv?nK0t8Edp$J@f6QEcE6h+|Dn*hTS"
    "ASeP?-UK+7K#U@A?MDCxs|ErWX|n#9!0+#FvY!x#Z`a9crNA%Km2<C(kP%5C%7n<xiwZLyz<igj?~~Pdpzmr>hAXI?hxP>ilGdBK"
    "qQQbs$N-0G0t#L58%M#vmY{^WYxq;T$PQ~8sAW6LP)P|xRPlJIRUH$K&@UeK8mC}N-3pdNC>y3_$<&a3DMjdaG|+c7C_=qx&?}sF"
    "S?t#C`-2_QviD?2x!p6LjLIDgv(#-I8y4rt2rhqramb6kEgByX@j-lVDK0=WA864j+V8a<5r)F$^L|^@y`gBB&@^@uvb7R6ChuIz"
    "sOw=$oY=NN9gJO?dQ3Rh2Kq7VfQVs3Iwupf&hg+kNTrhrTInN#S6ZhGtMy)JJ0L>akkTnfD;<q}jnp~iXq}ITU8$U*4ZRy>4=d-c"
    "v_XwCyv9d^E)`COBfKrR@7$5K?C6^dOon5rHH_}uq09_h7j`g=S|eyMY-w0zID%S(=gu8G2bD}X!@}Od!4LUix7St_;|VlhTd7Pi"
    "^^I4-4YI<AL%2P92jf;XPBAs!3t&5U;2x}SiqbL~_8O^Vic&Hf7OP`Z7rdwAZn)gJ`@@4OHg&@LDjp5B(l8^&X|=o0ATixMrm!dA"
    "KHJz=uFjp~*K$hjdcNIk*Uym@5jD~yDZZbkF`n^#93{o(Jjry2fkR57rkTFEa}-)C>Ecjin-nNvi7}Lxd^l-6IbSy3YKlE61=$ki"
    "K3YOi3b!TP;^>KE{m#T|ar7I*9w6fh5C*LnSB1{q8_+V*F~sV`!@rormf4v8#h8zdP@InNFUGvp6njz%@-N1Hw1lD*?qALoqCT!Q"
    "v_jOht#IPGOfQg&Ynh&z8bQ^P;ouOhmTb3W9)2Ejd?isIE)>HhH1=?h*ux!u&c}>BocZVo#p#IH!<o05Voypzv4?XXEukod$DRq!"
    "#U>6Hn~dRN6Y9f-Vz`95*u=xdCJu9+jOk(%=A$DNrz2c!!o1ZKdr}H=u?hFl5{go=i@_2@<1T>BX1lQ^6z9%kEz9q_Bl4+n+P=cF"
    "r4i@One!gly9&&Z>ZrhM$-}vO4yp_GwFDzBE%x(P?t#8dji#w_U5%rly{pj}3hhqju01igoB1|hL{@C>szY>1uiceMsiP8mc`<h$"
    "!d8c->33bLV}Mm^>?RWWYQ%zFxwXiMLyO&v+uV8VqD_g6xRf{oR;k0-w9M&tb$Be6TkE{~gFAY`PK!r*-HfG-u_<OYxVETy6mU~u"
    "Vh6TG(4&A$1ByxP)O6qLALh=(h@Gl7#nrB=@yJ&mx+cu6>yeQwWt(DNN7=pD@ZgR_PF<VgUsu=T0>7()-KriJxY0C2Y5ML9YzOg0"
    "hs&z6hYY%Tg2pS0(n)M+%0C@e`>fyLySo(!@jR+D*6!}nb$NeQ9$6U}rm!sxJfWqOS92>aMVGwZJ>W^8{w#7ZF-)hcOl%?D#^9Y("
    "1@CHLG6-x7>EXbo;Txya`?~Lkx3#+`H>_&HDH_;W>lOycS~pFq8)_Y|gd1$No2Jzb)jlS2Rqv*zrLX>8tX(4}_Xc%sYFZ4s9uc@w"
    "wP`_=LDgvBYpkYC)9Zarcl*NYxpSs_Ska~lc7vkF!!7lUoAH}ErUIs3Gk)<K!%qFFb8f_k#L(P`@zBGmDWiRpJuYEsZM{j=l&5`I"
    "I#b8rAk7Bn9$Gf0PEFVTT7Y|-hQ~lB1L$G{;t?e;>)*+MdN2r40gA@NUH=n@7A8S8Fmc!a1XK7>bWHsRmK>>g>cJpH1t=O*cl}Qt"
    "T9^jaz|>v;Q%vDQ(J}QOSaPJ|sRx4)6<}!0UdM)W2|vLcNptR~Z8&A_(JKcM3Mq!uM$4980LN(HyASJ~STN^D;C8u%*3U_!-{HEs"
    "y}E*Z!!X++x9N_f4iFltQeDIdu3`+GZgZa-Uo#{~B_Tw7bwcSIlTJYH*X?%ojabJ6d-tBRQcm=3yIQ5saF6#6Heeb#1Zk&F$xJ9*"
    "IdM#;7UkUC9`0`s`2(!m-hIl7Rcf{3{n~w>-r@cgoTvPd%;iGx-72XrI|s={wn|OJW@uv848pj~zE;fGYYVf%?GTzdS>`V*b26?g"
    "7QnGhC2#NZixphUcnmnmNaQl43;5aIOn?lQ++GjCMQ?OYokc$eeW2_O1BR`2b4tfY2k`O0ZtPhM878Z9q*<}PT;`8(qRMh%53~C<"
    ";!;BpC5}X2%2Sl=K?HI=NILeU&nSGp)_i<}S|B0ss7Cyw+R3RkO6xb1?+@!_b9em{&K{ZXv!Rr!C#6>8fUZz+*2KlV6@NI;5?q`c"
    "6}qYg!^lcr>5zU&vvQ6@)S~U?*KD2d+)+l#i!_0-UT6N4JofK9n8nO~>Gasln)|0cDROV6#VBgm!Aj%7O7mtGs5BBAmP=e6*7pxt"
    "o>o37(}}hoMegicRZ?U=vFBuf-*3|8$yMWk-=^u4?EVgOnE2|z+_<~>wDUECjEGmQ7$Q*ajKeMh=xPZ<N7V}<{m#}^e%L&XL_&DQ"
    "tM`EEt`6>99WZPwimfN3FOYRe!Cmw1E`_n=B9a5Sa?7lti6X?ya)+iG-Q19-OJg6??T>A9=Pk`He6;0;fTIl8qxmMTMv{!te3O9Y"
    "JCs>yOT@jE7Ne*IH{XN@E6tl(pwcLzwyR;@&gUr{RFl9~d;75giSy3AQdp!&>zO;H1W%&Bw>xoOlaAxS{5TlHAc9O2263zmBXrmU"
    "P<|_u%x~e)wfW$R1O%xvUtcjQbJv5sJOUJTg#kK7fT95bDwJ8MuNhAfu$WkHTYuu-){n3!?p<#&N;|<ZlJeks^JW%UZ@BduGsjYi"
    "nb&#^Ix}q9oH0|*_)C(l9uL-~hxwy(yeuR{?+(2cGBaixM(B9`HbDin^->1_849q!SpxwJ6M1Q#C1OHS9B3QaX?TP;<_aQgjPS++"
    "!dob_P&eV;N{dm{f@2Hg!AkRH7N|7m3M`+nGPDBAc<<|s$8Y+Bow|eab(`-#Kd<bon)f^B#Iul*F1C@B)AKV<JmCA0X1{Yz@;dOT"
    "2Y#<xwck0XQ62CeVTQY$nU4`>ctDs5Wftl&+*@feidt}(;XGJr-pm4(HZkRSZdS?Dr)>^bdDzcD{^@SZ)Ae>Qh^*kM<1`XN?NfXc"
    ")5Mj+!+t>VXhgnNL=2PQZ@+f(OnR3?yNUo9{aia!8O?<dZ~qw1_yC`Yfsb{ye~-)DkBeNNY~JKDo0v8{4C@A`7<Jo$Qy+%C4|aXv"
    "l+nR==wRx=w;$n+A%LijcQuolgNf!fXw&c`Q@ag+gD?#Tp|u|&vz^q04BJB-gm7$bFvi-D;67D^tDhT;wN?Zu!AG+)c{NlimK+g2"
    "m{EcYW)>=QKPrQMY}&*#s2QAEE<HjSr4+9XoGLCoA{nK~NEU{V4`h@f1DT&$T!q9j$~@wjpT}H<gfY|Bt6@GkGS?najB@T#Ke)=d"
    "#s{&fX=$92=N{f+oBk}^=em@MZHuE!V?+7-_}0r=tOTx|1m0ByCKCh!>m?~x0yj<qRSgj1(HDne-%NfUGg7$T{P_&Gat;PdpkP?x"
    "yh@=H4>v9}>zYR$Cse}igN3PSF+-o!n1iSRPPL*uyv4++aE};<-Gwj@cNv#K<u8!a!uyL4gKMnAn9fA7Re~XE7VhSCxDF`wsDn`n"
    "R8>HkM-_MwxI)&z%rqlXCrR$!LF_7A?Z)FHenFuWXseBxX?1zSrPPXRD-Y1|Sl?L9_>~Kpa}%M7ozN|OwQwq@z_XD8?aDEXk!;Gb"
    "H*q%Y-1umxHl4`~r=0;h1)h#YJrx-^;lrn@OwmjwV>v<ySyv?X)69w3)T$v~E^Z{_o*YE_xTz~J?Bhm0J3JqklN0XkSU!}l13Zho"
    "F^#UiL5jM$y<>Q0C;f?-+iB?h4enZnzS8hy%gi(kAFeq=d-b?;Hkjy&qtwggO>7E0n_-Wq%-e`Ov~v|;L#AxOPz>@=&y{xwqJ9Q#"
    ";DVSe^s?tSrVSOJ;9mB(tJU`TJ<R(c_fsTG%w7)=97)NM5RII6dSlwZfa4e=IbI*lk@)M8xb;Xz)g$4d9AhNM<Ml}W^+?@%q@(JQ"
    "@=%U3lH>7uWd3?&ZauP5^~iWA#~8`+cs+7|J#x1m`KWs2Jd|UM<aneWfn>4Fc7mkN^fp_hzh|3;Y`K+ZKk8@2YP&DQC-d!kx80;d"
    "<Uit<ME(<(|NO_x7oyeOZL{jFcmn^O=5Sj#JkWo-hLZ?jjleU!fWHoV@u&FX^~=})@v8(BL<HzBQ3|m>LJ(lD<Iawbmi*n@9EuBf"
    "Y30cxRnNSi-z#UF2vxK?E&nP-mH(~Rs=#9oyiXb2)sbsU$B#th4#Y31*eClv9SyOQr?u#mjD|;J3|>42o-lj8beCJ$*e}-Ie^Af<"
    "hG&snzx%;%@J#+g<v*-r@Rfb*Mqhr=_{pe--xlLMhTq3Kwc+;>Pi^=Xou16_EqJ3DzHTws>mAHL-hCAixnU*s<tp3lh64Ts{^9VC"
    "{NIlK3!eZp*X@7$atc4Lokn`Wun)X6_<<_$#Vx#e{klBT3W&--WBt$Sz_a>KT6S6LKbig~FFS_ypA-GhY1#d*|D5T6z9|PeFaE>f"
    "shZx;<E%!=Q~RqC^wchESMJHY)($zE<Lb3}lP<&_AaU5n6>J8Uy}0&tC;4&}DQ}$a%X-Zhty-y$1J|F_4%~6yQckc3PjnBS=pM{<"
    "59UE0{6=%x_%+gH4H`d>;|>6y+I<J0Pwm7mb)U?YUBII`w65yU&-<lJ19tzmc<xlXAuIoFXn3jFa|eAF<G2nlDQTa_F?6g``+|;k"
    "YV$Yf@njZnz#7fS^(m0In*^@^S|sY#mdz83q0cH)pTR#}L$60(#*x<aWoz*KWj*fdm^?Sx{7ZDBh3RKb^j2!3w^CehrMTYD<a$4o"
    ">1`O(+py+Os<&_q*}~OzaUSpOqMh1*yLhMeV52rq=EFv`(Y$zS>g-+uPG%l8HgBw16XCV7^jvDlnsgej+QkVbSs2i0=><CLaIAxQ"
    "rtw$@^-KdYlYUP<A~Ru*<`y$!=H{CzhxqNN6rwqa$U1G`_=&`C=glL2J9irK+qtud-_Dyv{B|0<*B48C1&MzsJ-XE@lPA+&F0=Gu"
    "pJbcR^aC{;e>v_U#?%8Y`QWgAS)lV+z6Nz_tJlCzZSj32p3K_&P@`FT=R}_piI|K%KNQIVmnpZU+AOwi$&-(3?c|*HPR?ub<h(Xd"
    "&S~}JM0T%Z{WVWASb`_65NT~+K8!xY7P$R(9iFH%q^ZggJ3U#FN-55H%-#TaYSTABp4$9vYCV|?*Z{|K1HFKs64+>?thlNEv<Cb#"
    ">m&j`H72fl;l9kwA}2)y3|}%nkI8FLr#5yC?9^u7SK`SGybm>=X`6Zh)Yy%OZ87QQ@wmQ?rFSzqPw$4Fvv)(!+q<FX?cLCG_HO8j"
    "Y~R#6i#0dh&W&9CHToRfX=mWt(wwtzqvD;XYoj8br)SgC>4`fwJ-qQ8z&N$}w?Dem&n^d;R1P5j*XRI77hrX2=Omq+rZi`rh5p+g"
    "XP$`u+aG71i~idmXPu7z+o@7I6H}_xl(a|W?3pEJPt1M$Hqn2I$X^%btV#QG=j_j&vOjOe{zM7;c-jHWizLfcldm6Gdpc8hPshIA"
    "s2<mz!saFObD6vbc6y7~;7)JweN~>&-uqzVnfuJRHbU>=*H2x29I^grR;@ppSk@mIQaQ7i(`tNBuRbz3K)GiA==Dc4ef`l?Uw<V2"
    "l;=gij`fvD+-D^c8(fJ*^_57?(xceA^ysy<icV(l17>lm`0>VxIC>E2Txw}8<;j;K^@lHaSLs6nXT*(%JV7Fl7FqNPEl;+%T^}AF"
    ";YtqaUrl@y`(~DDvT%={24+U=34}VToT5?f7VAtIV+-oZlgAd^ljo6#w0ydh@(}8H+bcVZv64r5b!+EO>n7r|MXjyBvx&Id(o)+t"
    "Vxqf(@1j6K@=R+1Rj89M0aU?GzVff9#M3SK>p_iY&3d7}Wjl4*tNhcsQMeu@$^XS{6xP>2DP~QNT-+!5p2x5?s8buZ26k%0?kn+R"
    "hTVr6&#*g|0e!PWt_14#fi(|S4(+*Nj+@FSoeY>IRP(SsgRwqRA^Oln-v&{Qa$<dy6YHa#SRduM_e@k8I+Hu;U?+Dd9q!~VWl-hm"
    "oXP+;o?CS{aOPKVj4({5t6OyQSBvyj{WNF^iE(_;j0#RPyV4fsT)SVpc&Fd=+C@D5URR?|Pq@X^h&P`78#kSF1_8}(A;)Nd4vYrK"
    "`9=du8P2*v=)7YC1Lm1F2c2`IU_%_w0Vd8Z<$5x@KC$6#QHTT?99J2BY6CSj3f7f{<1DkXmGHmsgoJZ0NO9r+cbt`QzI-nVeLUBi"
    "+Q8waSMxC_?F)xLO^wS~$V<zNe)-u67cce;cXog3;GWTwI>=}AA(O7p;XNkY@%(0HNGj;NRog_CbL9*1JMfO$HgAuU%R1jq)jr;N"
    "vRdcdt7_5diSt{h+pS9UIXijH!{rth){Fd+y5{k(X|d1Km1{vj*_n!E=r=EV9N5><Z!1P<C%Q#C)3K)()RP~6YQa7E5vW62KHWj6"
    "L#X4O3fZ||5(Xja6i4$n;@IEbj2&`X<H(kvq<9|7*Rf7*?>gG4t=yo;li9WbYdnkYZ(f-w7q`QouO<<k*SINma5wdkanq*9(~tMY"
    "4cqN<FT~=Ez=IL_;K7JqN1KwtqfOmYAX2sG+h8?0=k}_}IX72L&bPH{aw4beTgJ5GbW@zusmmt0X$^?&v^RD4_-W1-#vD{S89b=8"
    "v+$DX{>Xfe8umVUSk}q;ymfj`Z=IggTc_vq*6E47wO?ItI^OywdY>lWpNCRs<sxU1ik{#$!pxc@9oaG4AZ>m+(;ahoZS>>_$E3Pr"
    "Qhm*Hvjm!WIOd!4Ip&*lI_8^mI_8`6Ip&)aIVSI18?#7vDXeRTJ7T&g_5U?ZSNG*j%YzBK*w}rwY*gc8c3(05RjRuo)!mQ`_E+7W"
    ")z{y7+{})9YM-+spV|Q(x;~jVI&jBx&50ohe5yS}Z#?7I5o~x!hi^=pReS5Eh6YsGLTzqH9nI)jwio@6YeMVVIA>eh#XL`=+C@E2"
    ">uS{RiJMs?=6Fs$?Lp2uzC808wo>D;wON-mbWnNVh8_*5+T-!Qek2#QiZt@T6ViLadQW)o$pqz+v-5f4?3@lbJEz~x&gX8k6M30F"
    "1N||1+HO8&8?`rEHk)zuIo}q$bPm_<4zG<Bt~NEe8tq*~XxWy|ea<2ob~<?}Fq8+hq4`<qjMx{XdC@$gwc8nFxSW_8+*;QLK8ZDP"
    "?jHV_!J5wf<#w~rx2t+X<c&C<FU>EK=hv}MXP}qa^1QF7wXgGppFZBHV^AOQ)PcyN)00Ib3*LBlYISxlFSN0B{ikzbGBsRcVA;=g"
    "im6Y@^Gug^EY3KJ)xb`EUB}{VW7R&?cm~}mRG}<~gg>I|pSu-Q8EWE%8+x$TCY7r<@r=G99jKqlzKgRhbyT2EZrjC~7BhB%#<OeP"
    "9<H)v4F^43l!;IMp~!|txAW~`k6FZs%!xLKcAdbumBO6I$PIv}Hg*H#sg2&I){_~(4RAasuvX(AAI)yy4)<lCHzzC%8%ew_ojJ}I"
    "{`h!yZ)hRU=npOE89kz-+;jLu2XZ{G=r^l%^jA7Qs0N{2>4lsm^SHnon`mc)8`)1gN!IA?d>t(f?i}4M4e%VDuD(J~+V$$gjpt>P"
    "&cXCB)wW8W)yoi?CytQ?w~Q<-d#tqit&=o5HT82{jG&{P{%!;v@ATIr7_@o98xjm?<5_*@;>)T#rR^HIOo|=clz`}K)h9`c|D9U5"
    "8TR^I)0f>d-#lCanYT71rj<#a-Xq?BWcbjM%kDg4&ch)UwV&&3NCV_)kA^e=p88}+TNzKc@7@A<@^c}rz@uH|t{3#Te6Cy*RQ+Xb"
    "6(`mIGt2-?KTr7-xi&%fJT0M$bm~@6#X5Bh*wf(2JgSE@o<-|Lx=2@t$K<0vTU$Pi>Zb!Mghh)dEO%<@_8AWjS1(GDGc6}M&qyiR"
    "d92<5cxvM}K%UwMY-&B3E7$<X^N3ESYP;Gk<=wWu2ZLwjG2_m8%WV<*(m$^pgDcTivOQCZO$R%9a!rRjd0Ne&%F`v(3}EA#xamOV"
    "X5E{5y!FTD&ClpPtn63~2miKrV_&3Wy)}Y`-x@Kr!sRpQM&4&93)KEaw7=-dHdwlIaXrPK^8juG?0HV$HUOXJ2yUCAPkaWq4R$nl"
    "o>)(sf!jB}r~7@{KPyRjGmyoYRQF-<-kFq4n;g=z80CE!s%sy&TpfRSQeCLCpPtkOKI8F8UFb8OpJY_`ISx=V0*~iTo$GQA`@K3E"
    "YR<E4URWKd-18y*!FZvJv0aq+&uGJ<le$k?iZk7-q+y->S|ttb<hLsI^?15VmHJrYS%2q}Mc8PyOmqDd%j#itxyp9UnfNY8D39Hn"
    "+V4LxFFC8d$b0LAv%A>2E2-TBRlXoTyP+m}$8a)u#S$O9Vu|=JfL5yLOgCZn0Z)DxW*_q8w_#e;db;~CEr27rHelYb4(TqJj`v?e"
    ")ZKlq&n=gzGL2r8s;#pwfVhvoq(xTjfu>-T{CpJbUi^iNKZM`^<G)^PviXa@#J^sG_ylCfFJJr#sgm+ZkqEzoN8gi8^(wDkJ=U+*"
    "Y5CRuP=B@FmTz{;>L)p@?|@grD?|~N3sVu~X$Dt^y)tnvA4SzOGy9UW%Dz~p>&~NPwn*pO?%Q47JS$SAl=92%;<<V|-xf=?fORRJ"
    "j1}=$7<BJJqwOy6@_|=Hl>epjQA?oLiB=a)k=n{oO46y9rX;H$rjoo}d>6-%FO<xJ*e(+No{E22OOfT<26?lnkc|(OGO6$9WnDa0"
    "W>pnQd$-O2xGc*)(<)_etdy_dqieNN<OAprx+`S~6n|uOEx_P#SK_vnwM^5W&Wc&4-xHUY?BGtaJZVbvP%Q2q?)Cok?bY24c=g40"
    "tE{0CPoPDw9-52snCEG&#bv2j<x%yYFVzAT>8kOfMfI{O=<<1<RPWMN?P5&<)0I|)EbkTJ<974-C4p3q(nH_O^E4^aMO42qmm}FP"
    "vL8uW>t6X2;Fh~47L@-flv_E?{zp<YcC=h%@@YC>KJUvPuA4eb@}d&AE=#mX0OF@sC=n4lg@R+j)73(C7v%{y@)}}S6P((p+(abB"
    "gIb%**45i?Fp%tbi#y$>K5u`(l>^`fd3Jw*U43^Kux3N|d*z9-AezRD-70-3)mt1^-TF}DSpCED2bHpozidsh{#p9-VLPvCE-MaN"
    "q^Qd|PlpRCa-=tT`k#k%Gglg&%cWR#5nXSVgN5$$?-pM(w8p{K+xgZ|XlURoohiO$dfk+}DP{UFT*}XRw#}iJeZ6^vmZ(r}dXo>L"
    "o9+Bi3>CAj#5Q!d50lOPp_nh~$}5#nMFrW&Zs&<oiO}ia6l$AYhL-uNkx^A=Q@-WgU5l5=E}3Uq&jFrBRZS{yokd(4YjN0in>tlo"
    "PBGcG@~oCxAnWk<86y2!sl)QY|M)uWgv(y}0%GTntua=fq3Z|bIXLR;_OKJl<F;DrQkBnL_0_E?Q$%&unQD}Q)z`PvA4og>Jxw5&"
    "px9~oU{pJ;0;Q>=(sWAng0=;0G@^D^cDuVIU-t|6c_j|6DSMJ?Whzhp$C>EvZk5_fa=TBH)qbgT>$g9mYpC-gE9=bFuZIg-)|DdL"
    "hfU|u__prMH@(Eeruvn5yGWZ)HrdwH7ls0D=e7bt#}}fYQZv7OPxHBq{hp?#b@olqP1e?oN}A5I-gwuqRa-0WR(iMiHr*89K!%>N"
    "c;x65E45HNh4qnL^^Mn*l_eeSe!lHjP3b&ML4FtuBF2c#NYQ8fSoYXu2&-}q)woI@0h-=5^`#7{R$2e!=BfD4JW14g`H`54^E<fc"
    "+l_WdmUtA^&&)-E1m?Ws0LmjJ9vR*)vNjy2>3=FUP=EVSe^dAJm67oNZob!-S<24d-B+l5#ZfL-DXfl$hawy07nHRQlCiDQ?5xqf"
    "VsKhtSTnWOXS6acjAgpYa<%6t|8$l~>%Z0dHTL?}sinvdO;)98X$`@l?ft>pkU}X;(MeTQrTLP=2isg5f8D~>2b)JoG!B-jZRwP7"
    "rDTwl7-niw>LF#D0chGKJ-&B_m$E$Y!@Ea)F${bv(wyH@$cUz?x)`f@6V-2Qy`c90YLJ}`<a4%pGGbIO@DRBT;)_}*3c{Dco?IW`"
    "*#_|M>1wt8VZ>-&;b5|PewWVmlE^8NFJcF5lWggan;?%2yEY&VBYz!zDR*(>L4R67uYc~vaeE6Dt9)X^VtS9b4*6A(RIRspRJT#a"
    "#AzpvYSAToDDH|}?=#&T(iLpm+RDva+ufIBpDIa#+Be0kNW61r44N!J+r~9{14CA>_pS<yT4tgA5$QH{b?>9;M=4F6))j$*FEX%|"
    "q?^!^({77Q9Q1ToTZPe1cH*+u=xsj7w1Z6@K<lt+qG_8RX&SQxk}}(Ywop&#wauZL(o5R_RTguV50%o=`GVByaQ90qik6YoN}-Kj"
    "lFbA3S>=DiwQSE%Y4drysYeQR2|ME$z~59|I;9KIl)EhMGT(J)ir&MVQq#JuVWRh+XVOR(r!#BRFU~*H1d=S#ldFRM*(Q@@sX7CK"
    "eyRTHCYEHe_O8nMXPjip)_uqN^yPDyE2$1s4>lEV>D7wut>RYlwZ#A%w^G_THD(m^`@39E8kAYZOXy2oB%7zZFUc-btWf@0C5>$z"
    "5ksz6X|bEJ_O7;~{?D6X_Fi=yLAKZpk-ddO7omaA^n{}J(8Aa?RO>v~W*dsRHi$F*=y|W`{P8YbnTqi)-H4Td(8~U{+h=RN6m`ex"
    "Wh7EjGP7fK73d2r=g*DCl|R+Qh2e2iDKdoxw>cKus(EU<gUjZ9FAm5ycv*I1>XLTCcekKN1n;3jYNKZJ8+9PsOp|FvUN@S`)8-eY"
    "^O#DSKMa=CG-lPFxiURk>c;S}=@zPQtB|dZ#QSr&+g%lL)=FOxO0*xYyCY)x5e7PHtrd5vF~vC0m;aK$+V>(boz;2Nb_~>Bf1BP_"
    "1}kmtDkBu7^({oUbTODNy}G^i$(S1XYL4Ys8e_U~-5YnB%Ll=5ewRG{sn^!K1FX1&vkN}SRfLeVKjaIgHGaF<XRqqtME?gCZZ@Vl"
    "*NYvi{fwkIh;b4ro9cOOPWuGhX{izF^x{5=XZED-kN>$jU0Iq=0F$K&j9UGUwbF~}JTmpf$|vf0Nlj7IKT78s|IP%e<p0k!X$r&F"
    "&D}#`@?o)h=@wq=>zShJk;|SQR!tx@K5Pcp>U(97-L4{O+m3d8T{k05xNQsb|Hu4|EXw~EQyz!;>MmKYw|zf>4*kPJKhyaZer#SE"
    "5*x}RA(n*=0|rO?TSzn?3DZkpN?4e9H=}+Q3-aYPCPjJ@<l?@YL@Gl}IpccNs$=|UzU>S3rjwO!P}}{Hc3&)aN!6SvOT{W{s>{|H"
    "`08Z~%O)v<L9L6YEbB5oR}H=KW3BJEZ<-6CRc#T2-t!X$dm5^=BgQ5D8c@pHXt`aP(Kh5wj>5Of)bx@lTAmCPtt^3Nk8Q6gdV6>j"
    "iJDPHB!*U}*N<si4fSm^f2KDoqHO!2YCB>`Vp@lxB%IocYo`dcwG2u|%D4Keyp=5CkKN{Okrz)|A<LCPcUO7xc$=nA>aIQUENUKF"
    "JMs!U<J3^qlC(YfHVvRn4)v#V)r3Ivy0bP)>#NBU7RK^z5BIC|cB!u0E}uo!Lu_`sDv<g}U1He2Z6~fF&9h5-9kyoJto1+BbvXuV"
    "i_@9W(+eaf64&Ldbf;9x8)vq#TS>-uZ3NWH8&F7lX*-K)tFm5i76*WQyh+o=y>_m3{U%agSxeg=X{z}_<zd|vt1B;dJ?reuV#2TP"
    "vt9{nYgLntWkJm)eR#;`S-MfIRDI-HAfj#`=qEngWMUf^<VW9=?#i+LLJB3x+jfBK(g=-clg^tB6y`<@<Y4PB>^V~g7vf>mJjKmy"
    "ON`C}v`S;WHJ+|Dj;@Z6KG&<hYJzH$(A+kiil(A#tI%5)SpcIS-z2%%mABM<7#_Y-o}xmp$)=l?)Aj6yzWlv5>c#?$8O+A2)wMLO"
    "HFPa|X{@H9RpPGY;o9`|v1<=nZ?!flZBd?WMfrEpGq~RT`Mgf`(!7#ykPC|qrD-~!hIgjov@2-`%GJc#ei2s-QxQLI=TD36k4?8n"
    "P(MdS+5Ws|zb~MsXByLMk}!3~N%@tbY%5bQV3nK86_Oq>wh`^aHicny!P?3CKeIVk*P~YXdNo*@^75;Xu%ak86)Y;>NA(Z>slrJo"
    "4_X)fpK^I?S)P4iEm4`qtp*l7=WBlv)ngBL?|fj@R$E#__fOrw&?~O9Yd)X=b2F|l8TVL6t}KLUE6Dh;39ahey2|P>s&4YzZM)I4"
    "T1e9rWz{)mFIh_;lcia0lSQ{M&9i}Re0BH3RG9utWyeWVzIO1Z%;~pXmHx&(dkJ^O%7SJ8#X5nz?4U?u(}Hr!g?tlfuN+G*)FC`#"
    "0IbXdsiTYD4?4qtQ(5=*DzQ$;$y0qP?ZqK4_GQI>NgvBO%1(|$dx~oM)p3NUu{Q4-tL<bu`i9$XK`N&X+OislA#x?g4U7l6i!-Wc"
    "&VE`yC!n?e?eYwL9r$1hK&kHL`%bH$@2sWy40CV2;?xf@H5ODPCB!<))}Kwc6|yjPZ6J%0?>l`P`OML|Y3<8sl5Ky~Y_PkIxmr3m"
    "ZK;}8zb()HU@TB)#<ltTf5NojFEO0n!5}`J*9U|Ayi0WJE6TM&VpE$q1L3Kg_LUPkV1ujjFp|0~<w-ySn70v}R*{+hD$iN?dAAq@"
    "n=cQWCv{Usn(l^?N<*eqSxJMl8pKKa6A&Mh=QKB#tB&q^xvIo_jh7GN?Yl|XFX_W7otGO81{GO(FRk6KEFr8)236i0A;mcZ`|aTo"
    "wtZ+D56b-7MV{2N)FoKE@R(}`UuNE^0ynq9J-~|hd2f^~D^FP#XTVcdUH9<TYb)MTOsJ^$loUk-w?-t7RiDxmsaRN%R@y3sc3+J+"
    "3~Lcx)niHnV1=S~wj01sS6T&xZ2>E_+L|8o4)UT4Cs;YJLYu+NuW|?O&%3#~_I6^?+(Oxk+posU)j^&UQsq0gd7+wWbH+!W&P!z3"
    "E#eKZ#Y%g?9wyrZYx4s&>I1U4X+Lp!0~=<d>cV5qDVt%Ut*8YO^Z}+iwawi^yU=1EvVAdJ%qCmiVlHr)UWRN`uxiD--EhV3<OW-h"
    "DlP4nE7K!#yhj@}xN^(|w}isY>u^(t2H2XsPjd@a-Mj2y4e7Lm^3tYKwq|_UL9_$}1rZ$=8nh;zp<wN;)s~jq2z|UzPS?^Z)7<ev"
    "0kp`5kd|;eNTOENRW4dX<ye4X2u$|`36~GSZ4E<PIZ-HK{h%!NQ6c$xT3?B(pY5%tQGub&qOpb!qJUZEj}S4td%2ocshXmKrU91y"
    "Ec%%B92T??@&^j)Lss=;>h)B-?##BpyH&9=TfZEX-xY8PKo7GTu;0Qvt&k$YN2?XDtQ|^{cC1Mn;Nq}LjlkkXezyZR*q6(CyXa-e"
    "{@naPp-|T!Z4qfZ=grmru-G1A?R_s{pGdCl6Y=PXi$RUvTNP(F7~vOK_<*kYw$g)GX-rzk6&5nImtH0dXf-%e3Y%k*{rc<b0HN)#"
    "E74vK&e*SN!^Y3MdviyjkPA2FuyaF(s{)P$RZr8}LN8Zr>(KgN%hJH+%R&~mZPi*dOT<^uJfgk<u-eGc;5|4?=h5rx!&M!z7B6?="
    "iE;NKS*g`If1a<z<bqJB3$GdzwTPAmKtc3s1Wc8vHUqHnz)_1{HQ0{v>IJWWT`%$F4dBBdU@sb#6XX}GZMB%81XI?T4ucKVp~!3+"
    "(wB0*Z*P3rEF&JoTMptaJ15<|&tAdk$21ri1X&H4iOC5*ZeKy4<cBxV`p2;LdaK($!Od*hE67-V*M{cmVyr>HK?m?Neg#K~n0?6o"
    "u>BiXxovy)sGv1HA`J`H(?NV5!n&^()}^*ZtX)i{O;83_?J7-PO*4`Pe}TdGaQSxWsG2J%OHCWp2Mj9G?^{zMN_$-IM{hMf==Y7L"
    "(al9uxtexms*biD`L@Uf2EN<#sRr!UbO?E=_JZoJUkkcN)h^PY+tUGfz4)iGZ3zjfYUpGhR$Fs^5(Zj#a$Ka$*uI5_u%)tk*qCwK"
    "n_Rd5A+oQm!GYjw?ovae180&f#7MR%PtH`_=CXMS6T{6*y-s=CnWxQkp8~tIz`|MO!bd^7WkcUURxe-~rQQROdpEj`vGAC-l#9dy"
    "cMn~P1@tPqXjjRff3Esa<xq@Q)Ap>Mpy4f$*;0O#GYwvCzLGGn1|n@*pv1}^%;R+k9$@c<7ztKugqjnRsuwW5RxciEx)_T(fnAre"
    "UZux70k;It*9S8=4AJk_a46G0(+&odL-$Y0^X}NENrSZW0um`*TaZ$Dk{wuz0qweaXGClVol>EVQ?v^XTP0h<T~(p@IM)o~o7!yG"
    "q&8SKr;x*(u8Edmyl0`+$VNpfC#q>Rs%h)+p~yDYw6;7iB|q%cqTOCaAC$*!L@SRtQM%rZQh9s4NvqW5vpGc~@_~2HvU|`etX#h*"
    "SG@H~T%LfVmRC-~DP8gw7?vlkZ7u^1gS@|{<1-(i8@m@b$|x&I4f%Yn!LIu(TmjC_;XH%T2@wcx%DBtnMu0`3os?a@ioVpZ3<KDv"
    "cAJ#5SVpBlZ!KxP`EvUNxuIl}75W`IaDFF53Q@`Rx{6xUi_)^nNmx7NdS%w~IuSd3x9YlTITIvS`!$|w?32)!dTS<4tHnE58nMbv"
    "VH}cf!Bz8Khx#_nzi$h}Sc}xdR#Go>F+}@qF@(BE)>^vsHzh+*!zt}@WxUnF77fIAOZ2PLqo(LruK+SeKdqzJr2FJbW7-~M)V7_w"
    ")WSeXw;4FJxi%w<#)Qhwt(NDiV0Y&1CJaz_ck{#kZkIfZLK-1IH}8zyu14*$8?WV^O7Nw{pupJ**<I*$i9VNaO#LCvjFkx4^pnc&"
    "Zi|k{ua1^jm59*$Fe@9<Fqxdp=tYSy<s0Z#H*dPbC#D9c?MgN4+?Kn}Q?T9pw7fT^PGGBPAmz0oeJv9+tUWJFQFvqROkrWE<~Dr+"
    "e%!C?FUo6Eh40d0`H(O4B~!E>R<-!W+|uB~R-9Cx0oiQ_Z|fJmW>9N@lukyuN~UjQfW5O}Cu``F-iZhM{IJ&0<*Vqnebs0_7iHn<"
    "?vL(Rs>EFk#Z12}T-9?d>JU;bO>dx9*1_V#UNl1nv%VGYUdaZ@VA%~))2C??^)2e!($s^O=KEeNe=DB$8+gTl>x`V*N@xS)5*9l*"
    "VxJU={^fI?zJlXP|21rSMDo}#EuOtEC%XDRUC)5^z1h5ur|e2Ibuzz3-VP&|Gxi4L=0!JzHGP|YJ@1zm=dIw1rPk4D=J}R-I-nkT"
    "QKj3crJXuW(|-9q9W3Q{Z8%cHeyjI&saZ-Lvm7)lNGtPTR(j4o%vNfP#=nZJ?!N5GT{JJ7Ca^tfp)uX6_2u&RtLhFdxxh{Qt634d"
    "dV<`pbdBbMEU^x+z9Fl*XR5iXsk!N>xhLp9lr?nqw{jY<UE$WQL2Fls$>V$HDx327()Y=JzD#?Jx+wJ(GRpTi5I)6_4MI#ii`^+!"
    "bs125r%rnjO}`xVGB0I;nX(v5SuLfkW2$*=2Z=@ha(nsPzy7z;+pFYYty=UIPDaD2d{rple#{=AT;*j9eP!3@-?V4Pw5PBbW$)D5"
    "l*gBKmp^pWRbEch+~3k%bkf|G(Oe7C+`FKj6I5U0(_BW;*KxH}tX;d+uBU1j9JR}xszdgB#gGT=n+j0gmC#%@&>YdP(loHzHC(Et"
    "K<!GMb_Gp&61&2sJdwmeqo^EO9;aU)-)^iT)pEWrbGZ`EAW)v0UY|AI9Mjz|$i6N|wP2-PDbuVhX;ys*{BoK~+n(A-ulMCP`xu)Y"
    "NX?$IW(!NRdcIkc-7aQs_Qdvhw>e}rS=c5i+w7K_ds5Of>d3ks?W$dzwm+w~{89($N)6$#S*6?&=2FB!`3=S1)$d?rVJ^SSZ4Z>W"
    "Esz`tm<qIgp|<vF6I>Sbr&3TjBL(gr7ON5D#C5-<vZBia)ax_O>x0Pa^TM0$peEY}xW`8wFnSd=XM?><4ux68`NN>Q*0OhY+2tV9"
    "DBKYXYT<=l_^r5e)+k#Vf>U-e@5z?EtjOYj7BTyN`Tqt(066da>o$ks$2P@E`q?KWk8%4W-E5;W@iY_~K%)Z=U1O|=Fhuqn#%bcD"
    "^}=S0M)D7Hy;~p;Qi+DxE-Eh?jA({H);O{}c*5$zjn~OJoSrw!d5E58%XI5-2%ERkz~g1vRgHeCu28dhu~s;(Oy+{LgynQbpYV3k"
    "glC!Z>xU?jqEWLa${@E}4z&*5<~CkSBs$H`mPo5pms;HQXlaUC44KO-^^$89EL|k1j+GN`l)bjiKKIHUe(nN|LC(vVN^LX@nV&T`"
    "#;T8$8rZLN8yA_Rudr6KfbcQUMmJ{gkiSs2ikpikE3JZC55XNaFpkP`LA6W<>nYE-b6B}mp5yAW?1yczX<O=0jYf{XmDzHoU8))1"
    "ejTpvwXR612(<=3A67+*>s%e7fu_IZ)6FuQwp$f4FKKq@|0vf1E9L)^WGm=LY_MM3l-N+d^kK+d+ZEUDGPR4O)pE2enAMD(ER)vr"
    "uy!`|qF~w@h2v^%iX1z0lTx)K2dx_~_9mat)Y=WwVSRf!(>sRIsUrk=NOAH|&WEW>Z{%`{SDz9wX}*z1(EWXr*%A(x<U%%IX=BIj"
    "O0Hjq8HSJ9dY6unzR2czFPUZTA=bAFwO9QZ<t;SE;u0em`@m6P$q;R$B=kVa`1OO@INZoNgy?M{)==WmAJin@x3qw~BxLzEk4cXF"
    "zUZc_<Yhqyy;heGIqC^=VfU&;Sa(q!4rnm~>*z?{hSL%Cp}h&m$gsL4NV!VKEP1chewn4qlTGme>7>z2c6qO%$lPn4Umg)9S0k{v"
    "@gvf%{4nULx_76&vZlT2rM(`dy-{Q^UDoU?QTBK!doPsD5am@KiO%;^x`)mXTpRWrA*dS_uwM1X3|{`b)(Od@%v~x})13A7Bu3#I"
    "jocRzX1vJl)XzV|f|FF<^>mrsXB(shjlpMFh$tpN<xxjtnc(jGQt#oytejZ-^DSLM%aD4-qg+$h0}N&JEcI-S@{ZDXNtSzQ9rj(Q"
    "nO(V7R&L&iE=;-n<{Fpwj+DNi)O&H1jWWs}7G-;hvhSn12%^uWxdg(*rM%vxx&EWM9izEa!a(k^A@tbrDYs>`dl=e{2JKFOc8Pww"
    "a=v8Use>X-;Fu!6TF@M`DmmIQ%_6mo{ULuy#5zQnO5d2;r@KGyB5|?9gLqZ{A-jY1A3tPUQ(j}yUIJl)hNHjL4vaYN+dhnJ4+?+j"
    "?TrU*Rss$xfN7-asCr`|>r?Mlr26o96J~oJyAeIr@`sn7jt?(~qdHiJhvJ8-kl&&8J)1I?g<9$2{Pjp2z&=#*&GGF4HUFfQ^sgDj"
    "tKSniTWoW_>hH`l0!k#$ewQ<eoubx9#s`#i_ao`05`KsMMUY2MR?p=Les0q!3{l?NS*^~QZw_T|4l!?z{BF+2?#0)7pHI8vrrnX!"
    "?uTi&iL`q+<S9C^5&>*JS(OX&>e~|3vt+k&fp2p^`c<+|lpPlLn{BmLME<P3M?I>32ms|8h8Iv%<=>AY_=+W9NiGiPfTa#EmBoO)"
    "1HeCngf!oj>dy)lJgqFS)Nl2}Ncp7=own#qpjYcK6zsPPxY!e>{IB7z*yml<9CqGC?aTTe&;d-=DRHy%QakEw^(6eMqvg#Obi6$j"
    "k$5j1&ZS=7g2lhu>o)bvKfgkra1E=Ro=s3<Or-w6hD2H<B9Zh<s>SRJOmugy?x~)%GMn9kQs%T%J-NQ3_-zh-Rc!}(^S~x?(qY*w"
    "Qde&xE?0M_3lYe#VI6p?);WmH=3wc~uOb=mo8KYyBWt3%dqunXT3Qi!4O}9-tk%DDVcQ=?%C8W%CKL##8t7}lE?`yeT(0k$>!vMV"
    "MB1AcWBp*k5Ctm_8&ff|Eu7c2G@_KRym7e1DVHfLNMGOGfy7TB5xOLxEaeQE7VuU3zH>;85%qP8N(Jgxud|D7uAaMC|A{bYA+5Z6"
    "N-x1B%u~aL#LN7-*sEK-tLIVs0zsKckVWTI@Wnb)*R8e>Y_w^YcJFfQdsPd~-!^%%ZZhT02~{9$rxFz;Ru4fJBUK|){Vvj8+H?_j"
    "n9JQT1|-pm-N6Aax_vfSo!1C7sd;%PwE+!=$aBb}nX$B&2qf~Wx*1yo%D0_LZlBm{g>+?>8wL&hZ$S^Rd85wac1uvbZnC_HLd3t?"
    "Rq1NWU$uev)tI<B!VA(AFs%f^w`m0HpCDR7T7h*=f^Vhvo8B&BJ@=0T6!EIu%c}LLWYB{MehC9@&|IPIAg$g-%1cCKltruVAX6K8"
    "xZ{4Cr=oWTyF~Y?1_ig4Up;RmNTmJ3hBxb$tlW&*?=70~${wOGlC+R&HLzKWLg1zvvK#cMzD8)0{AxEx=y(s=;~`IAp}z&Od5^>7"
    "ouDDt9ve&edAovx?sIebl$VIol}Mc>+LA7;v@iS7+D!=ct4Muk!|8O}>Z3*#qz^z_EDTLnaFXr%N1|>$yM(nIPvB?mZzAPKHgB7B"
    "d?4?Zt!y^sVk%XE<>RP%ZY$Fp-4YiGbQ^!_-Nr=D?v&j|b+2^wxaueVoTocwyO*o4C>*Tb;-G>--v`eAs)t#6u&Q1*gD{UVn5eJ%"
    "{yDvCDkS#f;uV-4tZc7_{~n`}3aHwY)4%Q+j<ZQcE;|>tR%n~F#a7g`w!}#OGSYsE810EVtdG!CZ!>=uJHR16r7&0Xe^b#V&D7v^"
    "4Qnc3?=p15+FwSUpCT$%6u#Wzr|MWtXhPdxwW4ofO#7@t>#w8cz0G1f9#LOLr6T_P&qF3cu)M3Kas?H#ejmvnM9MD^Zo+@5yPdQ~"
    "z1$~dvEIf*gj?1>4Y6fW#}D1n$W69NM8j=rn(BAnZIfs#>a8LQ*55a<5!0gEn^p1yiWQ<*iPpuk!34+`)>7^}Rqx?VR^P>rFK{tA"
    "m!@DSucGFiwa@ojFUVu(cIJ0tL(WF)x~h+CeOKO*ns=hgyF6Qz7sP3uZt*x$pCg<}nAPK9y}e&`wnx@0cJImwzKc4yr@+-~daEhG"
    "<|nXC($$^pjOrc_yKaZF!Iyg$F14MJ?NVjApP@Y^%r%0HYpm@MR(I=I7f#(l=0cS92WwJ(bhkJ+n6M85W*5`dU3o<L=OkBqVC}-`"
    ">Ss~;v#9<Za;Psk<hF9R9AItG6O49Dok0VY>eslgVXq$csg2K9nPRDA8W@Q8o9$}*_#CM}L+j#uYPa`tO~{bFSF1(>?VU>oKL!|-"
    "H9W+ivVkK!uD&!}PuIM?&lAxuy{5`>9Dpg#v5D&Gzk0OjQP=h6PPKCalRI^Xf4liT%e5Z5ocd{BN6mX1AngK{dpbLS)uA{bQJfQ*"
    "cJSJ_QT-YLM}F0J7j?j(>0gRl64VeaakLi*1p2GpB-+7ft_kgrx+PTe9y9VL-9mj&dVt@OP1*&ipCO7OO|RPCt4fAtTvxCk41Qzk"
    "%E%L8s`uXA8L7SJ&P2%j=X+=@wNt{hH@ySIT<s{4D`Psvf@5Uz?f0w@`HFr#ZQptit@*F|%2^#v&UzUJy!9*J0k6bq4r}X;Yi_s6"
    "Q-1~v&a#04q1aB}&SHsQdQM?Ujpn`nb~R66>2803uF@l<HuI1!c8S=jLM<cyVK^b)nLJpfI`xmKdV<Nv<_Kt4ay|Z49bcth6)u(t"
    "ZBq628TAn&_bp1>n{-g88~PTjO*Z&hEd5m<<zqy<hOyahtu^)vnEDohRhBI8K;`p;nt5*@AZFJ}_MP(xTY_R>w=*)Y-ym4aTFxHx"
    "&QRr3w#vlfuy^8in(knwei_NP?(s?|6;s|{WdM_>Ma&J+u>tJ=0udx7W_3!5o)at%P+|S-8H_B-G<E$G&*Yi3gz7LHHC3>_PZy8@"
    "8UU<+;t5!muv3GO%e;p!lsXF3o*||%gaOK<&J?+S%OJC;jEb7S5yQ&(S9M5?CU1MM4OQC*h^a5Zus%m#Z781CVy-=#|20(&_cu7B"
    "Bx>G8)l0<0uYiFi6|3!iw_VuC!}(xN6ov(Ix=m{snq?F#IHoB2?LJ*)#gnUT==7O)$$e_Wy@X}7kSDjGUWiq@p`Z&Z=tqe72N-{u"
    "L9f!)5vb|ThT06i>{`Cw!G1evdqcq=6C3z@ncT1=zk?N0!G&&)a_aSTZu0Wvr{@l8IzPaXIeFd9X@2HHrh3RIkIqt1<sEX}XfGf7"
    "C8eahEVH639CA?e^spCt{7`JWGsXH3BJ~%D+0U{-+YTfwqlSy)4jPK`3=soG%qox1R|S_7MW&v7^~$>|FHNBn!$H<o&*Ldi5FH39"
    "v)i=82~6{B2kj|L0QBlwdFR!x%No!7Go~;R52*sV&fGM_QeJzHu*$-vt8O+y$b^-K&<Vd@rF!SCeHB&jkl6%jT-C+Cnku*ZtsD@G"
    "qv|?#Al^mga9DYZ7_F9ItE^XVAW&YM+pjeNRbCnF<)@_z^TdQCNN-o!+zeK~^}`b-tB?3n@X8GY3rqUFdK;AH7X^fB)6w93WX-4A"
    "2MCuE;XodssY*QTdoq<rh*6Q?S#+!6R?G=J_MNnT?x%Y}ygnF91%b9i{Gi_{t=}|#QL!j=zQpxNS&7!2%X!+s`Fhu|!uj#}7Vbct"
    "YjEOV9`mA*LBA|IA>bAkTI!XdJVA`1C3Sfgb+0{!(fxj}W!9<|Sb2fSZxD&_u<Eq=5W7I!uH0RyxA@|DRBb!N_b%wK`asBDNgx-~"
    "o`lqW6Sc1prKwP!&84{ocTLxYp*YnW&)!mfC9Rg=cueLd11?XKlc}!qH=e^P=`z(ZjOwMXum<6FyE=4^qlGgh<qh@a)&=D~VlrFm"
    "@X)d20}L7t+F^?I14Kj--1o3lb-pyYpj^lVm7pH3H{Vw&7Vz}y9df3rKGD~>4)+okJrpX=qX=Ef65RR+h+&unOFLomYbw%={V-WS"
    "_v*(;wRP4q%aI3MaG{12?HQsM$)wya@zn|<tS+{FgcwgtsohTe*YcK#o;u3MUfL+-cly4y2_?Dc;cBOBiv8X)i`~4!TF_GNJ+U?x"
    "`b2C4RKE0>iKP+?1{vFaw5t1`z3grS_o>?85h*|Q499yIdCW6YL4V61MfUD8g9Krw?IURLtDi*bZ;*}TehHq?E3%lUSsYSJajUnU"
    "0a_esP#8-nn}h5T_U<2Yli8H5g7O2jPK&*v@qyEW=Z54+3)lR>qlBfg_NI`l61Ee>raX3otfex%XR%8q|40@_w-l|9rNFXb@~q6x"
    "^$lM$Wm=;A1JR?BmDE`V{q+Fr%wVoY5!XIJggzm&zDq;Pv6|**{=N|#z2^I{HBc2)cl~A6go%9aN^Rl(zBv?!c9)4v=B}_UT>PuO"
    "5vj9=yT73Y)`l;{qKI}$HDWtUXU3vFX1UixtR_BTTlQ948uIr|y^W@xWCLL2<eJdr_s*0OOyj~>Qf&m4Cx{HNC`50W3;4frU5o!J"
    "7U2c;-85<+aGP&zV*>Fm3K|%Q+V3rw5oH-z9}~P9MpTBprcuHA_x)b)khBjFRUvfsXD4F(pKPOSF01}R#0>JQI`><X1-j9PcIqR<"
    "oTj{wpu8p*D&_9}`K~z?x;p>sdJp;D4a7;PMCmO52TsL<Mt>RoEnSyq{9lM2yI&9aCe6#nwc1Vn1x_LTnv_S>e-;OxN58FL0(C3a"
    "Gw}A@;2we|54`0gWSXOYgYp&IO*I)_oyPGo`!o9TEUw@ZYVTpZEJwO&^lxcWf7zVm5%O*5m*o+)pJ1;c%zC`f#Q8tschCimZspaC"
    "@~`b8`d{Laydf{m|5x;B{=W~|W>f7Oke2yLtayTP)nZ%f>IO3GbD5L?;c2C?>(%!RI04@NaCnk+1X-#Fxd8}#eU+8pUM^Q#Adtdv"
    "Bdd6>%|ttOP6x^I_TWE7Q{1Sje}m3FB(|XknmkpD?8}pqdq&YODCi!D&bQJ3{vq-s!dc!!LQ<StT@|M~yuf9L&51p3<pSoV$T-U%"
    "W-wMypPs7QKEA?=umqBFpz}>ymZdraqbs&sJ;KD(491u#wD|HDSJ@(i^*npINOe=SxaA&oS7EB%;i#ghsI-sDmCgCR`sftb>9({z"
    "Nv<!e^#iwQRVRWQg<Sne#pXTvw`LnuvklrFyXrFaVZWr!8K#P*Q-r1S_RQvPO=;x-Sr_?s3%qk!d{JwlJg;95Lwd}y7<zT6PCpR!"
    "DpL<ljnT38q>gbc;t;5V`iu&vJJjcBj6-+lrprup%Z9tB_hCe)o_*)|sV%bY$Efl8P6c;RF+?|RXnd$8jM8qSMAe%U{(In?^U%U|"
    "NZS+Z0!*Mft1_T1t<N_+uJ-F=r8M=kzNTZ7$5>)Tr%TuEL-xXDuZ8TFK#lLleo=dn(r}Lxf!?FvZTu}Avrhk{IvuiG7I{0%_OO3|"
    "p^{i5Dm&x*yJYcQoO8K=iPPN<?phPq5d2KxCh4-;{sHnoym(n3W*U7KKY_n*#E-<;E<-ZbsT^Sb<sak-A#gx2<Q@O=j~F8ZhUteg"
    "LsKjd`vv^_4hjoHl7GOE>;`^*TRkpM`h@2A02VJMFGRxMCFbrsDJ5MCB6Y&2JaES%X}>tE@5P0M>++cDzIHF+=WqYePI~VZYe-5-"
    "N;GHi+4W{Al^6v|RBP-yoLDKQWCoJ1j$#JM!#v%qDl;?tDu0KQ(<seB4JlJq+s!fLI*PmYW49K^J<jC`@pd~?j*;){-Xg(nW1iAX"
    "_7x<;Zd+(^kJ<WO+=8X6Xh7CG`N7H|uUo`$fp){!#SEDN&gi}6nG8Nqh~3zS1&Zs@7UjuC&?MMfu4Z4Aeg}x90kMniHfCOO@5LcS"
    "m9L9K1Nv0oipD8T#c8-h;n5;UC3kU@B&E5<3W9rqR^mAEO2YCW%f!kuwYLVjzUw$5{zJ9!S6*K#g}wIw@D47t+qYkTN$dN=B8;Fa"
    "TnuQd7an>a52?)k^`PF|pARW-;Ol-=>tXAz-utv0VST<;NZ$;9sx>-oEeWSEw=P2sFXD@CZ6H2T3gi5uXKq?Sdi6EfMq)p+776v;"
    "-MzS}K>2#R5hrIvSScO*bbe+wOiTM?Zw{}qA9YO8`VEXSit@nHJ8|py>$|x);VEuMBIN}D)uE=!;KTN5HHf(i_>`8PUIu*1%1<u>"
    "KIP@7ZwEh>XU^G2GiA^9PgpcQ*qBvv;Dm^$Rdp_HU0>}$@`EH&9&)E0VXG1nhZ?sc^l!BTkJXRh9LvRUWve%Qs>k;tq$u@%gcQXD"
    "j*y~Q!x2&x!@x)pM<owy*K|xULV}{%KnaRg10^UL4V0j0(;;DzLwdyB3;hhQUcHxxaSi!gXDn>*ABPF)vN}delcj3Ky{(=^N68iX"
    "-?l=(z^#XH3A5NqAtnG8@@(6ydRT&&-s#PUQ7k*VO37o7lBeZiP_UqG4u&9R0aG}gB2PPcx$EX<u);$9onmzmPM_A0&rEVl&3=K&"
    "wY@lD3pQs%N)8S#(n7PwOA%&h#1Yc;X8Hm6FH=~A(u8~@#p<&Go?XFMx(3M|&IN3Og>4@9nM_-Xqu)C0J40z{gvu9@xLncB+$p|0"
    "q#j#-Cw1&6{;@u><xyP6YVE3DsHp&Xb8BSohY!f>^yB@+?c^PL_KLeyB~};iU5ecGK#`3yt))IjsIBN>GR<9hyHMR998$ZT{E@_V"
    "h5_DE3vnLg(AZPIp4VkgeQ|2J-;N;9R^{H}9JSq%hftrPqTh}p(N@QU0!4PoJr3#LqoK5z%LB~h!Ud)<GbN8&vSkYo_pj;$pst%A"
    "*UfsjF4om8DrFC{o%L!u(b_dDmWeS$YcLp{-O)bi^E<ea=OEASs>PHSP`iY|gz8;#pTn_VdrM@iPv5H7`?!SkEyp57H=0UJk!Hmj"
    "j@o{NZCJ~NHAxIV5*;oXVqC@Rh_v)V>@v+f5BJc?dw_)d4*H$efxBv;;vlb8QeJsvHPJ!o-4ypo!fhIHi^r*^ZxKg`AIhIs_xl?2"
    "*Zr?M78>wzXK0~GDeua$N-^l%K*Fv7vzH-0-^1m{--)@wtv>%IF8+Lm4*4!kOb-8)Wo3_`5FsXki33|JE{ASU(T5Lpr=Sc<%C*To"
    ";SeSU6CLJTf`&g=vK%3wD=ChU&z1Z}$mdFO!|{1<##x`D8Jb{rPQd$p-0g9OeBH@dTx;WYFL|9#Ou)w-N546e3tTh|8H2}G*mZds"
    "ULLu{7-!#H)AR1t0|64cQ|SRBl$v?xDZ#wPU~uXku^hnn`{4rUpO-N+X=9(!OZzv=cdfxDrxSON6r`Fw?WE1ZMXUP0^dPwtchD`$"
    "E9lI_3GJ4;sM35J9F+!ZD9n}Zli3SxBD!sOh>T7<?kB?R(H$8*XR^w1lm{=UGmq&n$2?B%$T2yYK}fer3X{@lN`{4q*4n<lq-@NM"
    "-Ob*Y9S!(=+AX*Lw|C8|qOO!CuaA`1(H@S9vBA?n?VD2X^G-YA{e8Eg@D|W%De&L-ouH3zH9Si*=lAs>b=${s4MflI<*FC)##Qa="
    "=iL=IzTfwj-S`UVuDuER9&QAcrvWMpC!Y7PXrR1(1D0OlrS@E+U#bC%(qwe}B1}lvyuze(%*<1Wxj(228Mal6uLOt~EQu~5PqNkH"
    "!It0r0&k;thh87R^p(2mNPOFzuKgYkp9K5D$?9}OY#)hn>i?B;l^qJ@*tNM(Mje|La=ZI|c`L7FWUpV{i}_d?*ZY60jOzVAR>t)H"
    "A1fnz`^T%pBlJJ^=5A_z3Yw*hX!`h0o<7xzfF%y%V2JWWwO1%P-RT8C7M<Q8_G5GBw*Pf6Ky)Q^yR`u#oJFup=!YkBG4$xr{oGxK"
    ";qRRV&_Dl~ZkknX^>9!bc6AbBf55K|OKwyla_P1rL6C5NwtgbLFSQ*H1`#kAgn;<?_<Wx{OWz}HyaDCCFUOvn@@Ua-=`s^HoV^!k"
    ")w?8Ai~ipQNMJ1o7RG_K99S5KNy}jp#$nQOn4mex6_Rpkjt~*IBw}?bXtfT<{E=RRo*&&k<Z0^lC2ip-`XjxDkstB)BaZ$^uSeuZ"
    ")Apk&`lDI<(QN3WZJuw%6d&9lvVCyYcl~SiGMGTIMCnqGA=Y4MV~91_#u#D^)-#4!gMDGeE+7`b1m2=3XZPyhUj^@KditvRQFDP)"
    "KYlMDxdQW1;_lnSUTK0_D{3;5SLILTAxDS(pcFxT0jn33#8mZUPzogM;Z!%cm~y)Uy{*KmKd~;sX5I1!A~6E<@~ONuN_@HUl}VIM"
    "5@X4vrOeAQWwLf&cQl#2l=*fPnTBXSmP}=D;%G9dvS(#1nXJv^k0z71Yn+dlX^Lbc$t0!Bt1)HLQs(8DGFd6}VoaI5lsQfv8F~<7"
    "$t0!Bt1)HLQs(8DGFd6}VoaI5lo?n@3;AE-3hZQ{QM%H9b)5KqJRMbhKNO5AzHi0B;vWuhp$+6#iiax6(^vcr{6ySfEq`;oWTj6q"
    "vSg)aFtTK&e=xFSrI#?4<i2f>ELrI>j4WB{H;gP<={<}rS?NQJCAl9yMwYDfCq|a6^eRS{tn@8LmaOzJ#**BR&?8G$dK)84R{9(x"
    "OICUwBTH8LAAyn~g;4Bdzs1rDer|qntWc!^98ajy_Khc0Y4*kws<e0`2<<m^;|W#Tx$%T5P26}wmDX)Mp-RIxg3x}OHl9$WIU7%?"
    "(vpoQRB6P<6RNadBM9v`UE>K=TCMSfDh<|nLY1~^JfTW66(Tej|7B^OzKC}rqWS?eSXAG|gGKd?&|B0l$#Sc*#LHuZDQ)=i!j!iA"
    "cwtJLeY`NGtv*7S$;6HornJq+3sc(U<Ao`0@$tfxHuwl(CdWKhn9}ARFHC7`j~Ax2vBwKj+SVh4nZntz!j!i3cwtH#db}{D?L1zX"
    "(q{S#E95PlMFuw_Z`!%r_u`^YIQ%+Ip3-1(mZoKN*-A?@x@@K48C|y04vj8bX_m&5-EXBvm#s8fqsvy>u+e2JP1@+Pl@@M1+5HA@"
    "blFP#H@a-4IUHTK(mIYVTWKuElihDSN0+TMrK8JMTGr8JD-G@FvXyo>P&OP@2Y2<s1_J;|;rgDXIshx53<@hRGP5jc`?|~zMRoPu"
    "zz3amlen*x6V7oT&~`^C?gQ5DbHIJT+hyy>5AGh4dOO8ib+Pg1G>6UF>qKrd9TwGZ5pf?V%^dCnrR~CfpfpIh50q90`9ZBe8m_<o"
    "ib>oD)$-^o^ar&3;1c}-YmXwveZbqji;fTaO)u^Pr9H)cpfr-W50sV<_kq%!IX>vGHpP8VEkeISe?ZF*F3}&b@`DTX2fX|MQRsfd"
    "jQc=oZE+tcO(^aIrCr2*pfq;K5AGiG<U3plw1r#V;g}$?y$H^gX~mSs#=I+k6#XWD^(TZ6hxq<tb=(J}{NM`x0WCkcM1R1_4=&Ij"
    "@bUwzPJiy!+r?p}oC|4a66EP3KgCW!vC#*116Ehu-Zmd0MCt*<OXNfL2-jif_1+OZxCw24lRcdNh7rq$b$`U~YdyRKd|1Q!eXToq"
    "z=t&~`fIUO%B<(opZq0s6z(ggulZ03ohtAZ)31wA37txDh=IFQ#i789Y+z}GdIb1Y4i|JsAKGtF!qhc^M+;Mz0Uj+(UHNykFm<tC"
    "xUl|U=y+j7+mv~vFl9J&yf9^`bi6RG?fwlFW>{c(v@mr|<<Y{Zwng_yVd~1sqlKx9CBudF2Uf=mQwCkf3sVMU#|u*iYsU*y26AX&"
    "u%fP*Z@0Ul_2IYT2d<C0OTSScbyszxKI$&mMt#&>i#`02Aq=BGQo}9!BQ>m|KT^Xd`Xe<=x<9h4H%EQcT}qDnsJluW^-*^LIO?PB"
    "+V0_x3}FfVks5x`AE{yH|Fw2*&2i&K6#gqLza*)OtG488@}`Sztu3v0Ep5D;7Z)@`YY<UGg&fK|PVIkBgQF483<#jR!AEOwK9d9p"
    "oCd%KTZG*STZG+4S`^s7&Jyi!O=pSrcb&6D`y0wxqW!(%agjeS#23Nb5MKoILwpg;5%EPZPs9)f_QSJ8`&->vqWxX$EYbc3b(Uy<"
    "?|EG0Pw?<XFv-Ig!9)*V1d}~{5lr|5Mf9oqP4ts3`aLDt2C!URVEBwlLZ2f=B!MnDCJB8q6Oja7^Oz*`Sw}<?XgYh6?ZFFVHZe=o"
    "gEKtE^A_9*FuO^jB7lP-$Bho~P;Gj^^C82H4)8Ea2mp(&qIFWcNu=y1CIe>s5qC-g%47iwDfM9FERYPU?}sO(f?=M5>RZ+csRtux"
    "qGV8gS2-aSZ08hI-}p^P1!pLuZWaYZZ`XM*$t91yVVUH}TQ&`O>`lugN8Yw+$YXC@COPufO+y}g^D@biw{IHq*c-?s-__sT)Ka@W"
    "svE7s&RI{V>#N4nHVaqYWoX_CxXgo*^P_T^&xUD$$(YZFh<Y+61gDcRUk-8JWXxAX$TS)A^$>linUptu+Zm=>k;@slN^_DehsjB{"
    "7A7azLYSOnt6*}HErH2N)_#by$#N_51`kPZQ$1dSd@y<vUluvy4W=QFd4o)H#2ZXQJ{UcrFpC`V2Gfwoyg?>8;ti%Dk9mUxnH%%^"
    "CckheT$}5X3&W3S^f3SZ%7?)#l>r<1b|o8zAFJqL{=1S7gV!SiHu8-~HVi)sVZqk44{h$&Ucc1$C2ffBQ=M}+dHnU__~YLswCFAm"
    "F)g~yLrjbA^AOXb8$I|m&Q1?8ExOf1OpEUI5YwWYJ;b!=ZVx_<v)w~Xi|+Rj)1n(b#I)#+4>2ve<%3TfS=7y^;c9O_4Odd~X}CU|"
    "Ps4@d4BE(way|{0n)7M6IF(Ps#p!$+u3Bf%MwYYlX}HdvPs8=Td>XEd=hJY>JcBl}mYz?;MfQ9eE}`bra9KW|hU@hc(BSXerO<~@"
    "VqW7XF&Ew4witXCBf0>lKTeDHz7CZWVum^?j``=LIA)iV;+Q)Qiy3A(DUNyHq&Q}Elj4}OO^RbiHY{fN)}%OQQ<LJDD@}@HCNwFI"
    "dCstyVKI~9n4?UJV+JxQj`_u;IA#ySVul+`ieu(4DUNx)q&Q~nlH!<?3yT@XEh&!qw4^v@%aY=l3rmV)rYkIFc&wy2W~q|mn1f1+"
    "V}>ayj`<@H_h;gbowW9BIE3@8w>yk;#=<c0Dw)LH!C@lU_VV(HyFJT9F!=gXPK+H`HGD!jdY06PKJ-Z`S0DNkl&jx;qf>hOwQRe)"
    "ySfQ2&YV#RXX;%Mh7dOI%GI!pBNM_lW0?@XBa#W>TOy{=k7#5<h(%;Vh(lyTh(TmRh(DM@KlYFbA?}a~A?A<?A>NP)A=Y3D{WwD="
    "gcw66g!n=xgxEqRgt&q!^kWK{5aJ1$5Ml|L5aI}#5Ml_X(2pNvLWmt?LWmn=LWmh;LWmcbLO)iJ2_a692_Z(12_Zg^2_ZIM3jMf1"
    "CWM$kCWLrECWKf(CWJU3AiO0PNhed+YwnJga}pGXP7&Y1&I5xjnh5NBk!iu;RVD)a24Pw-7>J3${-`}I7)JGp!2VD=Ef|JcHkeiz"
    "zTA<P@=wvS0%dSojx^v+kV7%f8_G>t->!>e_ap7cdC*bpLqZ02x0OweJs7-Zk3H&I%Be*}EqAwxO?J7v4Q#s09gD0dxZK^=HQnWo"
    "1@aSI?yj}cU9P#Nv#I-4xOiH_P2_**N^ibR9L-PXh@4rj4UIjw636b%cTK|fXTB!I?#+Qs!uDswCdKZ}i%Hq+59`Lh5*pbL$^V`%"
    "6F6dUCIO<c$pelUnn{3YWb%L`24)f<8kaoah+&xoh(?78?5dUB$&O7&_1fiisH*!Pi*u)X8q1N*;ldPFHuwG@I+A4YYg&To&n|8Q"
    "*Z%Rbz=V95rOV_~lJi+t29GFmKTgEmIju;|?UuBR)wHGx%sl+M{e3z*%rfNB|0tJr;EDW3KTX1fmce9(!;l|_Vdm$?w)DS}Z7Zv)"
    "WvOA1;(E()jPU~=l*zvozl+Mh6nH<_<~AIS{4fkdk{j~}v5Xt@2e1il3^(!EhAg@Q^<sENFXYe2A4W5tkw1jyJfo3)JDJZ2XWzR&"
    "x<+-AFNf#-QvSUCS^13T?a$QbJnxZhKicO#GNI3W-kZSWj?UOLvqjt4RXLpPHAF3k4+Utx)|H6rznJ-bf4sv0I(+y`!6A+&H}H>;"
    "j(mq6MeHq_YdLuEv=V{GOe+z1sI(G+M@UN%{-CNwK&+=lz|y-G0gLcj1T4pk5hLesD-n3wwi1D7Ybz0WlC~0o=VnV0z8%pbz=UWK"
    ";5@VlSm@UxV98&M7&&xYiNGVql?XggT#3Nr!<7g;EL@84jfoZkc0`K+528hY_s}9>TY(rca?-jIf#<3#5qOHa5`kx?D-n1?x)kAW"
    "Nzfu-bAlED+Z412*s!2Qz}AH%0+JsEEYf}soq%lbt15}svs65pXQOyB&pPpBo?S}FLKcZ9^K21M=2;=0%(Fi{nP+(tvXIT;$vkVr"
    "lX-TAC-W=}Pv+T{ge+uLcrwqP@MNAP;mJH3!jpN{BOwdf4W7)i7(AJ0D|j-`O7LW!eMrbcmVqbpYywZ_Sp%NTvjaStX8{tj(6G;w"
    "c|$!<<_+&WnKz{KWZp2oFKf!LG^N+90~1f59)3<JV19_HfaxHn0%m`h3YhFkDSYF?RDkbbD!_6u72r0Q3NRWeh3_$#ik(GDmSSi5"
    "k);4r!Bl{sNGW_P!Bl{YU@E{sFcsh(m<q5Bql!CYn=&-Pd`P~&c<XZRJv}$>0H|euOffCCt`ZP<_4N?w4fGJ`AoLLEGZYZN8_`3c"
    "XVF8Tv(ZDK|ItIBOHx4mUP=#vj!O@LzDy5+?oAJY9!~-BJ3&1J`b9kix=K9+dQUwBI#dP3kIM8Ah|%;Ah}iTHh~M-Oh~^X!Kep3D"
    "Akx!AAnwycAPUq&ASP5m{0LDGfp}35f#^{Wfml)xfyhz;@#9QA1foto1Y%G<1R_#B1maU3gm!kcb<+lH?8WBSMESi<5iAkdTvmB-"
    "w5;-AURmYAr^d_smXuW<+$XC%7)@4r@RY3bU?1b<eW%DO52lb+9{eAxJXk$ed2n^{^1gv%l?SiJDi5}dRURA|t2~&kczNGfvC4ym"
    "VwDHC#3~QQh*cguP`tcvcUa}Y*|5rkiD8uozrrdH)+AoucOk6uU^rOi!CSD(gN<O72geXE@0$ZwdGG<O@-XDH%ERc+Dh~tsNcsLW"
    "hZ*f(z1lmH6UXk&kq>T{YjL!DUSwF0!?H$?!?Z?^!?s3`!?;L4GOTO#ILvGGIP7cmXah8Qv;`vlh)vMw(KcxGXd^Uwv=tgX+6<9?"
    "#CB-(XhSr5v?Urn+7yi*ZHq`hVq-LVv^5$%+8m7@ZI4EeHb|r&u|*m^+9Zu0ZIeciHcF#MTP4zu*es16ZI?!mHcX>OTc**YO%v%y"
    "Y@0@pHcq2QTc^>Z&C}@7_NDaK<<fm88~n)S0q|~Hj0f-?pb+3&Kq=tMSJSQr%8`Bgxit4>p~Lx>QV8%pr4;amwtCjfYxq`%zCpXC"
    "Pn>7cdkWfADPV7FsE*>hT_M1?yHdcmtsLaFm7skV0(}201q^NFAhWFmEx8cjdvYPbH|0{mww9me)pF3}3jw~%mjZ@bewJCw!N5TX"
    "@FNEyzz-dyfNd>5&#UENC?W*-v4|8f)bjJpS`LOcLVzFN2myY8BL!@0`9)qW2LmP{z>k=ufT5OOWY%&p2onPQC`<_O!!RjeTgxx="
    "YB?Cz2?2gwCj|_({4%qagQ21j;KzzWfFCSM0oz)Bl~>Eb;8O_jqfaSdsO49gwHyp+g#bUI6$1Q_RtnhG^6R`>4u;4=fFC1E0Yfdn"
    "meexkW~5|8-Lg;X)hCS{&%XHP*0yb*zUsm*Z;Fc*rOl{pyOW}bGCNk34DhO+ujz}ynLDv<-OkLC{@cA27{{0b<78X5xY!hCBHjLv"
    "=C-7>z_%$nT!Z=%{;Ec|E3=%_G2_F;!;xv}N#^qQc9k%o{dsmxM^BpS!)~V#`d4rGsW{yHw$b(J<xJC`%Rw0#=QY)MuR5gyn{zl$"
    "&1$v?7yml1!iqot{$!K&)1~qJ=l`C(Eh{^-t99|#G%fwn{q4ps>DfJ@_IgK}c1_Rbmi~QG&Zt`GFIT3e$MEDqQT(`^Jt6Fy>fSb{"
    "I5*9z>uw^P4~uR&P|m2?Q>(mQtY}V&{z9b71=anxvQMEE#(Z8=4L@RzD$1)@oZ9(@P|u6MI1K&SWi0(maX$N{v&&_SS65$)Xa9IL"
    "FfW_>Zb3O`%<Y|np4sokr}aE~QEw<o&6PC+<D|T;E9+9n(LSe&PBdK6TSTz;U1N(M+r_Ohv1j$pHfwV;;C?plZYT>KVH;~Ihq@@K"
    "7buJOrHS3%hYm4K-QJZm>P?76iQ-m{b4vY7acPz|O8Hjani~rbY2p6s6>(1Ms(<)rr7eyZW#_uHAn458w0L8ejhUBtHPnt~b@9tL"
    "m(w|nxv-7x+5yv-cZ`zci^mrAZ$mGLHH+dWdTtTi?{(7+Fju%ZUSGM7s;E`3cN*x0ON1Ih9Z_DOr_YMZZswlo&f_{NDN&H)9M=`)"
    "eWJ-!>g<b?^5!Pmwl3-l+m$O#&+B*B(Gly!&Ta88*F0`bw4I-o^n~Gx9yP_;*|8%XS(@Ly?3!itY7Q$~uNH7)y`XT(xhv{Y+HJRR"
    ")YLV#s^-7+`bBW(9VL*3*O^pwb7$qXnXUUrZq3pZZz;Eaw~RgZ!`Xti6*kaIZ6pp>x2;2cGPiU=i`d1K^g_YgvZ%|Y{o}Fv>FuGz"
    "0B8pUHH#{GSBG@l06M&)%04q!bw7~z_jN|Eaq*r`5TguWvASQ_WkYSyP&4_yXrP06&^}(=@uI4!b(Zt8wNYTXyoXCWreZD!Kut$H"
    "xmzq()ERuNs9n_eCU%EyhgWk!reM{X&ApxXO`FEf=&hY~v&D+GgO+<QNn@}3VP$1Y8dmAbnkc1)Uf@GxZpvlfnXH=9Z2OaTVQ7Sy"
    "-Lw(TrEPYv<Fgw&SMJNo{w=F1*J)k6BO`!UQ&WQ1dWD>i^hz&myVp<B7}c1oE8Abu2fLyM{cU%Y^GV0%u3np6(3x?0)#ycY9M=Ps"
    ")BtJ+h=7jF+AOiEDnr%lYQ0~~*^B_RLAPwErP(OTb-OKglw^QtKq`w%C!X~U@iPtJWJ_1BZI-i}DDQn;nLD^gCm=^MBa^!7o6@hh"
    "#@+Pys*ZAgqh18s(MGWuRO;%!+zh<)viQl|o2H4g4yj>7H@Rs)RYf#9<?m}>gZ<r73T!eN^qzl@Ke9#L6~9^R<USd4m=1WnsO{#V"
    "eRMVXuC&+5MzJK1T*CDoE^iiuqP~f|e$P5G6&csMje<@}mwa%yb)DFIdL3O#J3}2+*KXV$*$e9Njwt7>Nf6sLcH~sPpiId2tDS99"
    "==ObZO@BQx>vFX!qqGn8e`qL&rs0%ypY%9;Q}(+pTvrxlys^s#-6oC-Z|vNSz0R}H==tZL{|CtKj!g"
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
    "COPPERHEAD": "mediumsmuggler01",
}

#: EDOMH module names that differ from the game's.
_EDOMH_NAMES = {
    "FRAMESHIFTDRIVEBOOSTER": ["Guardian Frame Shift Drive Booster"],
    "FRAMESHIFTDRIVEOVERCHARGE": ["Frame Shift Drive (SCO)"],
    "FIGHTERHANGAR": ["Vessel Hangar"],
    "MKIIFIGHTERHANGAR": ["Mk II Vessel Hangar"],
    "LARGECARGORACK": ["Mk II Cargo Rack"],
    "EMISSIONSINKSTABILISER": ["Emissions Sink Stabiliser"],
    "FRAMESHIFTDRIVEDESTABILISER": ["FSD Destabiliser Mine Launcher"],
    "FSDDESTABILISER": ["FSD Destabiliser Mine Launcher"],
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


def roll_steps(grade: int, rank: int = 5) -> int:
    """Rolls a whole grade takes with an engineer at ``rank``: each roll
    moves it 1 / (grade + 5 - rank), so at rank 5 G1 takes one and G5 five,
    and at the grade's own rank every grade takes five."""
    rank = max(grade, min(5, int(rank or 0)))
    return grade + 5 - rank


def rolls_for(grade: int, fraction: float = 1.0, rank: int = 5) -> int:
    """Rolls to take ``grade`` from nothing to ``fraction`` complete."""
    if grade <= 0 or fraction <= 0:
        return 0
    return max(1, math.ceil(roll_steps(grade, rank) * min(1.0, fraction) - 1e-9))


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


def delta(current: list, target: dict, stored: Optional[list] = None,
          rank_of: Optional[Callable[[str, int], int]] = None) -> list[Step]:
    """The work left, slot by slot, in the target's order; slots already as
    planned are left out. ``rank_of(item, grade)`` is the rank of the
    engineer who would roll it (5 when not given)."""
    rank_of = rank_of or (lambda _item, _grade: 5)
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
                rank = rank_of(titem, g)
                if g == lb:
                    goal = qt if g == lt else 1.0
                    if qb + 1e-6 < goal:
                        r = max(1, math.ceil(roll_steps(g, rank) * (goal - qb) - 1e-9))
                        step.grades.append((g, r))
                    continue
                step.grades.append((g, rolls_for(g, qt if g == lt else 1.0, rank)))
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

    def _rank_for(self, item, grade):
        """The rank of the engineer who would roll ``grade`` on ``item``: the
        first _who() offers, at the grade's own rank where none is unlocked."""
        who = self._who(item, grade)
        best = who[0] if who else None
        if not best or best["progress"] != "Unlocked":
            return grade
        return max(grade, min(5, best["rank"] or grade))

    # ---------- the view
    def _ship_view(self):
        db = ship_db()
        targets, rows_all, recipes = [], {}, {}
        for key, t in sorted(self.ship_targets.items(), key=lambda kv: kv[1].get("name", "")):
            sid = t.get("ship_id")
            ship = self.fleet.get(sid) if sid is not None else None
            current = from_loadout({"Ship": ship["type"], "Modules": ship["modules"]})["modules"] if ship else []
            steps = delta(fitted_only(current), {"modules": fitted_only(t["build"].get("modules"))}, self.stored,
                          self._rank_for)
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
        self.locker = None      # the last ShipLocker the journal carried in full
        self.backpack = []      # [(category, entry)] as the journal last left it
        self.backpack_file = False   # the last Backpack event left its contents to Backpack.json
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
        elif ev == "ShipLocker":
            if any(c in e for c in INV_KINDS):
                self.locker = [(c, x) for c in INV_KINDS for x in e.get(c) or []]
                self._inv_dirty = True
        elif ev == "Backpack":
            if any(c in e for c in INV_KINDS):
                self.backpack = [(c, x) for c in INV_KINDS for x in e.get(c) or []]
                self.backpack_file = False
            else:
                self.backpack_file = True
            self._inv_dirty = True
        elif ev == "BackpackChange":
            self._backpack_change(e)
        elif ev == "Docked":
            self.where = {"system": e.get("StarSystem"), "station": e.get("StationName"), "docked": True}
        elif ev == "Undocked":
            self.where["docked"] = False
        elif ev in ("Location", "FSDJump", "CarrierJump"):
            self.where = {"system": e.get("StarSystem"), "station": e.get("StationName") if e.get("Docked") else None,
                          "docked": bool(e.get("Docked"))}

    def _backpack_change(self, e):
        """Added and Removed, applied to the backpack the journal last gave."""
        cat_of = {"Item": "Items", "Component": "Components", "Data": "Data", "Consumable": "Consumables"}
        pack = {}
        for c, x in self.backpack:
            k = (c, norm(x.get("Name")), x.get("MissionID"))
            pack[k] = dict(x, Count=int(x.get("Count", 0)))
        for sign, lst in ((1, e.get("Added")), (-1, e.get("Removed"))):
            for x in lst or []:
                c = cat_of.get(str(x.get("Type") or ""), "Items")
                k = (c, norm(x.get("Name")), x.get("MissionID"))
                rec = pack.setdefault(k, {"Name": x.get("Name"), "Name_Localised": x.get("Name_Localised"),
                                          "MissionID": x.get("MissionID"), "Count": 0})
                rec["Count"] = max(0, rec["Count"] + sign * int(x.get("Count", 0)))
        self.backpack = [(k[0], v) for k, v in pack.items() if v["Count"] > 0]
        self._inv_dirty = True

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
        """What is held on foot: the ship locker and the backpack. The locker
        comes from ShipLocker.json, else the journal; the backpack from the
        journal (Backpack, then BackpackChange), else Backpack.json where the
        game left it there. Mission items are the mission's, not yours."""
        changed = bool(getattr(self, "_inv_dirty", False))
        self._inv_dirty = False
        for fn in ("ShipLocker.json", "Backpack.json"):
            p = os.path.join(self.logs, fn)
            try:
                mt = os.stat(p).st_mtime_ns
            except OSError:
                mt = None
            if self.json_mtimes.get(fn) != mt:
                self.json_mtimes[fn] = mt
                changed = True
        if not changed:
            return False

        def from_file(fn):
            try:
                with open(os.path.join(self.logs, fn), encoding="utf-8") as f:
                    d = json.load(f)
            except (OSError, ValueError):
                return None
            if not any(c in d for c in INV_KINDS):
                return None
            return [(c, x) for c in INV_KINDS for x in d.get(c) or []]

        locker = from_file("ShipLocker.json")
        if locker is None:
            locker = self.locker or []
        pack = (from_file("Backpack.json") or []) if self.backpack_file else self.backpack
        inv = {}
        plan_names = {norm(k): k for k in self.recipes.get("kinds", {})}
        plan_names.update({norm(k): k for k in self.plan.get("kinds", {})})
        for cat, x in list(locker) + list(pack):
            if x.get("MissionID"):
                continue
            key = norm(x.get("Name"))
            loc = x.get("Name_Localised")
            name = plan_names.get(norm(loc)) or plan_names.get(key) or loc or str(x.get("Name", "")).title()
            rec = inv.setdefault(norm(name), {"name": name, "kind": INV_KINDS[cat], "count": 0})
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
th{color:var(--dim);font-weight:500;font-size:12px;cursor:pointer;user-select:none}td.n,th.n{text-align:right}
th[data-dir]:not([data-dir=""])::after{content:" " attr(data-dir);color:var(--acc)}
tbody tr:nth-child(even) td{background:rgba(255,255,255,.035)}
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
 <table><thead><tr><th data-k="kind">Kind</th><th data-k="name">Material</th><th class="n">Have</th><th class="n">Need</th><th class="n">Short</th></tr></thead><tbody id="short"></tbody></table>
 <div class="sub"><h2><b>Jobs</b><span id="jobcount"></span></h2><div class="jobs" id="jobs"></div>
 <p class="note">Ticks happen by themselves when the journal shows the mod, class or unlock. Tick by hand for anything it hasn't caught yet; a mod shows up in the journal once that item appears in a loadout.</p>
 <div id="warn"></div></div>
</section>
<section id="right">
 <h2><b>Barter away</b><span>components the target doesn't need</span></h2>
 <table><thead><tr><th data-k="kind">Kind</th><th data-k="name">Component</th><th class="n">Have</th><th class="n">Target</th><th class="n">Spare</th></tr></thead><tbody id="away"></tbody></table>
 <div class="sub"><h2><b>Barter for</b><span>components you're short (whole target)</span></h2>
 <table><thead><tr><th data-k="kind">Kind</th><th data-k="name">Component</th><th class="n">Have</th><th class="n">Need</th><th class="n">Short</th></tr></thead><tbody id="for"></tbody></table></div>
 <div class="sub"><h2><b>Sell</b><span>goods and data the target doesn't need</span></h2>
 <table><thead><tr><th data-k="kind">Kind</th><th data-k="name">Item</th><th class="n">Have</th><th class="n">Target</th><th class="n">Spare</th></tr></thead><tbody id="sell"></tbody></table>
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
 <table><thead><tr><th data-k="kind">Kind</th><th data-k="name">Material</th><th class="n">G</th><th class="n">Have</th><th class="n">Need</th><th class="n">Short</th></tr></thead><tbody id="sshort"></tbody></table>
 <div class="sub"><h2><b>Work left</b><span id="sjobcount"></span></h2><div id="sjobs"></div>
 <p class="note">Rolls per grade at the engineer's rank: at rank 5 G1 takes one and G5 five; each rank below that adds one. Work drops off as the journal's Loadout shows it done. "who": the engineer furthest along who works that module to the grade, then others; experimentals are applied in person.</p></div>
</section>
<section>
 <h2><b>Material trader</b><span>trades that cover what every build is short of</span></h2>
 <div id="strades"></div>
 <div class="sub"><h2><b>Still to collect</b><span>what no trade covers</span></h2>
 <table><thead><tr><th data-k="kind">Kind</th><th data-k="name">Material</th><th class="n">Short</th></tr></thead><tbody id="sleft"></tbody></table></div>
 <div class="sub"><h2><b>Spare</b><span>held beyond every build</span></h2>
 <table><thead><tr><th data-k="kind">Kind</th><th data-k="name">Material</th><th class="n">G</th><th class="n">Have</th><th class="n">Builds</th><th class="n">Spare</th></tr></thead><tbody id="sspare"></tbody></table></div>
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
const KS={raw:0,mfc:1,enc:2,component:3,goods:4,data:5,consumable:6};
const kcell=(k,shown)=>`<td data-s="${KS[k]??9}">${k?kind(shown||k):''}</td>`;
let SORT={};try{SORT=JSON.parse(localStorageGet('sort')||'{}')||{}}catch(e){SORT={}}
function cellKey(td){if(!td)return '';if(td.dataset.s!==undefined)return +td.dataset.s;
 const t=td.textContent.trim();if(t==='✓')return 0;const m=t.replace(/,/g,'').match(/^-?\d+(\.\d+)?/);return m?+m[0]:t.toLowerCase()}
function cmpKey(a,b){return (typeof a==='number'&&typeof b==='number')?a-b:String(a).localeCompare(String(b))}
function tableKey(tb){const t=tb.closest('table');return tb.id||(t&&t.dataset.t)||''}
function applySort(tb){
 const ths=[...tb.closest('table').querySelectorAll('thead th')];const id=tableKey(tb),st=SORT[id];
 ths.forEach((t,i)=>t.dataset.dir=st&&st.c===i?(st.d>0?'▲':'▼'):'');
 const rows=[...tb.rows];if(rows.length<2||rows.some(r=>r.cells.length===1))return;
 const ki=ths.findIndex(t=>t.dataset.k==='kind'),ni=ths.findIndex(t=>t.dataset.k==='name');
 const order=(st?[[st.c,st.d]]:[]).concat([[ki,1],[ni,1]].filter(([c])=>c>=0));
 rows.sort((a,b)=>{for(const [c,d] of order){const x=cmpKey(cellKey(a.cells[c]),cellKey(b.cells[c]));if(x)return x*d}return 0});
 rows.forEach(r=>tb.appendChild(r))}
function sortTables(root){(root||document).querySelectorAll('table tbody').forEach(tb=>{
 const ths=[...tb.closest('table').querySelectorAll('thead th')];
 ths.forEach((th,i)=>th.onclick=()=>{const id=tableKey(tb),cur=SORT[id];SORT[id]={c:i,d:cur&&cur.c===i?-cur.d:1};
  localStorageSet('sort',JSON.stringify(SORT));document.querySelectorAll('table tbody').forEach(o=>{if(tableKey(o)===id)applySort(o)})});
 applySort(tb)})}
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
 else $('short').innerHTML=rows.map(r=>`<tr>${kcell(r.kind)}<td class="mat">${esc(r.material)}</td><td class="n">${r.have}</td><td class="n">${r.n}</td><td class="n ${r.s?'short':'ok'}">${r.s||'✓'}</td></tr>`).join('')||'<tr><td colspan="5" class="ok">Nothing short here.</td></tr>';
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
 const kindOf={};S.rows.forEach(r=>kindOf[r.material]=r.kind);S.spare.forEach(r=>{kindOf[r.material]=kindOf[r.material]||r.kind});
 const bk=(S.recipes||[]).filter(b=>stop==='all'||b.stop===stop);
 const bl=bk.reduce((a,b)=>a+b.left,0),bq=bk.reduce((a,b)=>a+b.qty,0);
 $('bookcount').textContent=bk.length?`${bk.length} recipes · ${bl} of ${bq} rolls left`:'';
 $('cards').innerHTML=bk.map(b=>{const m=Object.entries(b.per);
  return `<div class="card ${b.left?'':'done'}"><h4>${esc(b.label)}<span>${b.left} of ${b.qty} left</span></h4><div class="sub2">${esc(b.stop)}${b.engineer?' · '+esc(b.engineer):''}</div>
  <table data-t="cards"><thead><tr><th data-k="kind">Kind</th><th data-k="name">Material</th><th class="n">Per roll</th><th class="n">× ${b.left} left</th></tr></thead><tbody>${m.map(([k,v])=>`<tr>${kcell(kindOf[k])}<td class="mat ${b.left&&shortSet.has(k)?'short':''}">${esc(k)}</td><td class="n">${v}</td><td class="n">${v*b.left}</td></tr>`).join('')}
  </tbody><tfoot><tr><td></td><td class="n" style="color:var(--dim)">total</td><td class="n">${m.reduce((a,[,v])=>a+v,0)}</td><td class="n">${m.reduce((a,[,v])=>a+v*b.left,0)}</td></tr></tfoot></table></div>`}).join('')||'<p class="note">No recipes in the target.</p>';
 const sp=S.spare.slice().sort((a,b)=>b.spare-a.spare);
 $('away').innerHTML=sp.filter(r=>r.kind==='component').map(r=>`<tr>${kcell(r.kind)}<td class="mat">${esc(r.material)}</td><td class="n">${r.have}</td><td class="n">${r.need}</td><td class="n ok">${r.spare}</td></tr>`).join('')||'<tr><td colspan="5">None.</td></tr>';
 const bf=S.rows.filter(r=>r.kind==='component'&&r.need>r.have).sort((a,b)=>(b.need-b.have)-(a.need-a.have));
 $('for').innerHTML=bf.map(r=>`<tr>${kcell(r.kind)}<td class="mat">${esc(r.material)}</td><td class="n">${r.have}</td><td class="n">${r.need}</td><td class="n short">${r.need-r.have}</td></tr>`).join('')||'<tr><td colspan="5" class="ok">Nothing.</td></tr>';
 renderShips();
 $('sell').innerHTML=sp.filter(r=>r.kind==='data'||r.kind==='goods').sort((a,b)=>a.kind.localeCompare(b.kind)||b.spare-a.spare).map(r=>`<tr>${kcell(r.kind)}<td class="mat">${esc(r.material)}</td><td class="n">${r.have}</td><td class="n">${r.need}</td><td class="n ok">${r.spare}</td></tr>`).join('')||'<tr><td colspan="5">None.</td></tr>';
 sortTables($('v-onfoot'));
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
 else $('sshort').innerHTML=rows.map(r=>`<tr>${kcell(r.kind,KL[r.kind]||r.kind)}<td class="mat">${esc(r.material)}</td><td class="n">${r.grade}</td><td class="n">${r.have}</td><td class="n ${r.n>r.cap?'over':''}" title="${r.n>r.cap?'more than the '+r.cap+' you can hold: gather in batches':''}">${r.n}${r.n>r.cap?' ⚠':''}</td><td class="n ${r.s?'short':'ok'}">${r.s||'✓'}</td></tr>`).join('')||'<tr><td colspan="6" class="ok">Nothing short here.</td></tr>';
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
 $('sleft').innerHTML=(V.left||[]).sort((a,b)=>b.need-a.need).map(x=>`<tr>${kcell(x.kind)}<td class="mat">${esc(x.material)}</td><td class="n short">${x.need}</td></tr>`).join('')||'<tr><td colspan="3" class="ok">Nothing: trades cover it.</td></tr>';
 $('sspare').innerHTML=(V.spare||[]).map(x=>`<tr>${kcell(x.kind)}<td class="mat">${esc(x.material)}</td><td class="n">${x.grade}</td><td class="n">${x.have}</td><td class="n">${x.need}</td><td class="n ok">${x.spare}</td></tr>`).join('')||'<tr><td colspan="6">None.</td></tr>';
 const shortSet=new Set(V.rows.filter(r=>r.need>r.have).map(r=>r.material));
 const kindOf={};V.rows.forEach(r=>kindOf[r.material]=r.kind);(V.spare||[]).forEach(r=>{kindOf[r.material]=kindOf[r.material]||r.kind});
 const bk=(V.recipes||[]).map(r=>({...r,left:schip==='all'?r.rolls:(r.per_target[schip]||0)})).filter(r=>r.left>0);
 $('sbookcount').textContent=bk.length?`${bk.length} recipes · ${bk.reduce((a,b)=>a+b.left,0)} rolls`:'';
 $('scards').innerHTML=bk.map(b=>{const m=Object.entries(b.per);
  return `<div class="card"><h4>${esc(b.label)}<span>${b.left} roll${b.left===1?'':'s'}</span></h4><div class="sub2">${esc(b.what||'')}</div>
  <table data-t="scards"><thead><tr><th data-k="kind">Kind</th><th data-k="name">Material</th><th class="n">Per roll</th><th class="n">× ${b.left}</th></tr></thead><tbody>${m.map(([k,v])=>`<tr>${kcell(kindOf[k],KL[kindOf[k]]||kindOf[k])}<td class="mat ${shortSet.has(k)?'short':''}">${esc(k)}</td><td class="n">${v}</td><td class="n">${v*b.left}</td></tr>`).join('')}</tbody></table></div>`}).join('')||'<p class="note">No recipes.</p>';
 sortTables($('v-ships'));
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
 $('impprev').innerHTML=`<p class="note"><b>${esc(r.name)}</b>: ${r.items.length} ${unit[0]}, ${r.items.reduce((a,i)=>a+i.qty,0)} ${unit[1]}${unk?` · <span class="short">${unk} unknown</span>`:''}</p><table data-t="impprev"><thead><tr><th data-k="name">${{export:'Material',plan:'Item',wishlist:'Recipe',ship:'Slot'}[r.type]}</th><th class="n">Qty</th></tr></thead><tbody>${r.items.map(i=>`<tr><td class="mat ${i.known?'':'short'}">${esc(i.label)}</td><td class="n">${i.qty}</td></tr>`).join('')}</tbody></table>`+(r.loadout_items?`<p class="note" style="margin-top:10px"><b>From the loadout:</b><br>${r.loadout_items.map(esc).join('<br>')}</p>`:'')
  +(r.type==='ship'?`<p class="note" style="margin-top:10px"><b>${esc(r.hull)}</b> build. Set it against: <select id="impship">${r.ships.map(o=>`<option value="${o.id}">${esc(o.label)}</option>`).join('')}<option value="plan">Planned (not owned yet)</option></select></p>`+(r.warnings&&r.warnings.length?`<p class="warn">${r.warnings.map(esc).join('<br>')}</p>`:''):'');
 sortTables($('impprev'));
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


def read_version() -> str:
    """The version file beside this script."""
    try:
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "version"), encoding="utf-8") as f:
            return f.read().strip() or "unknown"
    except OSError:
        return "unknown"


VERSION = read_version()


def main():
    ap = argparse.ArgumentParser(
        prog="ed-eng-live.py",
        description="Live engineering tracker for Elite Dangerous, on foot and ships. Watches the "
                    "journal folder and serves a page that updates as you play.",
        epilog="Then open http://HOST:PORT (http://127.0.0.1:8765 by default). Settings, targets "
               "and ship builds are kept in %s." % CONFIG_DIR)
    ap.add_argument("--version", action="version", version="%(prog)s " + VERSION)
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
