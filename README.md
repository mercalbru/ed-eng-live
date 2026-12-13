# ED Engineering Live

A live view of Elite Dangerous engineering, on foot and for ships. It watches your journal folder and updates a page in your browser as you play.

![The Ships tab: materials still short for every build, the work left on each ship slot by slot with who can do it, and the material-trader trades that cover the gap](docs/screenshots/ships.png)

One Python file, nothing to install, runs on your own computer. Two tabs:

**On foot**
- **Left:** what you're still short for the target, for all stops or one stop, plus the jobs left at each stop.
- **What you hold:** the ship locker (`ShipLocker.json`) and the backpack, kept from the journal's `Backpack` and `BackpackChange`. Items a mission gave you for that mission are left out: they aren't yours to barter, sell or spend.
- **Right:** components to barter away, components to barter for, and goods and data to sell. Nothing an engineer unlock still needs is offered here.
- **Recipes (below):** one card per recipe in the target. Each card shows what one roll takes and what all the rolls still to do take, with materials you're short of in red.

![The On foot tab: what the target still needs, stop by stop, beside components to barter away, components to barter for, and goods and data to sell](docs/screenshots/onfoot.png)

**Ships**
- **Left:** raw, manufactured and encoded materials still short for every ship build, or for one build. A ⚠ marks a need bigger than you can hold. Below that is the work left on each ship, slot by slot:
  - the module to buy or take from storage;
  - the blueprint grades still to roll, and how many rolls;
  - the experimental still to apply;
  - who can do it (hover for the full list).
- **Right:**
  - material-trader trades that cover the shortfall from what you hold beyond every build, with the nearest traders you've docked at;
  - what no trade covers;
  - everything spare.
- **Recipes (below):** one card per blueprint grade or experimental, per roll and for all the rolls left.

![Recipe cards: what one roll takes and what every roll left takes, with shortfalls in red](docs/screenshots/recipes.png)

Every table puts **Kind** first and sorts by kind, then name. Click a column's heading to sort by it, and again to reverse; the choice is kept in the browser. Rows alternate in shade.

The screenshots use a made-up commander's journal.

## Run

    python3 ed-eng-live.py

Then open http://127.0.0.1:8765.

- **What you need:** Python 3.7 or newer, nothing else. The script is self-contained: EDOMH's on-foot recipe table and EDSY's ship, module, blueprint and material tables are built in.
- **Journal folder:** on first run the page asks where your journals are. **Browse…** opens a folder picker (it needs Python's Tk, which most installs have); otherwise type or paste the path. Pick the folder that holds `Journal*.log`, `ShipLocker.json` and `Backpack.json`.
  - The choice is kept in `~/.config/ed-eng-live/logs.json` and used next time. **Journal folder** in the header changes it.
  - `--logs DIR` sets it from the command line, and is remembered the same way. `--once` needs a folder already chosen, or `--logs`.
- **Options:** `--port` changes the port. `--once` prints a text summary and exits.

## Ship builds

**Load target** also takes ship builds: an EDSY or Coriolis link (long or short), an EDOMH ship link, or SLEF JSON exported by EDSY, Coriolis or EDSX.

<img src="docs/screenshots/load.png" width="600" alt="Load a target: a pasted SLEF build previewed slot by slot, with a choice of which of your ships it is for">

- **Which ship:** the preview asks which of your ships of that hull the build is for, or keeps it as planned for a hull you don't own yet.
- **Several builds:** load as many as you like, one per ship. Loading another build for the same ship replaces it. **Remove** drops one.
- **Your ships:** the last `Loadout` the journal shows for each ship, kept current with every engineering craft on the ship you're flying. Stored modules come from the last `StoredModules`, so a module waiting in storage counts as "from storage", not as a buy.
- **Rolls:** a roll moves a grade 1 / (grade + 5 − rank) of the way, the rank being yours with the engineer who would do it: at rank 5 a grade takes as many rolls as its number (G1 one, G5 five), and each rank below that adds one. A grade already partly rolled takes only what's left. With no engineer unlocked for it, the grade's own rank is assumed (five rolls).
- **Ship materials:** there's no snapshot file for these, so they're rebuilt from the last `Materials` event plus every collect, discard, trade, craft, synthesis, tech broker unlock, mission reward and engineer contribution since.
- **Who:** the engineers who work that module type to the grade needed. The one you're furthest along with comes first (unlocked, then rank), then the rest. Experimentals are applied in person.
- **Traders:** a trader's kind is known once you've traded there. Until then it's inferred from the station's economy and marked "by economy".
- **Saved:** builds live in `~/.config/ed-eng-live/ship_targets.json`.

## Load an on-foot target

Nothing on foot is loaded at first: the page opens **Load target** and asks for one. You can give it any of these:

- **An EDOMH wishlist or on-foot loadout link** (`https://link.edomh.nl/…` or `edomh://…`).
  - Every class step and new mod that appears on any of your suits or weapons from then on counts against the matching recipe. A Karma going from class 3 to 4 takes one off "Karma weapon class 3→4"; Stability turning up on any weapon takes one off "Stability".
  - The − and + buttons on each recipe adjust it by hand.
  - A loadout link becomes the same recipe counts: each item's class steps from current to target level, plus every mod not yet marked present.
- **A plan file** (`onfoot_plan.json` format): choose **Open file…** or paste the JSON.
  - A plan names specific suits and weapons and their mods, and ticks each mod off when that item shows it.
  - A plan loaded on the page is kept in `~/.config/ed-eng-live/plan.json` for next time. `--plan FILE` loads one from disk instead, and reloads it when the file changes.
- **EDOMH's text export of a wishlist:** fixed material totals with no progress tracking, useful as a check.

**Clear** goes back to no target. When a plan is loaded and you import an EDOMH link on top of it, **Use plan** switches back to the plan.

**Which engineer does a mod:**
- If the plan names engineers, the job goes to the first of them who offers that mod.
- Otherwise it goes to the engineer you're furthest along with (unlocked, then invited, then known). Ties go to the first engineer EDOMH lists.
- Class upgrades always go to stop P, Pioneer Supplies.

## Engineer unlocks

Every on-foot engineer you haven't unlocked yet counts under stop **U**, whatever the target says:

- **What each step takes:** the goods or data to hand in, or a task that takes no materials (Apex trips, conflict zones, reputation). Materials a step needs stay out of Barter away and Sell.
- **Clearing:** a step clears itself when `EngineerProgress` shows it. A "Find" step clears once the engineer is Known, an "Unlock" step once they're Unlocked. Tick it by hand if the journal hasn't caught up.
- **Steps that take any of several items** (15 of Classic Entertainment, Multimedia Entertainment or Cat Media, say): what you hold is reserved first, starting with what you have most of.
- **Plans with their own unlock list:** a plan's `unlocks` list replaces EDOMH's Colonia steps.

## How it keeps up

- **Stock:** comes from `ShipLocker.json` and `Backpack.json`, re-read whenever the game rewrites them.
- **Suit and weapon class and mods:** come from the purchase, upgrade and sale events plus every loadout event in the journals. A new mod shows up once that item appears in a loadout (equip it, or switch to a loadout that has it). Until then you can tick the job by hand.
- **Saved state:** hand ticks, the import and its counts, and a page-loaded plan live in `~/.config/ed-eng-live/`.
- **Recipe table:** an `edomh_recipes.json` next to the script overrides the built-in on-foot one.
- **Moving from On-foot Live:** on first run, settings in `~/.config/ed-onfoot-live/` are copied to `~/.config/ed-eng-live/`.

## Credits

The ship tables come from EDSY's eddb. Who engineers what comes from EDEngineer's blueprint list. The on-foot recipe table comes from EDOMH 3.13.2.

Warnings appear under the job list. They show up when an item has mods outside the plan, when an expected fitted mod is missing, or when the journal has a mod code the tracker doesn't recognise.

## License

MIT. See [LICENSE](LICENSE).
