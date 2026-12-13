# ED Engineering Live CHANGELOG

Last updated: 20261213

---

## Released in 20261213

### Fixed: on-foot holdings counted mission items and missed the backpack
- Items a mission hands you for that mission (an Ionised Gas to sabotage with, a Micro Supercapacitor pulled from wreckage) were counted as yours, so they could be offered to barter away or sell, and once the mission took them back the target came up short. They are left out.
- The game now writes the backpack into the journal's `Backpack` event rather than `Backpack.json`, so what you carried was never counted; a `Backpack.json` left from an older game version could be counted twice. The backpack now comes from the journal's `Backpack` and `BackpackChange`, and from `Backpack.json` only where the game still leaves it there.

### Fixed: ship rolls counted at engineer rank 5
- Every grade was counted as rolled with an engineer at rank 5 (G1 one roll, G5 five). A roll moves a grade 1 / (grade + 5 − rank) of the way, so below rank 5 every grade takes more rolls and more materials than were shown, and trades planned from those needs came up short. Rolls are now counted at your rank with the engineer the work list names first, or at the grade's own rank where none is unlocked. Checked against 1,684 crafts in the journal.
- The recipes themselves were checked too: every blueprint grade and experimental crafted in the journal (153 of them) matches the built-in EDSY table, and the on-foot recipes match EDOMH's last published table.

### Changed: tables
- Kind is the first column of every table, the Barter away and Barter for tables and the recipe cards included. Every table sorts by kind, then name; clicking a column's heading sorts by it, and again reverses it, kept in the browser. Rows alternate in shade.

## Released in 20261209

### Added: screenshots in the README
- `docs/screenshots/`: the Ships and On foot tabs, the recipe cards and the Load target preview, from a made-up commander's journal.

### Added: the Copperhead
- EDSY's database refreshed to 425009901: the Copperhead (`mediumsmuggler01`) and its slots, the Manifest Scan Neutraliser, Scanner Scrambler, Emissions Sink Stabiliser, size 5 Mk II Cargo Rack and FSD Destabiliser Mine Launcher. EDOMH's names for the hull, the stabiliser and the mine launcher are mapped to the game's.

### Added: a version
- The `version` file beside `ed-eng-live.py` is its version, a `YYYYMMDD` date; `--version` prints it.
- `.gitignore` covers key material, logs, build output and editor files.

### Added: CHANGELOG.md
