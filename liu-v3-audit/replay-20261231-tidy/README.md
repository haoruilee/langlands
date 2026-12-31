# Aggregate replay after the readability tidy-up, 2026-12-31

Run in the pinned upstream checkout (Deicyde/Langlands f87adee, Lean v4.38.0-rc2,
Mathlib 3b556f8, TauCeti cfcbe3f), with the overlay as described in ../HISTORY.md
("tidy-up"):

- `LAKE_ARTIFACT_CACHE=true lake build Functoriality.LiuV3.Audit`:
  `Build completed successfully (18114 jobs)`, exit 0. Warnings are linter-only;
  there are no errors and no `declaration uses 'sorry'`.
- `lake env lean --trust=0 Functoriality/LiuV3/Audit.lean > axioms-aggregate.log`: exit 0,
  170 rows, no warnings or errors.
- `python3 liu-v3-audit/audit.py axioms-aggregate.log`: PASS, 170 declarations
  (`audit.out`, identical to `../axiom-audit.txt`). Axioms: propext and Quot.sound (170),
  Classical.choice (169; not used by `LiuV3.enlargementCharacterEquiv`).

`axiom-audit.txt` was regenerated deliberately from this run. With the previous
180-name record, `audit.py` correctly failed, listing the 24 removed declarations
(see ../HISTORY.md). No `leanchecker` replay was run for this tree; the
`leanchecker` record in ../replay-20261231 covers the earlier 175-declaration set.
