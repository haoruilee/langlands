# Fresh aggregate replay, 2026-12-31

In a fresh pinned checkout produced by `prepare-upstream.sh` (Deicyde/Langlands
f87adee, Lean v4.38.0-rc2, Mathlib 3b556f8, TauCeti cfcbe3f) after
`bootstrap-cache.sh` (exit 0, i.e. tested end to end):

- `lake build Functoriality.LiuV3.Audit`: `Build completed successfully (18245 jobs)`, exit 0;
  all 64 imported Functoriality modules built locally; warnings are linter-only; no
  errors and no `declaration uses 'sorry'`.
- `lake env lean --trust=0 Functoriality/LiuV3/Audit.lean`: exit 0, 175 rows
  (`axioms-aggregate.log`).
- `python3 liu-v3-audit/audit.py axioms-aggregate.log`: PASS, 175 declarations
  (`audit.out`). Axioms: propext and Quot.sound (175), Classical.choice (174; not
  used by `LiuV3.enlargementCharacterEquiv`).

The only source difference from the replayed tree is a docstring in
`SchemeRootExchange.lean` (same line count). Imported Mathlib/TauCeti `.olean`
files came from the upstream caches. Additionally, the full dependency closure of
the 175 declarations was exported with `leanexport` and re-checked by
`leanchecker --from-export`: "Lean default kernel accepts the solution", exit 0
(`leanchecker.out`); the export contains exactly the axioms propext,
Classical.choice and Quot.sound.
This is an axiom audit only; it does not certify that the Lean statements
match the paper (see the semantic notes in ../README.md).
