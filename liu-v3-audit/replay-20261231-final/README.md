# Aggregate replay of the 247-declaration tree, 2026-12-31

Pinned checkout from `prepare-upstream.sh` + `bootstrap-cache.sh` (Deicyde/Langlands f87adee,
Lean v4.38.0-rc2, Mathlib 3b556f8, TauCeti cfcbe3f), after the tidy-up and the Lemma 11.1
extension (`Lemma11_1Geometry*.lean`, `Lemma11_1Lattice*.lean`), merged with checkpoint 10
(`CentralGraphTorusMaximal.lean`, `ActualTorusCharacters.lean`).

- `LAKE_ARTIFACT_CACHE=true lake build Functoriality.LiuV3.Audit`: `Build completed successfully`, exit 0.
- `lake env lean --trust=0 Functoriality/LiuV3/Audit.lean`: exit 0, 247 rows (`axioms-aggregate.log`).
- `python3 liu-v3-audit/audit.py axioms-aggregate.log`: PASS, 247 declarations (`audit.out`,
  copied to `../axiom-audit.txt`).
- Full dependency closure re-checked by the kernel: `leanexport Functoriality.LiuV3.Audit -- <the
  247 names>` (123437 declarations, all 247 audited names present; the only axioms in the export
  are `propext`, `Classical.choice`, `Quot.sound`), then `leanchecker --from-export`:
  "Lean default kernel accepts the solution", exit 0 (`leanchecker.out`).

This certifies the proofs and their axioms only. Whether the statements match the paper is a
separate, semantic question; see `../README.md` for the status and caveats of each item.
