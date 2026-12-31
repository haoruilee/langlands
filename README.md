# Langlands v3 — Lean formalization of Lemmas 8.1 and 11.1

This repository contains the Lean source overlay (two files, `CenterCharacters.lean` and `RationalFourierHaar.lean`, are adapted from Deicyde/Langlands and marked as such in their headers) and verification records for two lemmas of [Jihao Liu, liuxiv:2612.0205v3](https://jihaoliu.org/abs/2612.0205v3/), built on the pinned Apache-2.0 [Deicyde/Langlands](https://github.com/Deicyde/Langlands) infrastructure.

**Status (checkpoint 10, 2026-12-31):** 192 listed declarations checked with Lean `--trust=0`: 17 in the checkpoint-01 aggregate run of `Audit.lean`, and 175 in per-module `lake env lean --trust=0` runs whose logs are concatenated in `liu-v3-audit/axioms.log`. A fresh single aggregate replay of the checkpoint-08 set of 175 on 2026-12-31 also passes ([replay record](liu-v3-audit/replay-20261231/README.md)); the 17 new declarations have not yet been included in that full-closure replay. Their transitive axiom sets use only `propext`, `Classical.choice`, and `Quot.sound`. The `--trust=0` runs re-check only declarations elaborated in the audited file; the checkpoint-08 2026-12-31 replay additionally re-checked the dependency closure of those 175 (including cached Mathlib/TauCeti proofs) with `leanchecker`.

- **Lemma 8.1:** `LiuV3.lemma8_1_canonical_preimages` proves the nonvanishing implication for genuine adelic quotient integrals and constructs the two preimage sequences from the original quotient map. Independent semantic review against the paper and author acceptance remain pending.
- **Lemma 11.1:** the central graph quotient J = (G × T)/Z(G) is formalized generically, for an arbitrary group G, supplementary group T and closed immersion Z(G) → T (the paper's T = G_m^m with the fundamental-weight characters is not yet instantiated). Under the respective hypotheses, J is proved smooth, geometrically connected and reductive in arbitrary characteristic, its scheme-theoretic center is the image of T, its derived group is G (for G simple in the sense of `IsSimpleAlgebraicGroup`), and the image of the chosen product torus is a split torus. Checkpoint 10 derives the canonical center restriction (discharging the checkpoint-09 compatibility input) and identifies the actual torus-image coordinate algebra with the group algebra of the annihilating character lattice; it proves scheme-theoretic self-centralization. No single assembled declaration states Lemma 11.1(1) yet. Geometric maximality of that torus, the actual root datum, cocharacter and dual-group conclusions remain **in progress**.

## Reproduce the checks

The repository is a source overlay, rather than a mirror of the entire upstream project. Install [Lean via elan](https://lean-lang.org/install/) and Git. From this checkout:

```bash
bash prepare-upstream.sh
cd upstream
bash liu-v3-audit/bootstrap-cache.sh
bash liu-v3-audit/verify.sh
```

The preparation script fetches the exact upstream commit and copies the overlay. The dependency and Lean versions are pinned. Allow approximately 20 GB of free disk space; the full audit closure may require more. The aggregate verification script is provided for independent reproduction; a fresh clean aggregate run of the checkpoint-08 set passed on 2026-12-31 (see the replay record); the new checkpoint-09 and checkpoint-10 declarations have passed individual strict checking.

- [Detailed paper-to-Lean correspondence and credits](liu-v3-audit/README.md)
- [Latest checkpoint](liu-v3-audit/CHECKPOINT10.md)
- [Lemma 8.1 checkpoint](liu-v3-audit/CHECKPOINT06.md)
- [Axiom audit](liu-v3-audit/axiom-audit.txt)
- [Canonical root-exchange theorem](Functoriality/LiuV3/CanonicalRootExchange.lean)
- [Reductivity of the enlargement](Functoriality/LiuV3/CentralGraphReductivity.lean)
- [Actual torus characters](Functoriality/LiuV3/ActualTorusCharacters.lean), [self-centralizer](Functoriality/LiuV3/CentralGraphTorusMaximal.lean)
- [Product-torus graph exactness](Functoriality/LiuV3/CentralGraphTorusExact.lean)
- [Center](Functoriality/LiuV3/CentralGraphCenter.lean), [derived group](Functoriality/LiuV3/CentralGraphDerived.lean), [split torus image](Functoriality/LiuV3/CentralGraphTorus.lean)

## Attribution and license

Mathematical source: Jihao Liu. Project request and oversight: Haorui Li. AI-assisted formalization: OpenAI ChatGPT (Dot assistant); the exact underlying model checkpoint was not exposed. Reused infrastructure: Deicyde/Langlands, TauCeti, Mathlib. See the detailed credit record above. Apache-2.0 applies to this overlay; preserve the original licenses and notices of the dependencies.

This is work in progress, not a claim of author acceptance or a proof of the entire Langlands paper.
