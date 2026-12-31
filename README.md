# Langlands v3 — Lean formalization of Lemmas 8.1 and 11.1

This repository contains the independently developed Lean source overlay and verification records for two lemmas of [Jihao Liu, liuxiv:2612.0205v3](https://jihaoliu.org/abs/2612.0205v3/), built on the pinned Apache-2.0 [Deicyde/Langlands](https://github.com/Deicyde/Langlands) infrastructure.

**Status (checkpoint 08, 2026-12-31):** 175 listed declarations checked with Lean `--trust=0`; their transitive axiom sets use only `propext`, `Classical.choice`, and `Quot.sound`.

- **Lemma 8.1:** `LiuV3.lemma8_1_canonical_preimages` proves the nonvanishing implication for genuine adelic quotient integrals and constructs the two preimage sequences from the original quotient map. Independent semantic review against the paper and author acceptance remain pending.
- **Lemma 11.1:** the actual central graph quotient is smooth, geometrically connected and reductive in arbitrary characteristic. Its scheme-theoretic center and derived group are identified with the original supplementary torus and simple group respectively, and the image of the chosen product torus is proved split. Maximality of that torus, the actual root datum, cocharacter and dual-group conclusions remain **in progress**.

## Reproduce the checks

The repository is a source overlay, rather than a mirror of the entire upstream project. Install [Lean via elan](https://lean-lang.org/install/) and Git. From this checkout:

```bash
bash prepare-upstream.sh
cd upstream
bash liu-v3-audit/bootstrap-cache.sh
bash liu-v3-audit/verify.sh
```

The preparation script fetches the exact upstream commit and copies the overlay. The dependency and Lean versions are pinned. Allow approximately 20 GB of free disk space; the full audit closure may require more. The aggregate verification script is provided for independent reproduction; the latest reported results were individual strict module checks, not a fresh clean run of the entire aggregate audit.

- [Detailed paper-to-Lean correspondence and credits](liu-v3-audit/README.md)
- [Latest checkpoint](liu-v3-audit/CHECKPOINT08.md)
- [Lemma 8.1 checkpoint](liu-v3-audit/CHECKPOINT06.md)
- [Axiom audit](liu-v3-audit/axiom-audit.txt)
- [Canonical root-exchange theorem](Functoriality/LiuV3/CanonicalRootExchange.lean)
- [Reductivity of the enlargement](Functoriality/LiuV3/CentralGraphReductivity.lean)
- [Center](Functoriality/LiuV3/CentralGraphCenter.lean), [derived group](Functoriality/LiuV3/CentralGraphDerived.lean), [split torus image](Functoriality/LiuV3/CentralGraphTorus.lean)

## Attribution and license

Mathematical source: Jihao Liu. Project request and oversight: Haorui Li. AI-assisted formalization: OpenAI ChatGPT (Dot assistant); the exact underlying model checkpoint was not exposed. Reused infrastructure: Deicyde/Langlands, TauCeti, Mathlib. See the detailed credit record above. Apache-2.0 applies to this overlay; preserve the original licenses and notices of the dependencies.

This is work in progress, not a claim of author acceptance or a proof of the entire Langlands paper.
