# Langlands v3: Lean formalization of Lemmas 8.1 and 11.1

This repository contains the Lean source overlay and verification records for two lemmas of
[Jihao Liu, liuxiv:2612.0205v3](https://jihaoliu.org/abs/2612.0205v3/). They are built on the
pinned Apache-2.0 [Deicyde/Langlands](https://github.com/Deicyde/Langlands) infrastructure.
Two files, `CenterCharacters.lean` and `RationalFourierHaar.lean`, are adapted from
Deicyde/Langlands and marked as such in their headers.

**Start with [`Functoriality/LiuV3/Statements.lean`](Functoriality/LiuV3/Statements.lean).**
It quotes the paper and restates each final result, with every Lean hypothesis matched to the paper.

| Paper item | Status |
|---|---|
| Lemma 8.1 (p. 93), full statement | **proved**: `LiuV3.lemma8_1_canonical_preimages`. The preimages N_X, N_Y are constructed from the quotient map, not assumed |
| Lemma 11.1(1) (p. 147): J split reductive, G ⊂ J, center G_m^m with z ↦ (ϖ_i(z)), derived group G | **proved** on the paper's data T = G_m^m and the graph of (11.1): `LiuV3.lemma11_1_part1_of_semisimple`, for every semisimple G with a split maximal torus (the paper's G is one), in every characteristic. T_J has rank r + m. Coroot primitivity is proved in the lattice model (`isPrimitive_cocharOfG_coroot`); transporting it to J is **open** |
| Lemma 11.1(1)–(3) on the actual J, G of Dynkin type t (split simple simply connected via its root datum) | **proved**: `LiuV3.lemma11_1_actual` (characters), `lemma11_1_torusS_actual` (S ⊂ T_J a subgroup scheme, T_J ≅ S × G_m^m, S ≅ T_ad maximal in G_ad, J/Z(J) ≅ G_ad), roots and coroots of J identified (`liuRootDatumEquivJ`), every coroot of J primitive; Δ only at root-datum level (in progress) |
| Non-vacuity: SL_{r+1} (type A_r, every field) satisfies the hypothesis of `lemma11_1_actual` | **proved**: `LiuV3.SLExample.lemma11_1_actual_SL(2)` (`Lemma11_1ExampleSL.lean`); J ≅ GL_{r+1} not formalized |
| Lemma 11.1(4) | Ĵ_der simply connected **proved at group level** for every dual group of the actual J (`lemma11_1_part4_dualGroup`); surjectivity of a pinned Ĵ → Ĝ **proved as a general theorem** (`PinnedHom.injective_coordHom`), not yet applied to the actual J; kernel: torus-level exact sequence proved, group-level kernel ⊆ T̂ **open**; lattice part (X*(A) = X_*(J/G), dim A = #m) proved |
| Lemma 11.1(2)–(3): basis of X*(T_J), T_J = S × G_m^m, κ with 2κ = 2ρ∨ + ζ, the D4/E6/E7 numbers | **proved in the lattice model** (every Dynkin type). Partial bridge: the character group of the actual torus of J is the same kernel lattice (`actualEnlargementTorusCharacterIso`); its identification with the Dynkin-type data is open |

Details, the trust model and the per-item Lean names are in
[liu-v3-audit/README.md](liu-v3-audit/README.md). The development history is in
[liu-v3-audit/HISTORY.md](liu-v3-audit/HISTORY.md).

**Verification:** 458 declarations are listed in `Functoriality/LiuV3/Audit.lean`. In one
aggregate `lake env lean --trust=0` run, their transitive axioms are only `propext`,
`Classical.choice` and `Quot.sound`
([log](liu-v3-audit/replay-20261231-final/axioms-aggregate.log),
[result](liu-v3-audit/axiom-audit.txt)). `--trust=0` re-checks only the declarations
elaborated in the audited file; the full dependency closure (including the cached
Mathlib/TauCeti proofs) was additionally re-checked with `leanchecker`
([record](liu-v3-audit/replay-20261231-final/README.md)).

## Reproduce the checks

Install [Lean via elan](https://lean-lang.org/install/) and Git. From this checkout:

```bash
bash prepare-upstream.sh
cd upstream
bash liu-v3-audit/bootstrap-cache.sh
bash liu-v3-audit/verify.sh
```

The preparation script fetches the exact upstream commit and copies the overlay. The
dependency and Lean versions are pinned. Allow about 20 GB of free disk space.

## Attribution and license

Mathematical source: Jihao Liu. Project request and oversight: Haorui Li. AI-assisted formalization: OpenAI ChatGPT (Dot assistant); the exact underlying model checkpoint was not exposed. The 2026-12-31 review, tidy-up and Lemma 11.1 extension were produced with Anthropic Claude (Claude Code). Reused infrastructure: Deicyde/Langlands, TauCeti, Mathlib. See the detailed credit record above. Apache-2.0 applies to this overlay; preserve the original licenses and notices of the dependencies.

This is work in progress, not a claim of author acceptance or a proof of the entire Langlands paper.
