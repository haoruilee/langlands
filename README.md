# Langlands v3: Lean formalization of Lemmas 8.1 and 11.1

This repository contains the Lean source overlay and verification records for two lemmas of
[Jihao Liu, liuxiv:2612.0205v3](https://jihaoliu.org/abs/2612.0205v3/). They are built on the
pinned Apache-2.0 [Deicyde/Langlands](https://github.com/Deicyde/Langlands) infrastructure.
Two files, `CenterCharacters.lean` and `RationalFourierHaar.lean`, are adapted from
Deicyde/Langlands and marked as such in their headers.

**Start with [`Functoriality/LiuV3/Lemma11_1Main.lean`](Functoriality/LiuV3/Lemma11_1Main.lean)**
(one structure and one theorem for all of Lemma 11.1, with each field quoting the paper) and
[`Functoriality/LiuV3/Statements.lean`](Functoriality/LiuV3/Statements.lean) (a guided tour of every
final result, with each Lean hypothesis matched to the paper).

| Paper item | Status |
|---|---|
| Lemma 8.1 (p. 93), full statement | **proved**: `LiuV3.lemma8_1_canonical_preimages`. The preimages N_X, N_Y are constructed from the quotient map, not assumed |
| Lemma 11.1(1)–(4) (pp. 146–148), all clauses, for the actual J = (G × G_m^m)/Z(G) | **proved**: `LiuV3.lemma11_1 e ν hgen`. Hypotheses: G split simple simply connected of Dynkin type t (via its root datum, `e`), and the ϖ_i generate X^*(Z(G)) (`hgen`). (1) J split reductive, center G_m^m, derived group G, the roots and coroots of J, every coroot primitive; (2) S = ⋂ ker χ_i as a subgroup scheme, T_J ≅ S × G_m^m, S ≅ G_m^rank, S ≅ T_ad maximal in G_ad, J/Z(J) ≅ G_ad; (3) κ with 2κ = 2ρ∨ + ζ; (4) for all dual groups, Ĵ_der simply connected, Ĵ → Ĝ surjective with central torus kernel A, X^*(A) = X_*(J/G), dim A = #m |
| Lemma 11.1, Δ-clauses | **proved**: `lemma11_1_delta` (root data) and `lemma11_1_delta_group`: given Δ acting on G compatibly with T_G, the induced action on J makes G ⊂ J, G_m^m ⊂ J, T_J, S and T_J ≅ S × G_m^m equivariant |
| Lemma 11.1, type-specific remarks (D4, E6, E7, E8, F4, G2) | **proved** for the actual G: `lemma11_1_types` |
| Non-vacuity | **proved**: SL_{r+1} (type A_r, any field) satisfies the hypotheses; `lemma11_1` is instantiated for SL_2 (J ≅ GL_2 itself not formalized) |

Generalizations and encodings (all disclosed in the docstrings): the field k is arbitrary but in
`Type` (universe 0, needed by upstream `DualGroup`); the dual groups are over ℂ; ν may repeat nodes;
the paper's "Δ = 1 in type A_{2n}" is not needed; X_*(J/G) is the dual of the characters of T_J
trivial on T_G; the pinning of G is used only through its torus and base.

Details, the trust model and the per-item Lean names are in
[liu-v3-audit/README.md](liu-v3-audit/README.md). The development history is in
[liu-v3-audit/HISTORY.md](liu-v3-audit/HISTORY.md).

**Verification:** 551 declarations are listed in `Functoriality/LiuV3/Audit.lean`. In one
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
