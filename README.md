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
| Lemma 11.1(1) (p. 147): J split reductive, G ⊂ J, center G_m^m with z ↦ (ϖ_i(z)), derived group G | **proved** on the paper's data T = G_m^m and the graph of (11.1): `LiuV3.lemma11_1_part1`. Hypotheses on G: semisimple, perfect, split maximal torus (the paper's G satisfies them; not formalized). Rank of T_J is r + m **proved** separately in `ActualTorusRank.lean` (checkpoint 12). **Open:** coroots primitive |
| Lemma 11.1(2)–(3): basis of X*(T_J), T_J = S × G_m^m, κ with 2κ = 2ρ∨ + ζ, the D4/E6/E7 numbers | **proved in the lattice model** (every Dynkin type). Partial bridge: the character group of the actual torus of J is the same kernel lattice (`actualEnlargementTorusCharacterIso`); the actual root lattice is identified with the root span of the actual root datum and its transport along a root-datum isomorphism is verified (`ActualRootLatticeBridge.lean`); the Dynkin-type identification and actual shifted splitting are open |
| Lemma 11.1(4): dual group | lattice part (X*(A) = X_*(J/G), dim A = #m) proved; the dual group itself **open** |

Details, the trust model and the per-item Lean names are in
[liu-v3-audit/README.md](liu-v3-audit/README.md). The development history is in
[liu-v3-audit/HISTORY.md](liu-v3-audit/HISTORY.md).

**Verification:** 237 declarations are now listed in `Functoriality/LiuV3/Audit.lean`.
The user's 231-declaration aggregate strict replay and full dependency closure
re-check with `leanchecker` are preserved
([record](liu-v3-audit/replay-20261231-final/README.md)).
The six additional declarations of [checkpoint 12](liu-v3-audit/CHECKPOINT12.md)
passed individual `lake env lean --trust=0` checks and Lake builds.
The [combined log](liu-v3-audit/axioms.log) and
[allowlist result](liu-v3-audit/axiom-audit.txt) use only
`propext`, `Classical.choice` and `Quot.sound`.
The full dependency closure of the six additions has not been independently replayed.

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
