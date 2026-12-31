# Liu v3 Lemmas 8.1 and 11.1: correspondence, trust model and reproduction

Target: Jihao Liu, [liuxiv:2612.0205v3](https://jihaoliu.org/abs/2612.0205v3/), Lemma 8.1
(p. 93) and Lemma 11.1 (pp. 146–148); version 3, 531 pages. The paper is not
redistributed here. This is a source overlay onto
[Deicyde/Langlands](https://github.com/Deicyde/Langlands), not a formalization of the
whole paper. **Read [`Functoriality/LiuV3/Statements.lean`](../Functoriality/LiuV3/Statements.lean)
first.** It quotes the paper and restates every final result with its hypotheses explained.
The history of the development is in [HISTORY.md](HISTORY.md).

## Status per paper item

| Paper item | Status | Lean |
|---|---|---|
| **8.1** (root exchange), full statement | **proved**; independent semantic review and author acceptance pending | `lemma8_1_canonical_preimages` = `Statements.lemma8_1` |
| 8.1: N_X, N_Y are the preimages of X, Y | proved (constructed, not assumed; inverse image on all algebra-valued points) | `preimage_exact`, `preimage_points` |
| 8.1: the measures du on [N_X], [N_Y] | proved to exist uniquely | `existsUnique_vectorExtension_adelicQuotientProbability` |
| **11.1 (1)** on the paper's data (T = G_m^m, z ↦ (z, (ϖ_i(z)⁻¹))): J reductive and **split** (the image of T_G × G_m^m is a split **maximal** torus of rank r + m), G ⊂ J and G_m^m ⊂ J closed, center = G_m^m with Z(G) ∋ z ↦ (ϖ_i(z)), derived group = G; any characteristic | **proved**, with hypotheses G semisimple with a split maximal torus (implied by the paper's split simple simply connected G) | `lemma11_1_part1_of_semisimple` (`Lemma11_1Perfect.lean`) |
| D(G) = G for every semisimple G with a split maximal torus, every characteristic (removes the perfectness hypothesis) | **proved** | `derivedDefiningIdeal_eq_bot_of_semisimple` |
| 11.1 (1): the torus image S is self-centralizing, C_J(S) = S as subgroup schemes | proved (checkpoint 10, generic) | `centralEnlargementTorus_selfCentralizing` |
| 11.1 (1): any coroot is primitive in X_*(T_J) | **proved in the lattice model** (all coroots, via Weyl conjugacy to simple coroots and the free cokernel); transport to the group scheme J **open** | `isPrimitive_cocharOfG_coroot` (`Lemma11_1LatticePrimitive.lean`) |
| 11.1 (1), generic building blocks (arbitrary G, T, χ : Z(G) → T) | proved | `centralEnlargement_{reductive,centerIso,derivedIso,graph_relation}`, `centralEnlargementTorus_splitMaximal` |
| **11.1 (2)**: simple roots and χ_i = (ϖ_i − n_i α_i, ε_i) form a basis of X*(T_J), permuted by Δ; T_J = S × G_m^m compatibly with Δ; S ≅ maximal torus of G_ad | **proved in the lattice model** (any Dynkin type, simply connected root datum; X*(S) := X*(T_J)/⟨χ_i⟩) | `Lemma11_1Lattice.lean`: `characterBasis`, `deltaAct_characterBasis`, `restrictionEquiv_deltaOn`, `adjointEquiv` |
| **11.1 (3)**: unique Δ-fixed κ, 2κ = 2ρ∨ + ζ, κ = ρ∨ ⇔ ρ∨ ∈ X_*(T_G); D4 n_i = 3, E6 n_i = 8, E7 n_i = 14 and ζ = inclusion of the center; ρ∨ ∈ X_*(T_G) in types D4, E6, E8, F4, G2 | **proved in the lattice model** | `existsUnique_kappa`, `kappa_deltaOn`, `two_smul_kappa`, `two_smul_kappa_eq_iff`; `Lemma11_1LatticeCases.lean` |
| **11.1 (4)**: X*(A) = X_*(J/G), dim A = #m | **lattice part proved** | `cokerEquiv`, `free_coker`, `finrank_coker` (`Lemma11_1LatticeDual.lean`) |
| Bridge, root lattice: the root lattice of the actual center is the root span of the actual root datum `SplitMaximalTorus.rootDatum`, transported along root-datum isomorphisms | proved (checkpoint 12) | `actualRootLattice_toAddSubgroup_eq_rootSpan`, `actualRootLattice_mem_iff_of_rootDatumEquiv` |
| Bridge: the lattice model equals the character lattice of the actual T_J ⊂ J | **partial** (checkpoint 10): O(S) ≅ k[ker ρ] with ρ(x, m) = q(x) q(W(m))⁻¹ for the actual torus image S, i.e. X*(S) is the kernel lattice used by the lattice model; identifying X*(T_G), W and Q with the Dynkin-type weight lattice, fundamental weights and root lattice is **open** | `actualEnlargementTorusCharacterIso(_comp)` |

| **11.1 (1)–(3) on the actual J** for G with root datum ≅ the simply connected one of Dynkin type t | **proved**: characters (`lemma11_1_actual`); S as a closed subgroup scheme, T_J ≅ S × G_m^m, S ≅ T_ad, T_ad split maximal in G_ad, J/Z(J) ≅ G_ad (`lemma11_1_torusS_actual`); roots/coroots of J = images of G's, `(rootDatum J).Equiv rootDatumJ`, coroots of J primitive (`Lemma11_1RootsJ*.lean`). Δ: root-datum level only (pending merge) | `Lemma11_1ActualAssembly.lean`, `Lemma11_1TorusSAssembly.lean`, `Lemma11_1RootsJCorootActual.lean` |
| **Non-vacuity**: SL_{r+1} with diagonal torus satisfies `PinnedSimplyConnectedOfType` (type A_r, any field) | **proved** (J ≅ GL_{r+1} not formalized) | `SLExample.lemma11_1_actual_SL(2)` (`Lemma11_1ExampleSL.lean`) |
| **11.1 (4)**: Ĵ_der simply connected | **proved at group level** for every `Jd : DualGroup D`, D any absolute root datum of the actual J | `lemma11_1_part4_dualGroup` (`Lemma11_1DualGroupSC.lean`) |
| 11.1 (4): Ĵ → Ĝ surjective, kernel central torus A, X*(A) = X_*(J/G), dim A = #m | surjectivity: **general theorem** (injective coweight map ⇒ faithfully flat), not yet applied to the actual J; kernel: torus-level exact sequence and centrality of T_C ⊆ ker proved, ker ⊆ T̂ **open**; lattice model proved | `PinnedHom.injective_coordHom`, `torus_isShortExact`, `isShortExact_of_le_kernel` (`Lemma11_1DualGroupSurj/Kernel.lean`), `lemma11_1_part4_rootDatum` |

"Lattice model" means the statements are about X*(T_G) = ℤ^rank (fundamental-weight
coordinates of the simply connected root datum of a Dynkin type) and
X*(T_J) = {(μ, e) : μ − Σ e_k ϖ_k ∈ Q}; they are not yet connected to the group scheme J of
`lemma11_1_part1`. The relation of `IsSimpleAlgebraicGroup` (used only by the generic derived-group building
block) to the paper's split simple simply connected G is not formalized; the assembled theorem
does not use it.

## How 8.1 is formalized (review notes)

* F is a global function field (`IsGlobalFunctionField k F`, k its exact constant field),
  and 𝔸 is the full restricted product over all places. The paper's "linear algebraic group
  G" is any finite-type affine group scheme, which is more general. Points carry the
  standard adelic topology.
* "Connected F-split unipotent" (N, N′) is `SplitGaFiltered`, an iterated extension of
  copies of G_a in the category of affine group schemes. N/N′ = X ⊕ Y is a scheme-theoretic
  short exact sequence with X = Spec Sym(MX) and Y = Spec Sym(MY).
* N_X, N_Y are the scheme-theoretic preimages O(N)/(I·O(N)), constructed from the single
  quotient map. Their exact sequences, inclusions and squares are theorems.
* χ consists of continuous characters of N_X(𝔸) and N_Y(𝔸), trivial on rational points,
  that agree on N′(𝔸). Hypothesis (i) is in conditional form ("if the commutator is i(n), then
  χ(n) = ψ(b(a,b))"), which is equivalent because the commutator always lifts
  (`vectorQuotient_commutator_lifts`) and N′(𝔸) → N(𝔸) is injective. Hypothesis (ii) is
  surjectivity of β onto (F^r →ₗ F), the one-sided condition, with no perfect pairing.
  Hypothesis (iii) and the conclusion are integrals over N_X(𝔸)/N_X(F) with u = x.out⁻¹,
  for any invariant probability measure (which is unique).
* V needs no translation stability. Each f is left G(F)-invariant and right invariant under
  a compact open subgroup.

## Trust model

* **Acceptance policy.** The final declarations must quantify over the actual objects and
  give the original conclusions with no extra mathematical hypotheses. Their axioms must be
  only `propext`, `Classical.choice` and `Quot.sound`: no `sorryAx`, no custom axioms, and
  no proof obligations hidden in structure fields. A passing axiom audit is **necessary but
  not sufficient**: the statements also need semantic review against the paper. No claim of
  publication or author acceptance is made.
* **What the audit checks.** `lake env lean --trust=0 Functoriality/LiuV3/Audit.lean`
  re-elaborates and kernel-checks the declarations of the audited file and prints the
  transitive axioms of the 458 listed declarations. Proofs in imported `.olean` files
  (Mathlib, TauCeti, the overlay's own modules) are not re-checked by this command. The
  full dependency closure of the 458 declarations was additionally re-checked with
  `leanchecker` ([replay-20261231-final](replay-20261231-final/README.md)).
* **`audit.py`** rejects error lines, `sorry`, any axiom outside the allowlist in any printed
  axiom list, and any listed declaration without an audit row. It also fails if a
  declaration pinned in `axiom-audit.txt` was dropped from `Audit.lean`. Lean's exit code is
  checked by `verify.sh` (`pipefail`).
* **Scope of the upstream project.** The upstream project contains unrelated `sorry`s
  (e.g. `Main.lean`, `ExceptionalRoots`). They are not in the import closure of
  `Audit.lean`, and only that closure is built.

## Reproduction

```bash
bash prepare-upstream.sh          # in the overlay checkout: clones the pinned upstream, copies the overlay
cd upstream
bash liu-v3-audit/bootstrap-cache.sh   # optional: fetch only the needed Mathlib/TauCeti caches
bash liu-v3-audit/verify.sh            # checks pins, builds, runs the --trust=0 audit and audit.py
```

`verify.sh` checks that upstream, Mathlib and TauCeti are at the pinned revisions and
unmodified. It builds only `Functoriality.LiuV3.Audit`, then runs
`lake env lean --trust=0 Functoriality/LiuV3/Audit.lean` and
`python3 liu-v3-audit/audit.py`. Allow about 20 GB of disk; never update the manifest.
Pins: Deicyde/Langlands `f87adee19535a35624028a8eb037f29617cfff54`; Lean
`leanprover/lean4:v4.38.0-rc2`; Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`; TauCeti
`cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`.

Records: `axiom-audit.txt` (the current allowlist result, regenerated from the latest
aggregate run), [replay-20261231-final](replay-20261231-final/README.md) (aggregate run and `leanchecker`
run of the current 247-declaration tree), [replay-20261231-tidy](replay-20261231-tidy/)
(the 170-declaration tree after the tidy-up), [replay-20261231](replay-20261231/README.md) (fresh-checkout replay
and `leanchecker` run of the earlier 175-declaration set), and the historical per-checkpoint
logs (`checkpoint01-axioms.log`, `checkpointNN-logs/`, `axioms.log`; see HISTORY.md).

## Prior work and pins

Existing abstract versions were checked before starting:
[Goldbach root exchange](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/59b8250cc2ef01dbe2e266d785c78417141bd206/lean/Conjectures/LanglandsBridges/V28Part1RationalRootExchange.lean)
and [Goldbach central enlargement](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/59b8250cc2ef01dbe2e266d785c78417141bd206/lean/Conjectures/LanglandsBridges/V211Part1CentralEnlargementRootData.lean).
They use abstract groups/averaging or coordinate lattices rather than the
complete algebraic group objects and adelic setup. Their results are credited
as prior work, not copied or represented as these new proofs.

## Credit and license

Mathematical source: Jihao Liu. Project request and oversight: Haorui Li.
Formalization assistance: OpenAI ChatGPT (Dot assistant); the exact
underlying model checkpoint is not exposed in this session and is not
asserted. The 2026-12-31 review, tidy-up, `Statements.lean` and the
`Lemma11_1Geometry*`/`Lemma11_1Lattice*` files were produced with Anthropic Claude
(Claude Code), under the same oversight.
Deicyde/Langlands, TauCeti and Mathlib developers are credited for the
reused infrastructure; their licenses and copyright notices must be
preserved. Apache-2.0 applies to the overlay; prior work remains under
its respective license. Final contributor credit to be agreed together.
