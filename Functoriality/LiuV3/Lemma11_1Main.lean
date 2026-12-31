/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1TorusSAssembly
import Functoriality.LiuV3.Lemma11_1RootsJActual
import Functoriality.LiuV3.Lemma11_1DeltaActual
import Functoriality.LiuV3.Lemma11_1DeltaTorusS
import Functoriality.LiuV3.Lemma11_1DualGroupAssembly
import Functoriality.LiuV3.Lemma11_1ExampleSL
import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.SimplyLaced

/-! # Liu v3, Lemma 11.1 (pp. 146–148): main statement

Text: Liu, *Global Langlands reciprocity and functoriality over function fields*, v3
(2612.0205v3), Lemma 11.1, pp. 146–148 (`/tmp/liu_paper/lemma11_1.txt`).

> **Lemma 11.1.** Let `G` be a split, simple, simply connected group with a pinning and maximal
> torus `T_G`, and let `Δ` be a group of pinned automorphisms of `G`. Assume that `Δ = 1` if `G` is
> of type `A_{2n}`. If `Z(G) ≠ 1`, let `m` be a `Δ`-stable set of simple roots such that the
> restrictions of the fundamental weights `ϖ_i`, `i ∈ m`, generate `X^*(Z(G))`, [...] and let
> `J := (G × G_m^m)/Z(G)`, `z ∈ Z(G)` embedded as `(z, (ϖ_i(z)⁻¹)_{i∈m})`, where `Δ` acts on
> `G_m^m` by permutations. If `Z(G) = 1`, let `m := ∅` and `J := G`. (p. 146)

**Hypotheses** (`lemma11_1`). `G` split simple simply connected pinned of type `t`:
`e : PinnedSimplyConnectedOfType U hred t ht` (the root datum of `(G, T_G)` is the pinned simply
connected datum of type `t`). `m`: `ν : Fin m → Fin t.rank`, with the generation hypothesis
`hgen`. `Z(G) = 1` is the case `m = 0`. Beyond the paper: `k : Type` (universe `0`), needed only
for (4), where the upstream dual group lives over `ℂ`.

**`Δ`** (`lemma11_1_delta`) is at the level of root data and of the torus `T_J`: a subgroup
`Δ ≤ t.diagramSymmetry` with its permutation action `τΔ` on `m` (`Δ`-stability of `m`). A group-
scheme action of `Δ` on `G` or `J` is not constructed (it needs the isomorphism theorem for pinned
groups in every characteristic), see `Lemma11_1DeltaActual.lean`. The `A_{2n}` exclusion is not
needed

**Types** (`lemma11_1_types`): the remarks on `D_4, E_6, E_7, E_8, F_4, G_2` (`κ = ϱ^∨`, `n_i`,
`ζ`, and the named choices of `m`), for the actual `G`. -/
namespace LiuV3
open CategoryTheory TauCeti Derivation Lemma11_1Lattice Module Functoriality Functoriality.DualGroup
noncomputable section
variable {k : Type} [Field k] {G : _root_.CommHopfAlgCat.{0} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)

local notation "PG" => Functoriality.SplitMaximalTorus.rootDatum hred U
local notation "Jν" => liuJ G U hred (selectedWeights e ν)
local notation "IsTJ" T => SplitMaximalTorus.definingIdeal T = centralEnlargementTorusIdeal G
  (liuTorus m) (liuGraph G U hred (selectedWeights e ν)) U

/-- **Liu v3, Lemma 11.1 (1)–(4)**, pp. 146–148, for `J = (G × G_m^m)/Z(G)`. Here `TJ` (a variable
of the fields `rootsJ`, `corootsJ`, `chi`, `part4`) is a split maximal torus of `J` of rank `r + m`
cut out by `T_J`, i.e. `T_J` itself (such a `TJ` exists by `torusS.actual.part1.split`). The
paper's subtorus `S = ⋂ ker χ_j ⊂ T_J` is the group scheme `liuS e ν` (field `torusS`). -/
structure Lemma11_1 : Prop where
  /-- (1) "`J` is a split reductive group with derived group `G` and center `G_m^m`, where the
  inclusion of `Z(G)` in the center is `z ↦ (ϖ_i(z))_{i∈m}`" (p. 147), in `torusS.actual.part1`.
  (2) "The simple roots and the characters `(ϖ_i − n_i α_i, ε_i)`, `i ∈ m`, form a basis of
  `X^*(T_J)` [...] Then `T_J = S × G_m^m`, the simple roots identify `S` with a product of copies of
  `G_m`, one for each simple root, and `S` maps isomorphically to the maximal torus of `G_ad`"
  (p. 147): `S` as a group scheme, `T_ad` maximal in `G_ad`, `J/Z(J) ≅ G_ad`.
  (3) "There exists a unique cocharacter `κ` of `S` such that `⟨α_i, κ⟩ = 1` for any simple root
  `α_i`. [...] `2κ = 2ϱ^∨ + ζ` [...] `κ = ϱ^∨` if and only if `ϱ^∨ ∈ X_*(T_G)`" (p. 147). -/
  torusS : Lemma11_1TorusSActual e ν
  /-- (1)/(2), roots of `J` (p. 147, proof of (2)): the roots of `(J, TJ)` are the characters
  restricting to `(α, 0)` on `T_G × G_m^m`, `α` a root of `G`, and a base of `G` gives a base of
  `J`. -/
  rootsJ : ∀ (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k Jν))
    (TJ : SplitMaximalTorus k Jν (r + m)) (hTJ : IsTJ TJ),
    (∀ χ, χ ∈ Set.range (Functoriality.SplitMaximalTorus.rootDatum hJ TJ).root ↔
      ∃ α ∈ Set.range (PG).root,
        liuTJPullback G U hred _ (liuSCharacter G U hred _ TJ hTJ (Multiplicative.ofAdd χ)).val =
          prodCharacter α 0) ∧
    ∀ b : (PG).Base,
      let E := liuRootEquiv G U hred _ (semisimple_of_rootDatumEquiv e) hJ TJ hTJ
      LinearIndepOn ℤ (Functoriality.SplitMaximalTorus.rootDatum hJ TJ).root
          (E.symm '' (b.support : Set _)) ∧
        ∀ j, (Functoriality.SplitMaximalTorus.rootDatum hJ TJ).root j ∈
            AddSubmonoid.closure ((Functoriality.SplitMaximalTorus.rootDatum hJ TJ).root ''
              (E.symm '' (b.support : Set _))) ∨
          -(Functoriality.SplitMaximalTorus.rootDatum hJ TJ).root j ∈
            AddSubmonoid.closure ((Functoriality.SplitMaximalTorus.rootDatum hJ TJ).root ''
              (E.symm '' (b.support : Set _)))
  /-- (1) "any coroot is primitive in `X_*(T_J)`" (p. 147), for the coroots of `J` itself; the
  coroots of `J` are those of `G`, `⟨χ, α_J^∨⟩ = ⟨ρ χ, α^∨⟩`; and the root datum of `(J, TJ)` is the
  lattice model `rootDatumJ` (used in (4)). -/
  corootsJ : ∀ (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k Jν))
    (TJ : SplitMaximalTorus k Jν (r + m)) (hTJ : IsTJ TJ),
    (∀ i, Lemma11_1Lattice.IsPrimitive ((Functoriality.SplitMaximalTorus.rootDatum hJ TJ).coroot i)) ∧
    (∀ i x, (Functoriality.SplitMaximalTorus.rootDatum hJ TJ).toLinearMap x
        ((Functoriality.SplitMaximalTorus.rootDatum hJ TJ).coroot i) =
      (PG).toLinearMap (liuRootRestriction G U hred _ TJ hTJ x)
        ((PG).coroot (liuRootEquiv G U hred _ (semisimple_of_rootDatumEquiv e) hJ TJ hTJ i))) ∧
    Nonempty ((Functoriality.SplitMaximalTorus.rootDatum hJ TJ).Equiv (rootDatumJ t ht ν))
  /-- (2) "the characters `(ϖ_i − n_i α_i, ε_i)`" (p. 147): `χ_j ∈ X^*(T_J)` pulls back to
  `(ϖ_j − n_j α_j, ε_j)` on `T_G × G_m^m`, `n_j = ⌈⟨ϖ_j, ϱ^∨⟩⌉` (`ceilRho_eq_ceil_actual`). -/
  chi : ∀ (TJ : SplitMaximalTorus k Jν (r + m)) (hTJ : IsTJ TJ) (j : Fin m),
    liuTJPullback G U hred _ (liuSCharacter G U hred _ TJ hTJ
        (Multiplicative.ofAdd (liuTJChi e ν TJ hTJ j))).val =
      prodCharacter (selectedWeights e ν j - ceilRho t ht ν j • actualSimpleRoot e (ν j))
        (Finsupp.single ⟨j⟩ 1)
  /-- (4) "The dual group `Ĵ` has a simply connected derived group, and `Ĵ → Ĝ` is surjective. The
  kernel `A` of `Ĵ → Ĝ` is a central torus with character group `X_*(J/G)` and `dim A = #m`"
  (p. 147). -/
  part4 : ∃ (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k Jν))
      (TJ : SplitMaximalTorus k Jν (r + m)) (hTJ : IsTJ TJ),
      (∀ (Jd : DualGroup (liuAbsJ e ν hJ TJ hTJ)) (Gd : DualGroup (liuAbsG e)),
        HasSimplyConnectedDerivedGroup (FiniteTypeCommHopfAlgCat.of ℂ Jd.coord) ∧
        Nonempty (PinnedHom (liuAbsHom e ν hJ TJ hTJ) Jd Gd) ∧
        ∀ φ : PinnedHom (liuAbsHom e ν hJ TJ hTJ) Jd Gd,
          (Function.Injective φ.coordHom.hom ∧ φ.coordHom.hom.toAlgHom.toRingHom.FaithfullyFlat) ∧
          (CommHopfAlgCat.kernelHopfIdeal φ.coordHom).IsCentral ∧
          CommHopfAlgCat.IsShortExact φ.coordHom (PinnedHom.torusHom Jd ≫ _root_.CommHopfAlgCat.ofHom
            (MonoidAlgebra.mapDomainBialgHom ℂ
              (PinnedHom.cokerMap (liuAbsHom e ν hJ TJ hTJ)).toMultiplicative)) ∧
          ringKrullDim (Jd.coord ⧸ (CommHopfAlgCat.kernelHopfIdeal φ.coordHom).toIdeal) = m) ∧
      (liuDualHom e ν hJ TJ hTJ).weightMap = (liuRootRestriction G U hred _ TJ hTJ).toIntLinearMap ∧
      (∃ ψ : ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ TJ hTJ).coweightMap)
          ≃ₗ[ℤ] Dual ℤ (LinearMap.ker (liuRootRestriction G U hred _ TJ hTJ).toIntLinearMap),
        ∀ y x, ψ (Submodule.Quotient.mk y) x =
          (Functoriality.SplitMaximalTorus.rootDatum hJ TJ).toLinearMap x y) ∧
      Module.Free ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸
        LinearMap.range (liuDualHom e ν hJ TJ hTJ).coweightMap) ∧
      Module.finrank ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸
        LinearMap.range (liuDualHom e ν hJ TJ hTJ).coweightMap) = m

/-- **Liu v3, Lemma 11.1 (1)–(4)**, pp. 146–148, from the paper's hypotheses: `G` split simple
simply connected pinned of type `t` (`e`) and the `ϖ_i`, `i ∈ m`, generating `X^*(Z(G))` (`hgen`). -/
theorem lemma11_1 (hgen : LiuGenerates G U (selectedWeights e ν)) : Lemma11_1 e ν where
  torusS := lemma11_1_torusS_actual e ν hgen
  rootsJ _ TJ hTJ := ⟨mem_range_rootDatum_root_liuJ G U hred _ (semisimple_of_rootDatumEquiv e) _ TJ hTJ,
    fun b ↦ liuRootBase G U hred _ (semisimple_of_rootDatumEquiv e) _ TJ hTJ b⟩
  corootsJ hJ TJ hTJ := ⟨isPrimitive_coroot_liuJ e ν hJ TJ hTJ hgen,
    toLinearMap_coroot_liuJ G U hred _ (semisimple_of_rootDatumEquiv e) hJ TJ hTJ,
    ⟨liuRootDatumEquivJ e ν hJ TJ hTJ⟩⟩
  chi TJ hTJ := pullback_liuTJChi e ν TJ hTJ
  part4 := lemma11_1_part4 hgen

variable (Δ : Subgroup (Equiv.Perm (Fin t.rank))) (hΔ : Δ ≤ t.diagramSymmetry)
  (τΔ : Δ →* Equiv.Perm (Fin m)) (hτΔ : ∀ (δ : Δ) k, ν (τΔ δ k) = (δ : Equiv.Perm (Fin t.rank)) (ν k))

/-- **The `Δ`-clauses of Liu v3, Lemma 11.1** (root-datum and torus level). `Δ` is a group of
diagram symmetries (`hΔ`) acting on the `Δ`-stable `m` by `τΔ`. For every split maximal torus `TJ`
of `J` cut out by `T_J`, `Δ` acts faithfully on the root datum of `(J, TJ)` (`liuDeltaAutHom`). -/
structure Lemma11_1Delta : Prop where
  /-- (2) "`∆` permutes the simple roots" (p. 147), and the action is faithful. -/
  simpleRoots : ∀ hJ (TJ : SplitMaximalTorus k Jν (r + m)) (hTJ : IsTJ TJ),
    Function.Injective (liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ) ∧
    ∀ δ i, (liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).indexEquiv
        ((liuRootEquiv G U hred _ (semisimple_of_rootDatumEquiv e) hJ TJ hTJ).symm
          (actualSimpleIndex e i)) =
      (liuRootEquiv G U hred _ (semisimple_of_rootDatumEquiv e) hJ TJ hTJ).symm
        (actualSimpleIndex e ((δ : Equiv.Perm _) i))
  /-- (2) "and permutes the characters `(ϖ_i − n_i α_i, ε_i)`" (p. 147). -/
  chi : ∀ hJ (TJ : SplitMaximalTorus k Jν (r + m)) (hTJ : IsTJ TJ) δ j,
    (liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv (liuTJChi e ν TJ hTJ j) =
      liuTJChi e ν TJ hTJ (τΔ δ j)
  /-- (1)/(11.1) "`∆` acts on `G_m^m` by permutations" (p. 146) and `G ⊂ J` is `Δ`-equivariant. -/
  restrictions : ∀ hJ (TJ : SplitMaximalTorus k Jν (r + m)) (hTJ : IsTJ TJ) δ x,
    liuRootRestriction G U hred _ TJ hTJ ((liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv x) =
      (actualDiagramAutHom e ⟨δ, hΔ δ.2⟩).weightEquiv (liuRootRestriction G U hred _ TJ hTJ x) ∧
    liuCoordEquiv m (liuCenterCharRestriction G U hred _ TJ hTJ
        ((liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv x)) =
      liuCoordEquiv m (liuCenterCharRestriction G U hred _ TJ hTJ x) ∘ (τΔ δ).symm
  /-- (2) "`T_J = S × G_m^m` compatibly with `∆`" (p. 147), on characters and on the subgroup
  scheme `S ⊂ T_J` (its ideal is `Δ`-stable). -/
  product : (∀ hJ (TJ : SplitMaximalTorus k Jν (r + m)) (hTJ : IsTJ TJ) δ x,
      restrictionEquiv t ht ν (liuSLatticeEquiv e ν TJ hTJ
        ((liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv x)) =
      (deltaOnS (hΔ δ.2) (hτΔ δ) (restrictionEquiv t ht ν (liuSLatticeEquiv e ν TJ hTJ x)).1,
        (restrictionEquiv t ht ν (liuSLatticeEquiv e ν TJ hTJ x)).2 ∘ (τΔ δ).symm)) ∧
    ∀ δ : Δ, (liuSIdeal e ν).toIdeal.map (liuDeltaTJ e ν (hΔ δ.2) (hτΔ δ)).hom =
      (liuSIdeal e ν).toIdeal
  /-- (3) "`κ` [...] is fixed by `∆`" (p. 147). -/
  kappa : ∀ hJ (TJ : SplitMaximalTorus k Jν (r + m)) (hTJ : IsTJ TJ) δ x,
    liuTJKappa e ν TJ hTJ ((liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv x) =
      liuTJKappa e ν TJ hTJ x

/-- **Liu v3, Lemma 11.1, the clauses on `Δ`** (pp. 146–147), at root-datum and torus level. -/
theorem lemma11_1_delta : Lemma11_1Delta e ν Δ hΔ τΔ hτΔ where
  simpleRoots hJ TJ hTJ := ⟨liuDeltaAutHom_injective e ν hJ TJ hTJ Δ hΔ τΔ hτΔ,
    liuDelta_simpleIndex e ν hJ TJ hTJ Δ hΔ τΔ hτΔ⟩
  chi hJ TJ hTJ := liuDelta_liuTJChi e ν hJ TJ hTJ Δ hΔ τΔ hτΔ
  restrictions hJ TJ hTJ δ x := ⟨liuRootRestriction_liuDelta e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ x,
    liuCenterCharRestriction_liuDelta e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ x⟩
  product := ⟨fun hJ TJ hTJ ↦ restrictionEquiv_liuDelta e ν hJ TJ hTJ Δ hΔ τΔ hτΔ,
    fun δ ↦ map_liuSIdeal_liuDeltaTJ e ν (hΔ δ.2) (hτΔ δ)⟩
  kappa hJ TJ hTJ := liuTJKappa_liuDelta e ν hJ TJ hTJ Δ hΔ τΔ hτΔ

/-! ### The type-specific remarks of Lemma 11.1(3) and of the choice of `m` (pp. 146–148) -/

variable (U hred) in
/-- **The remarks of Liu v3, Lemma 11.1, on the types `D_4`, `E_6`, `E_7`, `E_8`, `F_4`, `G_2`**, for
the actual `G` (of the given type via `e`). "One can take for `m` the pair of end nodes exchanged by
the diagram automorphism in type `E_6`, the minuscule node in type `E_7`, and the three outer nodes
in type `D_4`" (pp. 146–147): these `m` satisfy the generation hypothesis and are stable under all
diagram symmetries. (3): "`κ = ϱ^∨` if and only if `ϱ^∨ ∈ X_*(T_G)`. This is the case in the types
`D_4, E_6, E_8, F_4`, and `G_2`. For the sets `m` named above, we have `n_i = 3` in type `D_4`,
`n_i = 8` in type `E_6`, and `n_i = 14` in type `E_7`, and in type `E_7` the cocharacter `ζ` is the
inclusion of the center" (p. 147). Here `n_j = ⌈⟨ϖ_j, 2ϱ^∨⟩ / 2⌉` for the actual pairing. -/
structure Lemma11_1Types : Prop where
  /-- `ϱ^∨ ∈ X_*(T_G)` and `κ = ϱ^∨` in types `D_4, E_6, E_8, F_4, G_2` (any `m`). -/
  kappa_eq_rhoCheck : ∀ (t : DynkinType) (ht : t.Valid) (e : PinnedSimplyConnectedOfType U hred t ht)
      {m : ℕ} (ν : Fin m → Fin t.rank),
      (t = .D 4 ∨ t = .E6 ∨ t = .E8 ∨ t = .F4 ∨ t = .G2) →
      ∃ y, (2 : ℤ) • y = actualTwoRhoCheck e ∧ liuKappa e ν = liuCocharOfG G U hred _ y
  /-- `ϱ^∨ ∉ X_*(T_G)` in type `E_7` (so `κ ≠ ϱ^∨`, `kappa_eq_iff`). -/
  rhoCheck_not_mem_E7 : ∀ (ht : DynkinType.E7.Valid) (e : PinnedSimplyConnectedOfType U hred _ ht),
    ¬ ∃ y, (2 : ℤ) • y = actualTwoRhoCheck e
  /-- `D_4`, `m` the three outer nodes: generation, `n_i = 3`, stability. -/
  D4 : ∀ (ht : (DynkinType.D 4).Valid) (e : PinnedSimplyConnectedOfType U hred _ ht),
    LiuGenerates G U (selectedWeights e outerD4) ∧
    (∀ j, ⌈((PG).toLinearMap (selectedWeights e outerD4 j) (actualTwoRhoCheck e) : ℚ) / 2⌉ = 3) ∧
    ∀ σ ∈ (DynkinType.D 4).diagramSymmetry, ∀ j, ∃ j', outerD4 j' = σ (outerD4 j)
  /-- `E_6`, `m` the two exchanged end nodes: generation, `n_i = 8`, stability. -/
  E6 : ∀ (ht : DynkinType.E6.Valid) (e : PinnedSimplyConnectedOfType U hred _ ht),
    LiuGenerates G U (selectedWeights e endsE6) ∧
    (∀ j, ⌈((PG).toLinearMap (selectedWeights e endsE6 j) (actualTwoRhoCheck e) : ℚ) / 2⌉ = 8) ∧
    ∀ σ ∈ DynkinType.E6.diagramSymmetry, ∀ j, ∃ j', endsE6 j' = σ (endsE6 j)
  /-- `E_7`, `m` the minuscule node: generation, `n_i = 14`, `ζ = 1`, stability. -/
  E7 : ∀ (ht : DynkinType.E7.Valid) (e : PinnedSimplyConnectedOfType U hred _ ht),
    LiuGenerates G U (selectedWeights e minusculeE7) ∧
    (∀ j, ⌈((PG).toLinearMap (selectedWeights e minusculeE7 j) (actualTwoRhoCheck e) : ℚ) / 2⌉ = 14) ∧
    zeta _ ht minusculeE7 = (fun _ ↦ 1) ∧
    ∀ σ ∈ DynkinType.E7.diagramSymmetry, ∀ j, ∃ j', minusculeE7 j' = σ (minusculeE7 j)

theorem lemma11_1_types : Lemma11_1Types U hred where
  kappa_eq_rhoCheck t ht e m ν h := by
    have hr : ∃ r, (2 : ℤ) • r = twoRhoCheck t ht := by
      rcases h with rfl | rfl | rfl | rfl | rfl
      exacts [rhoCheck_mem.1 ht, rhoCheck_mem.2.1 ht, rhoCheck_mem.2.2.1 ht,
        rhoCheck_mem.2.2.2.1 ht, rhoCheck_mem.2.2.2.2 ht]
    obtain ⟨r, hr⟩ := hr
    refine ⟨e.coweightEquiv r, by rw [← map_zsmul, hr]; rfl, ?_⟩
    rw [liuCocharOfG_coweightEquiv, liuKappa, kappa_eq_cocharOfG t ht ν hr]
  rhoCheck_not_mem_E7 ht e := by
    rintro ⟨y, hy⟩
    refine rhoCheck_not_mem_E7 ht ⟨e.coweightEquiv.symm y, ?_⟩
    rw [← map_zsmul, hy]
    exact e.coweightEquiv.symm_apply_apply _
  D4 ht e := ⟨liuGenerates_D4 e, fun j ↦ (ceilRho_eq_ceil_actual e outerD4 j).symm.trans (ceilRho_D4 ht j),
    by
      change ∀ σ : Equiv.Perm (Fin 4), σ ∈ (DynkinType.D 4).diagramSymmetry →
        ∀ j, ∃ j', outerD4 j' = σ (outerD4 j)
      intro σ hσ j
      have h2 : σ 2 = 2 := DynkinType.mem_diagramSymmetry_D4_iff.1 hσ
      have hne : σ (outerD4 j) ≠ 2 := fun h ↦ by
        have := σ.injective (h.trans h2.symm)
        fin_cases j <;> simp [outerD4] at this
      generalize σ (outerD4 j) = x at hne ⊢
      fin_cases x
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, absurd rfl hne, ⟨2, rfl⟩]⟩
  E6 ht e := ⟨liuGenerates_E6 e, fun j ↦ (ceilRho_eq_ceil_actual e endsE6 j).symm.trans (ceilRho_E6 ht j),
    fun σ hσ j ↦ by
      rcases DynkinType.mem_diagramSymmetry_E6_iff.1 hσ with rfl | rfl
      · exact ⟨j, rfl⟩
      · exact ⟨Equiv.swap 0 1 j, endsE6_graphPerm j⟩⟩
  E7 ht e := ⟨liuGenerates_E7 e, fun j ↦ (ceilRho_eq_ceil_actual e minusculeE7 j).symm.trans (ceilRho_E7 ht j),
    zeta_E7 ht, fun σ hσ j ↦ by
      rw [DynkinType.diagramSymmetry_E7_eq_bot, Subgroup.mem_bot] at hσ
      exact ⟨j, by rw [hσ]; rfl⟩⟩

/-- **Lemma 11.1 for `G = SL_2`** over any field `k : Type`, `T_G` diagonal, `m` the single node. -/
example (k : Type) [Field k] :
    Lemma11_1 (SLExample.pinnedSimplyConnectedOfType_SL (SLExample.reductive_SL k 1) le_rfl)
      (SLExample.firstNode 1 le_rfl) :=
  lemma11_1 _ _ (liuGenerates_of_sup_eq_top _ (SLExample.sup_eq_top_A le_rfl _))

end
end LiuV3

#print axioms LiuV3.lemma11_1
#print axioms LiuV3.lemma11_1_delta
#print axioms LiuV3.lemma11_1_types
