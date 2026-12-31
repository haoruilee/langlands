/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1ActualAssembly
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Root.Adjoint
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Reductive.Over

/-! # Liu v3, Lemma 11.1, p. 146: the hypothesis on `G` is satisfied by `SL_{r+1}`

The main hypothesis of `LiuV3.lemma11_1_actual` is `PinnedSimplyConnectedOfType U hred t ht`: an
isomorphism from the root datum of the actual group `(G, T_G)`
(`Functoriality.SplitMaximalTorus.rootDatum`: roots = nontrivial weights of `T_G` on `Lie G`,
coroots read off from the Weyl group over `k̄`) to Tau Ceti's pinned simply connected root datum of
type `t`. This file shows that it is not vacuous: `G = SL_{r+1}` over any field `k`, with its
diagonal torus `T_G` (Tau Ceti's `SpecialLinear.splitMaximalTorus`), satisfies it for `t = A_r`.

* Roots. Tau Ceti computes the nontrivial adjoint weights of the diagonal torus of `SL_{r+1}`:
  they are the roots `ε_a - ε_b` of `SpecialLinear.diagonalRootDatum`
  (`SpecialLinear.range_ofAdd_diagonalRootDatum_root_eq_nontrivialAdjointWeights`), and
  `SpecialLinear.diagonalRootDatumEquiv` identifies that datum with the pinned simply connected
  datum of type `A_r`.
* Coroots. The coroots of the actual root datum are defined through the Weyl group; they are not
  computed in Tau Ceti. We show that over `ℤ` a finite root pairing whose roots span a subgroup of
  finite index has its coroots determined by its roots and pairing (`coroot_eq_of_root_eq`), so
  the two data agree.

Main results:
* `pinnedSimplyConnectedOfType_SL`: an explicit `PinnedSimplyConnectedOfType` for `SL_{r+1}`,
  type `A_r`, every `r ≥ 1`, every field.
* `sup_eq_top_A`: in type `A_r` the first fundamental weight generates `X^*(T_G)/Q`, the paper's
  generation hypothesis on `m` (`m` = the first node).
* `lemma11_1_actual_SL`, `lemma11_1_actual_SL2`: Lemma 11.1(1)–(3) for `G = SL_{r+1}` (resp.
  `SL_2`), `m` = the first node; here `J = (SL_{r+1} × G_m)/μ_{r+1}` (which is `GL_{r+1}`; this
  identification is not formalized). -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
universe u

section CorootUniqueness
variable {ι ι' M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.IsTorsionFree ℤ M]
  [Finite ι]

/-- Over `ℤ`, two finite root pairings on the same lattices with the same pairing and the same
roots (reindexed by `σ`) have the same coroots, provided the roots span a subgroup of finite index
(`d • M ⊆ rootSpan`). This is the uniqueness of the reflection in a root preserving a finite
spanning set (`Module.Dual.eq_of_preReflection_mapsTo'`), plus torsion-freeness of `ℤ`. -/
theorem coroot_eq_of_root_eq (P : RootPairing ι ℤ M N) (Q : RootPairing ι' ℤ M N)
    (he : P.toLinearMap = Q.toLinearMap) (σ : ι ≃ ι') (hr : ∀ i, P.root i = Q.root (σ i))
    {d : ℤ} (hd : d ≠ 0) (hspan : ∀ x, d • x ∈ P.rootSpan ℤ) (i : ι) :
    P.coroot i = Q.coroot (σ i) := by
  have hrange : Set.range Q.root = Set.range P.root := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨σ.symm j, by rw [hr, Equiv.apply_symm_apply]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨σ j, (hr j).symm⟩
  have hg₁ : Q.coroot' (σ i) (P.root i) = 2 := by rw [hr]; exact Q.root_coroot_two (σ i)
  have hg₂ : Set.MapsTo (Module.preReflection (P.root i) (Q.coroot' (σ i)))
      (Set.range P.root) (Set.range P.root) := by
    rw [← hrange, hr]
    exact Q.mapsTo_reflection_root (σ i)
  have key := Module.Dual.eq_of_preReflection_mapsTo' (Set.finite_range P.root)
    (Submodule.subset_span (Set.mem_range_self i)) (P.root_coroot_two i)
    (P.mapsTo_reflection_root i) hg₁ hg₂
  have hfg : P.coroot' i = Q.coroot' (σ i) := by
    ext x
    have h := LinearMap.congr_fun key ⟨d • x, hspan x⟩
    simp only [LinearMap.dualMap_apply, Submodule.subtype_apply, map_zsmul, smul_eq_mul] at h
    exact mul_left_cancel₀ hd h
  apply (LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective
  change P.coroot' i = P.toLinearMap.flip (Q.coroot (σ i))
  rw [hfg, he]

end CorootUniqueness

namespace SLExample
open SpecialLinear DynkinType

noncomputable section
variable (k : Type u) [Field k] (r : ℕ)

/-- `SL_{r+1}` is reductive over every field (Tau Ceti). -/
theorem reductive_SL :
    reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (r + 1))) :=
  reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k (r + 1)

variable {k r} (hred :
  reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (coordinateHopfAlgebra k (r + 1))))

/-- The actual root datum of `(SL_{r+1}, T_G)`, abbreviated. -/
local notation "Ract" => Functoriality.SplitMaximalTorus.rootDatum hred (splitMaximalTorus k r)

/-- Nontrivial adjoint weights of `T_G` ↔ ordered pairs `(a, b)` of distinct matrix indices
(Tau Ceti's `diagonalRootIndexEquivNontrivialAdjointWeights`, for `T_G = splitMaximalTorus`). -/
def rootIndexEquiv : SplitTorus.CoordinateRootIndex (Fin (r + 1)) ≃
    Derivation.nontrivialAdjointWeights (splitMaximalTorus k r).coordinateMap.hom :=
  diagonalRootIndexEquivNontrivialAdjointWeights (R := k)

theorem coe_rootIndexEquiv (p : SplitTorus.CoordinateRootIndex (Fin (r + 1))) :
    ((rootIndexEquiv (k := k) p : Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) =
      Multiplicative.ofAdd ((diagonalRootDatum.{u} r).root p) :=
  rfl

/-- The root of the actual datum at a nontrivial adjoint weight is the root of
`diagonalRootDatum` at the corresponding ordered pair of matrix indices. -/
theorem actual_root_eq (α) :
    (Ract).root α = (diagonalRootDatum.{u} r).root (rootIndexEquiv.symm α) := by
  rw [Functoriality.SplitMaximalTorus.rootDatum_root]
  conv_lhs => rw [← (rootIndexEquiv (k := k)).apply_symm_apply α]
  rw [coe_rootIndexEquiv]
  rfl

variable (hr : 1 ≤ r)
include hr

/-- `det(A) • X^*(T) ⊆ Q` for the actual datum of `SL_{r+1}`: its roots span a subgroup of
finite index. Transported from the lattice model (`det_smul_mem_rootLattice`). -/
theorem det_smul_mem_actual_rootSpan (x : ULift.{u} (Fin r) →₀ ℤ) :
    (A r).cartanMatrix.det • x ∈ (Ract).rootSpan ℤ := by
  let e := diagonalRootDatumEquiv.{u} r
  have hQ : (diagonalRootDatum.{u} r).rootSpan ℤ ≤ (Ract).rootSpan ℤ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨rootIndexEquiv (k := k) p, ?_⟩
    rw [actual_root_eq, Equiv.symm_apply_apply]
  have hmap : ((typeASimplyConnectedRootDatum r).rootSpan ℤ).map e.toHom.weightMap ≤
      (diagonalRootDatum.{u} r).rootSpan ℤ := by
    refine Submodule.map_span_le _ _ _ |>.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [RootPairing.Hom.root_weightMap_apply]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hdet : (A r).cartanMatrix.det • e.weightEquiv.symm x ∈
      (typeASimplyConnectedRootDatum r).rootSpan ℤ :=
    det_smul_mem_rootLattice (A r) (valid_A.mpr hr) (e.weightEquiv.symm x)
  refine hQ (hmap ⟨_, hdet, ?_⟩)
  rw [map_zsmul, ← RootPairing.Equiv.weightEquiv_apply, LinearEquiv.apply_symm_apply]

/-- **The actual root datum of `SL_{r+1}` is `diagonalRootDatum`**: identity on the lattices,
nontrivial adjoint weights ↔ ordered pairs of distinct matrix indices. -/
def actualEquivDiagonal : (Ract).Equiv (diagonalRootDatum.{u} r) where
  weightMap := LinearMap.id
  coweightMap := LinearMap.id
  indexEquiv := (rootIndexEquiv (k := k)).symm
  weight_coweight_transpose := by
    ext y x
    simp [Functoriality.SplitMaximalTorus.rootDatum_toLinearMap, diagonalRootDatum_toLinearMap]
  root_weightMap := by
    ext α : 1
    simp only [LinearMap.id_coe, Function.comp_apply, id_eq]
    exact actual_root_eq hred α
  coroot_coweightMap := by
    ext p : 1
    simp only [LinearMap.id_coe, Function.comp_apply, id_eq, Equiv.symm_symm]
    have : Finite (Derivation.nontrivialAdjointWeights (splitMaximalTorus k r).coordinateMap.hom) :=
      Finite.of_equiv _ (rootIndexEquiv (k := k))
    have := coroot_eq_of_root_eq (Ract) (diagonalRootDatum.{u} r)
      (by rw [Functoriality.SplitMaximalTorus.rootDatum_toLinearMap, diagonalRootDatum_toLinearMap])
      (rootIndexEquiv (k := k)).symm (actual_root_eq hred)
      (DynkinType.isFiniteType_cartanMatrix (A r)).det_ne_zero
      (det_smul_mem_actual_rootSpan hred hr)
      (rootIndexEquiv (k := k) p)
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  bijective_weightMap := Function.bijective_id
  bijective_coweightMap := Function.bijective_id

/-- **Non-vacuity of the hypothesis of Lemma 11.1.** `SL_{r+1}` over any field, with its diagonal
torus, is pinned simply connected of type `A_r` in the sense of `PinnedSimplyConnectedOfType`. -/
def pinnedSimplyConnectedOfType_SL :
    PinnedSimplyConnectedOfType (splitMaximalTorus k r) hred (A r) (valid_A.mpr hr) :=
  (RootPairing.Equiv.symm _ _ (diagonalRootDatumEquiv.{u} r)).comp (actualEquivDiagonal hred hr)

theorem nonempty_pinnedSimplyConnectedOfType_SL :
    Nonempty (PinnedSimplyConnectedOfType (splitMaximalTorus k r) hred (A r) (valid_A.mpr hr)) :=
  ⟨pinnedSimplyConnectedOfType_SL hred hr⟩

end

/-! ### `G = SL_{r+1}`, type `A_r`, `m` = the first node -/

/-- The first node of `A_r` (Bourbaki numbering `1`, index `0`). -/
def firstNode (r : ℕ) (hr : 1 ≤ r) : Fin 1 → Fin (A r).rank := fun _ ↦ ⟨0, hr⟩

/-- Rows of the Cartan matrix of `A_r`: `α_{n+1} = 2ϖ_{n+1} - ϖ_n - ϖ_{n+2}`. -/
private theorem cartanA_row_succ {r : ℕ} (n : ℕ) (h : n + 2 < r) :
    (Pi.single (⟨n + 2, h⟩ : Fin r) 1 : Fin r → ℤ) =
      2 • Pi.single (⟨n + 1, by omega⟩ : Fin r) 1 - Pi.single (⟨n, by omega⟩ : Fin r) 1 -
        CartanMatrix.A r ⟨n + 1, by omega⟩ := by
  funext l
  simp only [Pi.sub_apply, Pi.smul_apply]
  simp only [CartanMatrix.A, Matrix.of_apply, Pi.single_apply, Fin.ext_iff, nsmul_eq_mul,
    Nat.cast_ofNat]
  split_ifs <;> omega

/-- Row `0` of the Cartan matrix of `A_r`: `α_0 = 2ϖ_0 - ϖ_1`. -/
private theorem cartanA_row_zero {r : ℕ} (h : 1 < r) :
    (Pi.single (⟨1, h⟩ : Fin r) 1 : Fin r → ℤ) =
      2 • Pi.single (⟨0, by omega⟩ : Fin r) 1 - CartanMatrix.A r ⟨0, by omega⟩ := by
  funext l
  simp only [Pi.sub_apply, Pi.smul_apply]
  simp only [CartanMatrix.A, Matrix.of_apply, Pi.single_apply, Fin.ext_iff, nsmul_eq_mul,
    Nat.cast_ofNat]
  split_ifs <;> (try simp only [or_false] at *) <;> omega

/-- In type `A_r`, `ϖ_1` generates `X^*(T_G)/Q = ℤ/(r+1)`, i.e. `X^*(Z(SL_{r+1})) =
X^*(μ_{r+1})` (Liu v3, Lemma 11.1, p. 146, hypothesis on `m`):
by induction, `ϖ_{j+1} = 2ϖ_j - ϖ_{j-1} - α_j`. -/
theorem sup_eq_top_A {r : ℕ} (hr : 1 ≤ r) (ht : (A r).Valid) :
    rootLattice _ ht ⊔ (weightMap _ (firstNode r hr)).range = ⊤ := by
  set S := rootLattice _ ht ⊔ (weightMap _ (firstNode r hr)).range
  have hα (i) : simpleRoot (A r) ht i ∈ S :=
    le_sup_left (a := rootLattice _ ht) (simpleRoot_mem _ ht i)
  have h0 : (Pi.single (⟨0, hr⟩ : Fin (A r).rank) 1 : Fin (A r).rank → ℤ) ∈ S := by
    refine le_sup_right (a := rootLattice _ ht) ⟨fun _ ↦ 1, ?_⟩
    rw [weightMap_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, fundamentalWeight]
    rfl
  have key : ∀ n (h : n < r),
      (Pi.single (⟨n, h⟩ : Fin (A r).rank) 1 : Fin (A r).rank → ℤ) ∈ S ∧
      ∀ h' : n + 1 < r,
        (Pi.single (⟨n + 1, h'⟩ : Fin (A r).rank) 1 : Fin (A r).rank → ℤ) ∈ S := by
    intro n
    induction n with
    | zero =>
      intro h
      refine ⟨h0, fun h' ↦ ?_⟩
      have hmem := S.sub_mem (S.nsmul_mem h0 2) (hα ⟨0, hr⟩)
      rw [simpleRoot_eq, cartanMatrix_A] at hmem
      convert hmem using 1
      exact cartanA_row_zero h'
    | succ n ih =>
      intro h
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      refine ⟨h₂ h, fun h' ↦ ?_⟩
      have hmem := S.sub_mem (S.sub_mem (S.nsmul_mem (h₂ h) 2) h₁) (hα ⟨n + 1, h⟩)
      rw [simpleRoot_eq, cartanMatrix_A] at hmem
      convert hmem using 1
      exact cartanA_row_succ n h'
  rw [eq_top_iff]
  intro μ _
  rw [← Finset.univ_sum_single μ]
  refine AddSubgroup.sum_mem _ fun j _ ↦ ?_
  rw [show Pi.single j (μ j) = (μ j) • (Pi.single j 1 : Fin (A r).rank → ℤ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]]
  exact AddSubgroup.zsmul_mem _ (key j.val j.isLt).1 (μ j)

/-- **Liu v3, Lemma 11.1(1)–(3) for `G = SL_{r+1}`**, `r ≥ 1`, over any field `k`, `T_G` the
diagonal torus, `m` = the first node of `A_r`: the conclusions hold for
`J = (SL_{r+1} × G_m)/μ_{r+1}` (which is `GL_{r+1}`; this identification is not formalized). -/
theorem lemma11_1_actual_SL (k : Type u) [Field k] {r : ℕ} (hr : 1 ≤ r) :
    Lemma11_1Actual (pinnedSimplyConnectedOfType_SL (reductive_SL k r) hr) (firstNode r hr) :=
  lemma11_1_actual _ _ (liuGenerates_of_sup_eq_top _ (sup_eq_top_A hr _))

/-- **Liu v3, Lemma 11.1(1)–(3) for `G = SL_2`** over any field `k`, `T_G` the diagonal torus,
`m` = the single node of `A_1` (`Z(SL_2) = μ_2`, and `ϖ` generates `X^*(μ_2) = ℤ/2`): the
conclusions hold for `J = (SL_2 × G_m)/μ_2` (which is `GL_2`; not formalized). -/
theorem lemma11_1_actual_SL2 (k : Type u) [Field k] :
    Lemma11_1Actual (pinnedSimplyConnectedOfType_SL (reductive_SL k 1) le_rfl)
      (firstNode 1 le_rfl) :=
  lemma11_1_actual_SL k le_rfl

end SLExample
end LiuV3

#print axioms LiuV3.coroot_eq_of_root_eq
#print axioms LiuV3.SLExample.pinnedSimplyConnectedOfType_SL
#print axioms LiuV3.SLExample.nonempty_pinnedSimplyConnectedOfType_SL
#print axioms LiuV3.SLExample.lemma11_1_actual_SL2
#print axioms LiuV3.SLExample.sup_eq_top_A
#print axioms LiuV3.SLExample.lemma11_1_actual_SL
