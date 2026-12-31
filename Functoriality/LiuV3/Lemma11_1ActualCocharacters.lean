/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1Actual
import Functoriality.LiuV3.Lemma11_1LatticePrimitive

/-! # Liu v3, Lemma 11.1(1) (coroots) and (3), pp. 147–148, on the actual torus `T_J`

> (1) [...] any coroot is primitive in `X_*(T_J)`.
> (3) There exists a unique cocharacter `κ` of `S` such that `⟨α_i, κ⟩ = 1` for any simple root
> `α_i`. [...] `2κ = 2ϱ^∨ + ζ`, where `ζ : G_m → G_m^m` is the cocharacter whose `i`-th coordinate
> is `0` if `⟨ϖ_i, ϱ^∨⟩ ∈ ℤ` and `1` otherwise. In particular, `κ = ϱ^∨` iff `ϱ^∨ ∈ X_*(T_G)`.

`X_*(T_J) := Module.Dual ℤ X^*(T_J)` (the cocharacters of a split torus are the dual lattice of its
characters), with `X^*(T_J)` the actual character group of `Lemma11_1Actual.lean`.
* `liuCocharOfG ϖ λ`: the image in `X_*(T_J)` of a cocharacter `λ ∈ X_*(T_G)` of the actual `G`,
  `a ↦ ⟨x, λ⟩` with `x` the `X^*(T_G)`-weight of `a` and the pairing of the actual root datum of
  `G`. The coroots of `J` are the images of the coroots of `G` (they lie in `X_*(T_G) ⊂ X_*(T_J)`),
  so the paper's clause (1) is `isPrimitive_liuCocharOfG_coroot`.
* `liuCocharOfCenter ϖ ζ`: the image of a cocharacter `ζ ∈ ℤ^m` of the centre `G_m^m`.
* A cocharacter of `S = ⋂ ker χ_j` is a cocharacter of `T_J` killing every `χ_j`.
* `actualTwoRhoCheck e = 2ϱ^∨`, the sum of the positive coroots of `G` for the pinned base
  (`actualTwoRhoCheck_eq_sum`); `ζ` is `Lemma11_1Lattice.zeta` (`zeta_eq_zero_iff_rhoPairing`).
`Δ` is in `Lemma11_1Delta*.lean`. -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}

local notation "P" => Functoriality.SplitMaximalTorus.rootDatum hred U

variable (G U hred) in
/-- `X_*(T_G) → X_*(T_J)`, `λ ↦ (a ↦ ⟨x(a), λ⟩)`, `x(a)` the `X^*(T_G)`-weight of `a`. -/
def liuCocharOfG (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)) :
    (ULift.{u} (Fin r) → ℤ) →ₗ[ℤ] Module.Dual ℤ (Additive (LiuTorusCharacters G U hred ϖ)) :=
  ((LinearMap.fst ℤ _ _).comp (liuCharacterWeights G U hred ϖ).toIntLinearMap).dualMap ∘ₗ
    (P).toLinearMap.flip

variable (G U hred) in
/-- `X_*(G_m^m) = ℤ^m → X_*(T_J)`, `ζ ↦ (a ↦ ⟨w(a), ζ⟩)`, `w(a)` the `ℤ^m`-weight of `a`. -/
def liuCocharOfCenter (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)) (ζ : Fin m → ℤ) :
    Module.Dual ℤ (Additive (LiuTorusCharacters G U hred ϖ)) :=
  (AddMonoidHom.mk' (fun a ↦ liuCoordEquiv m (liuCharacterWeights G U hred ϖ a).2 ⬝ᵥ ζ)
    fun a b ↦ by simp [add_dotProduct]).toIntLinearMap

variable {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)

local notation "XJ" => Additive (LiuTorusCharacters G U hred (selectedWeights e ν))

/-- Cocharacters of `T_J` versus the lattice model, by duality along `liuCharacterEquiv`. -/
def liuCocharEquiv : Module.Dual ℤ (characterLattice t ht ν) ≃ₗ[ℤ] Module.Dual ℤ XJ :=
  (liuCharacterEquiv e ν).toIntLinearEquiv.dualMap

theorem liuCocharOfG_coweightEquiv (y : Fin t.rank → ℤ) :
    liuCocharOfG G U hred _ (e.coweightEquiv y) = liuCocharEquiv e ν (cocharOfG t ht ν y) := by
  ext a
  change (P).toLinearMap (liuCharacterWeights G U hred _ a).1 (e.coweightEquiv y) = _
  rw [← RootPairing.Equiv.toLinearMap_weightEquiv, liuCharacterWeights_eq,
    LinearEquiv.apply_symm_apply]
  rfl

theorem liuCocharOfCenter_eq (z : Fin m → ℤ) :
    liuCocharOfCenter G U hred _ z = liuCocharEquiv e ν (cocharOfCenter t ht ν z) := by
  ext a
  change liuCoordEquiv m (liuCharacterWeights G U hred _ a).2 ⬝ᵥ z = _
  rw [liuCharacterWeights_eq, AddEquiv.apply_symm_apply]
  rfl

/-- **Liu v3, Lemma 11.1(1), p. 147: any coroot is primitive in `X_*(T_J)`.** For every root `α`
of the actual root datum of `G`, the image of the coroot `α^∨` in `X_*(T_J)` is not a nontrivial
integer multiple. `hm` is the paper's generation hypothesis (`liuGenerates_of_sup_eq_top`). -/
theorem isPrimitive_liuCocharOfG_coroot (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤)
    (α : Derivation.nontrivialAdjointWeights U.coordinateMap.hom) :
    IsPrimitive (liuCocharOfG G U hred (selectedWeights e ν) ((P).coroot α)) := by
  have hα : (P).coroot α = e.coweightEquiv ((t.simplyConnectedRootDatum ht).coroot (e.indexEquiv α)) := by
    rw [RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply,
      Equiv.symm_apply_apply]
  rw [hα, liuCocharOfG_coweightEquiv]
  exact (isPrimitive_cocharOfG_coroot hm _).map (liuCocharEquiv e ν).toAddEquiv

/-- `2ϱ^∨ ∈ X_*(T_G)` for the actual `G`. -/
def actualTwoRhoCheck : ULift.{u} (Fin r) → ℤ := e.coweightEquiv (twoRhoCheck t ht)

/-- `2ϱ^∨` is the sum of the positive coroots of `G` (positive for the pinned base). -/
theorem actualTwoRhoCheck_eq_sum :
    actualTwoRhoCheck e = ∑ i ∈ posRootsFinset (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht),
      (P).coroot (e.indexEquiv.symm i) := by
  rw [actualTwoRhoCheck, twoRhoCheck, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply]

/-- `⟨ϖ_j, 2ϱ^∨⟩` computed in the actual root datum of `G` is the lattice-model value. -/
theorem pairing_selectedWeights_actualTwoRhoCheck (j : Fin m) :
    (P).toLinearMap (selectedWeights e ν j) (actualTwoRhoCheck e) = twoRhoCheck t ht (ν j) := by
  rw [actualTwoRhoCheck, ← RootPairing.Equiv.toLinearMap_weightEquiv, selectedWeights,
    LinearEquiv.apply_symm_apply, DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply,
    fundamentalWeight, single_dotProduct, one_mul]

/-- **`n_j = ⌈⟨ϖ_j, ϱ^∨⟩⌉` in actual terms** (Liu v3, Lemma 11.1(2)): `n_j = (c + 1)/2` with
`c = ⟨ϖ_j, 2ϱ^∨⟩` the pairing of the actual root datum of `G`; it is `⌈c/2⌉` (`ceilRho_eq_ceil`). -/
theorem ceilRho_eq_actual (j : Fin m) :
    ceilRho t ht ν j = ((P).toLinearMap (selectedWeights e ν j) (actualTwoRhoCheck e) + 1) / 2 := by
  rw [pairing_selectedWeights_actualTwoRhoCheck, ceilRho]

theorem ceilRho_eq_ceil_actual (j : Fin m) :
    ceilRho t ht ν j = ⌈((P).toLinearMap (selectedWeights e ν j) (actualTwoRhoCheck e) : ℚ) / 2⌉ := by
  rw [pairing_selectedWeights_actualTwoRhoCheck, ceilRho_eq_ceil, rhoPairing]

/-- **`ζ_j` in actual terms** (Liu v3, Lemma 11.1(3)): `ζ_j = ⟨ϖ_j, 2ϱ^∨⟩ mod 2`, i.e. `0` iff
`⟨ϖ_j, ϱ^∨⟩ ∈ ℤ` (`zeta_eq_zero_iff_rhoPairing`). -/
theorem zeta_eq_actual (j : Fin m) :
    zeta t ht ν j = (P).toLinearMap (selectedWeights e ν j) (actualTwoRhoCheck e) % 2 := by
  rw [pairing_selectedWeights_actualTwoRhoCheck, zeta]

/-- The cocharacter `κ` of `S`. -/
def liuKappa : Module.Dual ℤ XJ := liuCocharEquiv e ν (kappa t ht ν)

/-- **Liu v3, Lemma 11.1(3), p. 147: `κ` exists and is unique**: there is a unique cocharacter of
`T_J` that is `1` on the simple roots and `0` on the `χ_j` (i.e. a cocharacter of `S` with
`⟨α_i, κ⟩ = 1`), namely `liuKappa`. -/
theorem existsUnique_liuKappa :
    ∃! c : Module.Dual ℤ XJ, (∀ i, c (liuCharacterBasis e ν (.inl i)) = 1) ∧
      ∀ j, c (liuCharacterBasis e ν (.inr j)) = 0 := by
  have hκ (j) : liuKappa e ν (liuCharacterBasis e ν j) = kappa t ht ν (characterBasis t ht ν j) := by
    rw [liuKappa, liuCocharEquiv, LinearEquiv.dualMap_apply, AddEquiv.coe_toIntLinearEquiv,
      liuCharacterEquiv_liuCharacterBasis]
  refine ⟨liuKappa e ν, ⟨fun i ↦ by rw [hκ, kappa_inl], fun j ↦ by rw [hκ, kappa_inr]⟩,
    fun c hc ↦ (liuCharacterBasis e ν).ext fun x ↦ ?_⟩
  rcases x with i | j
  · rw [hc.1, hκ, kappa_inl]
  · rw [hc.2, hκ, kappa_inr]

/-- `κ` is `1` on the simple roots and `0` on the `χ_j`. -/
theorem liuKappa_spec :
    (∀ i, liuKappa e ν (liuCharacterBasis e ν (.inl i)) = 1) ∧
      ∀ j, liuKappa e ν (liuCharacterBasis e ν (.inr j)) = 0 := by
  have hκ (j) : liuKappa e ν (liuCharacterBasis e ν j) = kappa t ht ν (characterBasis t ht ν j) := by
    rw [liuKappa, liuCocharEquiv, LinearEquiv.dualMap_apply, AddEquiv.coe_toIntLinearEquiv,
      liuCharacterEquiv_liuCharacterBasis]
  exact ⟨fun i ↦ by rw [hκ, kappa_inl], fun j ↦ by rw [hκ, kappa_inr]⟩

/-- **Liu v3, Lemma 11.1(3), p. 147: `2κ = 2ϱ^∨ + ζ`** in `X_*(T_J)`. -/
theorem two_smul_liuKappa :
    (2 : ℤ) • liuKappa e ν = liuCocharOfG G U hred _ (actualTwoRhoCheck e) +
      liuCocharOfCenter G U hred _ (zeta t ht ν) := by
  rw [actualTwoRhoCheck, liuCocharOfG_coweightEquiv, liuCocharOfCenter_eq, liuKappa,
    ← map_zsmul, ← map_add, two_smul_kappa]

/-- **Liu v3, Lemma 11.1(3), p. 147: `κ = ϱ^∨` iff `ϱ^∨ ∈ X_*(T_G)`**, stated as
`2κ = 2ϱ^∨ ↔ 2ϱ^∨ ∈ 2 X_*(T_G)` (`X_*(T_J)` is torsion free; see also `liuKappa_eq_liuCocharOfG`).
`hm` is the paper's generation hypothesis. -/
theorem two_smul_liuKappa_eq_iff (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    (2 : ℤ) • liuKappa e ν = liuCocharOfG G U hred _ (actualTwoRhoCheck e) ↔
      ∃ y : ULift.{u} (Fin r) → ℤ, (2 : ℤ) • y = actualTwoRhoCheck e := by
  rw [actualTwoRhoCheck, liuCocharOfG_coweightEquiv, liuKappa, ← map_zsmul,
    (liuCocharEquiv e ν).injective.eq_iff, two_smul_kappa_eq_iff t ht ν hm]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨e.coweightEquiv y, by rw [← map_zsmul, hy]⟩
  · rintro ⟨y, hy⟩
    exact ⟨e.coweightEquiv.symm y, by rw [← map_zsmul, hy, LinearEquiv.symm_apply_apply]⟩

/-- If `ϱ^∨ = y ∈ X_*(T_G)`, then `κ = ϱ^∨`. -/
theorem liuKappa_eq_liuCocharOfG {y : ULift.{u} (Fin r) → ℤ} (hy : (2 : ℤ) • y = actualTwoRhoCheck e) :
    liuKappa e ν = liuCocharOfG G U hred _ y := by
  have hr : (2 : ℤ) • e.coweightEquiv.symm y = twoRhoCheck t ht := by
    rw [← map_zsmul, hy, actualTwoRhoCheck, LinearEquiv.symm_apply_apply]
  rw [liuKappa, kappa_eq_cocharOfG t ht ν hr, ← liuCocharOfG_coweightEquiv,
    LinearEquiv.apply_symm_apply]

end
end LiuV3

#print axioms LiuV3.liuCocharOfG_coweightEquiv
#print axioms LiuV3.liuCocharOfCenter_eq
#print axioms LiuV3.isPrimitive_liuCocharOfG_coroot
#print axioms LiuV3.actualTwoRhoCheck_eq_sum
#print axioms LiuV3.pairing_selectedWeights_actualTwoRhoCheck
#print axioms LiuV3.ceilRho_eq_actual
#print axioms LiuV3.ceilRho_eq_ceil_actual
#print axioms LiuV3.zeta_eq_actual
#print axioms LiuV3.liuKappa_spec
#print axioms LiuV3.existsUnique_liuKappa
#print axioms LiuV3.two_smul_liuKappa
#print axioms LiuV3.two_smul_liuKappa_eq_iff
#print axioms LiuV3.liuKappa_eq_liuCocharOfG
