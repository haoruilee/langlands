/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1RootsJDatum

/-! # Liu v3, Lemma 11.1(1)-(2), p. 147: simple roots of the actual root datum of `J`

Restriction `ρ : X^*(S) → X^*(T_G)` (pull back to `T_G × G_m^m`, then take the `X^*(T_G)`-part,
`liuRootRestriction`) maps each root `α_J` of `(J, S)` to the root `liuRootEquiv α_J` of `(G, T_G)`,
and it is injective on the characters trivial on `G_m^m`, which contain all roots of `J`. So a set of
simple roots of `G` (the roots of a base `b` of the actual root datum of `G`) gives a set of simple
roots of `J`: `liuRootEquiv.symm '' b.support` is linearly independent and every root of `J` is a
non-negative or non-positive integral combination of it (`liuRootBase`). These are the root
conditions of Mathlib's `RootPairing.Base`; the coroot conditions need the coroots of `J`, which are
not determined here. -/
namespace LiuV3
open CategoryTheory TauCeti Derivation
universe u
noncomputable section
variable {k : Type u} [Field k] (G : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k G]
  {r : ℕ} (U : SplitMaximalTorus k G r)
  (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  {m : ℕ} (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ))
  {n : ℕ} (S : SplitMaximalTorus k (liuJ G U hred ϖ) n)
  (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m) (liuGraph G U hred ϖ) U)

/-- `ρ : X^*(S) → X^*(T_G)`: pull back to `T_G × G_m^m` and keep the `X^*(T_G)`-component. -/
def liuRootRestriction : (ULift.{u} (Fin n) →₀ ℤ) →+ (ULift.{u} (Fin r) →₀ ℤ) :=
  AddMonoidHom.mk' (fun χ ↦ ((liuSCharEquiv G U hred ϖ S hS).symm (Multiplicative.ofAdd χ)).1.1.toAdd)
    fun a b ↦ by simp only [ofAdd_add, map_mul, Subgroup.coe_mul, Prod.fst_mul, toAdd_mul]

/-- The `ℤ^m`-component of the pullback to `T_G × G_m^m`. -/
def liuCenterCharRestriction : (ULift.{u} (Fin n) →₀ ℤ) →+ (ULift.{u} (Fin m) →₀ ℤ) :=
  AddMonoidHom.mk' (fun χ ↦ ((liuSCharEquiv G U hred ϖ S hS).symm (Multiplicative.ofAdd χ)).1.2.toAdd)
    fun a b ↦ by simp only [ofAdd_add, map_mul, Subgroup.coe_mul, Prod.snd_mul, toAdd_mul]

theorem eq_of_liuRootRestriction_eq {χ χ' : ULift.{u} (Fin n) →₀ ℤ}
    (h : liuRootRestriction G U hred ϖ S hS χ = liuRootRestriction G U hred ϖ S hS χ')
    (h' : liuCenterCharRestriction G U hred ϖ S hS χ = liuCenterCharRestriction G U hred ϖ S hS χ') :
    χ = χ' :=
  Multiplicative.ofAdd.injective ((liuSCharEquiv G U hred ϖ S hS).symm.injective
    (Subtype.ext (Prod.ext (Multiplicative.toAdd.injective h) (Multiplicative.toAdd.injective h'))))

variable (hss : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred ϖ)))
  (S' : SplitMaximalTorus k (liuJ G U hred ϖ) (r + m))
  (hS' : S'.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m) (liuGraph G U hred ϖ) U)

local notation "PJ" => Functoriality.SplitMaximalTorus.rootDatum hJ S'
local notation "PG" => Functoriality.SplitMaximalTorus.rootDatum hred U
local notation "E" => liuRootEquiv G U hred ϖ hss hJ S' hS'

include hss in
/-- `ρ` maps the root `α_J` of `J` to the root `liuRootEquiv α_J` of `G`. -/
theorem liuRootRestriction_root (i : nontrivialAdjointWeights S'.coordinateMap.hom) :
    liuRootRestriction G U hred ϖ S' hS' ((PJ).root i) = (PG).root (E i) := by
  rw [Functoriality.SplitMaximalTorus.rootDatum_root, Functoriality.SplitMaximalTorus.rootDatum_root]
  rfl

include hss in
/-- The roots of `J` are trivial on the central `G_m^m`. -/
theorem liuCenterCharRestriction_root (i : nontrivialAdjointWeights S'.coordinateMap.hom) :
    liuCenterCharRestriction G U hred ϖ S' hS' ((PJ).root i) = 0 := by
  rw [Functoriality.SplitMaximalTorus.rootDatum_root]
  exact congrArg Multiplicative.toAdd (mem_of_mem_coordinateMap G U hred ϖ hss hJ S' hS' i.2).1

include hss in
/-- **Simple roots of `G` give simple roots of `J`.** For a base `b` of the actual root datum of
`(G, T_G)`, the corresponding roots of `(J, S)` are linearly independent, and every root of `J` is a
non-negative or a non-positive integral combination of them. -/
theorem liuRootBase (b : (PG).Base) :
    LinearIndepOn ℤ (PJ).root ((E).symm '' (b.support : Set _)) ∧
      ∀ j, (PJ).root j ∈ AddSubmonoid.closure ((PJ).root '' ((E).symm '' (b.support : Set _))) ∨
        -(PJ).root j ∈ AddSubmonoid.closure ((PJ).root '' ((E).symm '' (b.support : Set _))) := by
  set ρ := liuRootRestriction G U hred ϖ S' hS'
  set K := (liuCenterCharRestriction G U hred ϖ S' hS').ker
  have hroot (a) : ρ ((PJ).root ((E).symm a)) = (PG).root a := by
    rw [liuRootRestriction_root G U hred ϖ hss hJ S' hS', Equiv.apply_symm_apply]
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [← linearIndepOn_equiv]
    refine LinearIndepOn.of_comp ρ.toIntLinearMap ?_
    convert b.linearIndepOn_root using 1
    funext a
    exact hroot a
  · set C := AddSubmonoid.closure ((PJ).root '' ((E).symm '' (b.support : Set _)))
    have hCK : C ≤ K.toAddSubmonoid := AddSubmonoid.closure_le.2 <| by
      rintro _ ⟨i, -, rfl⟩
      exact liuCenterCharRestriction_root G U hred ϖ hss hJ S' hS' i
    have hmap : C.map ρ = AddSubmonoid.closure ((PG).root '' (b.support : Set _)) := by
      rw [AddMonoidHom.map_mclosure, Set.image_image, Set.image_image]
      congr 1
      exact Set.image_congr fun a _ ↦ hroot a
    have hlift {x : ULift.{u} (Fin (r + m)) →₀ ℤ} (hx : x ∈ K)
        (h : ρ x ∈ AddSubmonoid.closure ((PG).root '' (b.support : Set _))) : x ∈ C := by
      rw [← hmap] at h
      obtain ⟨y, hy, hxy⟩ := h
      have hyK : y ∈ K := hCK hy
      have : y = x := eq_of_liuRootRestriction_eq G U hred ϖ S' hS' hxy
        ((AddMonoidHom.mem_ker.1 hyK).trans (AddMonoidHom.mem_ker.1 hx).symm)
      exact this ▸ hy
    have hjK : (PJ).root j ∈ K := liuCenterCharRestriction_root G U hred ϖ hss hJ S' hS' j
    rcases b.root_mem_or_neg_mem (E j) with h | h
    · exact Or.inl (hlift hjK (by rwa [liuRootRestriction_root G U hred ϖ hss hJ S' hS']))
    · exact Or.inr (hlift (neg_mem hjK) (by rwa [map_neg, liuRootRestriction_root G U hred ϖ hss hJ S' hS']))

end
end LiuV3

#print axioms LiuV3.eq_of_liuRootRestriction_eq
#print axioms LiuV3.liuRootRestriction_root
#print axioms LiuV3.liuCenterCharRestriction_root
#print axioms LiuV3.liuRootBase
