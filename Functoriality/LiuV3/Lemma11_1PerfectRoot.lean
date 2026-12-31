/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.Group.RootGroups.Generation
import TauCeti.Algebra.AlgebraicGroup.Derived.Basic

/-! # Liu v3, Lemma 11.1(1), p. 147: root groups lie in the derived group

The proof of Lemma 11.1(1) uses that the paper's split simple group `G` equals its derived
group `D(G)` (scheme-theoretically). This file proves the first half of that fact in every
characteristic: for a system of root groups `x_α : 𝔾ₐ → G` (upstream
`TauCeti.SplitMaximalTorus.RootGroups`), every `x_α` factors through `D(G)`.

*Proof.* `α^∨(c) x_α(b) α^∨(c)⁻¹ = x_α(c² b)`, so `x_α((c² - 1) b)` is a commutator. Over
`B = k[a][c][(c³ - c)⁻¹]` both `c` and `c² - 1` are units, so the universal point `x_α(a)` is the
commutator `⁅α^∨(c), x_α(a / (c² - 1))⁆` of `B`-points, and `k[a] → B` is injective. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat TauCeti.AdditiveGroup WithConv Polynomial
open scoped commutatorElement
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G] {r : ℕ}
  {T : SplitMaximalTorus k G r} {ι Y : Type*} [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)

/-- `x_α(a) = ⁅α^∨(c), x_α(a / (c² - 1))⁆` whenever `c² - 1 = d` is a unit. -/
theorem rootPoints_eq_commutator {A : Type*} [CommRing A] [Algebra k A] (i : ι) (a : A)
    (c d : Aˣ) (hd : (d : A) = c ^ 2 - 1) :
    D.rootPoints i (.ofAdd a) = ⁅T.corootPoints P i c, D.rootPoints i (.ofAdd (↑d⁻¹ * a))⁆ := by
  rw [commutatorElement_def, D.corootPoints_mul_rootPoints, P.pairing_same, mul_inv_cancel_right,
    ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
  congr 2
  have : (↑(c ^ (2 : ℤ)) : A) = c ^ 2 := by simp
  rw [this, ← sub_eq_add_neg, ← sub_one_mul, ← mul_assoc, ← hd, Units.mul_inv, one_mul]

/-- The ring `k[a][c][(c³ - c)⁻¹]`. -/
private abbrev TestRing (k : Type u) [Field k] :=
  Localization.Away (X ^ 3 - X : (SymmetricAlgebra k k)[X])

private theorem testRing_injective :
    Function.Injective (algebraMap (SymmetricAlgebra k k) (TestRing k)) := by
  rw [IsScalarTower.algebraMap_eq _ (SymmetricAlgebra k k)[X], RingHom.coe_comp,
    Polynomial.algebraMap_eq]
  refine (IsLocalization.injective (M := .powers (X ^ 3 - X)) _ ?_).comp C_injective
  refine Submonoid.powers_le.2 (Polynomial.Monic.mem_nonZeroDivisors ?_)
  exact (monic_X_pow 3).sub_of_left (by rw [degree_X, degree_X_pow]; norm_num)

/-- **Root groups lie in the derived group** (any field): `D(G) ⊇ x_α(𝔾ₐ)`. -/
theorem derivedDefiningIdeal_le_ker_rootHom (i : ι) :
    ∀ f ∈ derivedDefiningIdeal (R := k) G, (D.rootHom i).hom f = 0 := by
  intro f hf
  let B := TestRing k
  let incl : SymmetricAlgebra k k →ₐ[k] B :=
    (IsScalarTower.toAlgHom k (SymmetricAlgebra k k)[X] B).comp
      ((Algebra.ofId (SymmetricAlgebra k k) (SymmetricAlgebra k k)[X]).restrictScalars k)
  have hs : IsUnit (algebraMap (SymmetricAlgebra k k)[X] B X *
      algebraMap (SymmetricAlgebra k k)[X] B (X ^ 2 - 1)) := by
    rw [← map_mul, show (X * (X ^ 2 - 1) : (SymmetricAlgebra k k)[X]) = X ^ 3 - X by ring]
    exact IsLocalization.Away.algebraMap_isUnit _
  let c : Bˣ := (isUnit_of_mul_isUnit_left hs).unit
  let d : Bˣ := (isUnit_of_mul_isUnit_right hs).unit
  have hd : (d : B) = c ^ 2 - 1 := by simp [c, d]
  let a := (gaPointsMulEquiv (R := k) (toConv incl)).toAdd
  have hmem := commutator_mem_derivedPointsSubgroup G (CommAlgCat.of k B) (T.corootPoints P i c)
    (D.rootPoints i (.ofAdd (↑d⁻¹ * a)))
  rw [← rootPoints_eq_commutator D i a c d hd, mem_quotientPointsSubgroup_iff] at hmem
  have h0 := hmem f hf
  rw [D.rootPoints_ofAdd, ofAdd_toAdd, MulEquiv.symm_apply_apply, BialgHom.mapDomain_apply_apply] at h0
  refine testRing_injective ?_
  rw [map_zero, IsScalarTower.algebraMap_apply _ (SymmetricAlgebra k k)[X], Polynomial.algebraMap_eq]
  simpa [incl] using h0

end
end LiuV3

#print axioms LiuV3.rootPoints_eq_commutator
#print axioms LiuV3.derivedDefiningIdeal_le_ker_rootHom
