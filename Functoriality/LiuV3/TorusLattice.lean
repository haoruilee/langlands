/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Character algebra of the torus in Liu v3, Lemma 11.1(2)

The data below are the character lattice X of T_G, the root lattice Q,
the lattice M of the supplementary split torus, and the homomorphism W
whose coordinates are the selected fundamental weights. The optional
shift is the root-lattice map sending the i-th supplementary generator
to n_i α_i.

This module proves the integral lattice splitting and its induced
isomorphism of coordinate bialgebras (hence of diagonalizable affine
group schemes). The identification with the actual maximal torus `T_J` of the constructed
group J is `actualEnlargementTorusCharacterIso` (`ActualTorusCharacters.lean`); its group-like
elements are matched with the lattice model in `Lemma11_1BridgeCharacters.lean`.
-/

namespace LiuV3

variable {X M : Type*} [AddCommGroup X] [AddCommGroup M]

/-- Characters of the product torus which vanish on the antidiagonal
of the center: (μ,e) with μ-W(e) in the root lattice. -/
def enlargementCharacters (Q : AddSubgroup X) (W : M →+ X) :
    AddSubgroup (X × M) where
  carrier := {p | p.1 - W p.2 ∈ Q}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a.1 - W a.2 ∈ Q at ha
    change b.1 - W b.2 ∈ Q at hb
    change a.1 + b.1 - W (a.2 + b.2) ∈ Q
    rw [map_add, show a.1 + b.1 - (W a.2 + W b.2) =
      (a.1 - W a.2) + (b.1 - W b.2) by abel]
    exact Q.add_mem ha hb
  neg_mem' := by
    intro a ha
    change a.1 - W a.2 ∈ Q at ha
    change -a.1 - W (-a.2) ∈ Q
    rw [map_neg, show -a.1 - -W a.2 = -(a.1 - W a.2) by abel]
    exact Q.neg_mem ha

variable (Q : AddSubgroup X) (W : M →+ X)

/-- Restriction to the graph of the center, using X/Q as its character
lattice. The minus sign corresponds to the inverse character in (11.1). -/
def graphCharacterRestriction : X × M →+ X ⧸ Q :=
  (QuotientAddGroup.mk' Q).comp
    (AddMonoidHom.fst X M - W.comp (AddMonoidHom.snd X M))

@[simp] theorem graphCharacterRestriction_eq_zero (p : X × M) :
    graphCharacterRestriction Q W p = 0 ↔ p ∈ enlargementCharacters Q W := by
  change QuotientAddGroup.mk' Q (p.1 - W p.2) = 0 ↔ p.1 - W p.2 ∈ Q
  exact QuotientAddGroup.eq_zero_iff _

theorem graphCharacterRestriction_surjective :
    Function.Surjective (graphCharacterRestriction Q W) := by
  intro z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective Q z
  refine ⟨(x, 0), ?_⟩
  change QuotientAddGroup.mk' Q (x - W 0) = z
  simpa using hx

theorem enlargementCharacters_eq_ker :
    enlargementCharacters Q W = (graphCharacterRestriction Q W).ker := by
  ext p
  exact (graphCharacterRestriction_eq_zero Q W p).symm

/-- The shifted splitting. In the paper, the two families of characters are
the simple roots and the pairs (fundamental weight - n_i root, e_i). -/
def enlargementCharacterEquiv (d : M →+ Q) :
    (Q × M) ≃+ enlargementCharacters Q W where
  toFun p := ⟨((p.1 : X) + W p.2 - (d p.2 : X), p.2), by
    change (p.1 : X) + W p.2 - (d p.2 : X) - W p.2 ∈ Q
    rw [show (p.1 : X) + W p.2 - (d p.2 : X) - W p.2 =
      (p.1 : X) - (d p.2 : X) by abel]
    exact Q.sub_mem p.1.property (d p.2).property⟩
  invFun p := (⟨p.val.1 - W p.val.2 + (d p.val.2 : X),
    Q.add_mem p.property (d p.val.2).property⟩, p.val.2)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change (p.1 : X) + W p.2 - (d p.2 : X) - W p.2 +
        (d p.2 : X) = (p.1 : X)
      abel
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change p.val.1 - W p.val.2 + (d p.val.2 : X) +
        W p.val.2 - (d p.val.2 : X) = p.val.1
      abel
    · rfl
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · change ((a.1 + b.1 : Q) : X) + W (a.2 + b.2) -
          (d (a.2 + b.2) : X) =
        ((a.1 : X) + W a.2 - (d a.2 : X)) +
          ((b.1 : X) + W b.2 - (d b.2 : X))
      rw [map_add W, map_add d]
      simp only [AddSubgroup.coe_add]
      abel
    · rfl

/-- Restriction to the supplementary torus reads the second coordinate. -/
def enlargementCenterRestriction : enlargementCharacters Q W →+ M where
  toFun p := p.val.2
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem enlargementCenterRestriction_equiv (d : M →+ Q) (u : Q × M) :
    enlargementCenterRestriction Q W (enlargementCharacterEquiv Q W d u) = u.2 := rfl

/-- The quotient-torus coordinate algebra, i.e. the group algebra of
the character lattice. This retains the Hopf structure, including
in characteristics dividing the order of the center. -/
noncomputable def enlargementCoordinateEquiv (k : Type*) [Field k] (d : M →+ Q) :
    AddMonoidAlgebra k (Q × M) ≃ₐc[k] AddMonoidAlgebra k (enlargementCharacters Q W) :=
  AddMonoidAlgebra.domCongrBialgEquiv k k (enlargementCharacterEquiv Q W d)

/-- The restriction of every character in the split coordinates to the
central torus is precisely its supplementary component. -/
theorem enlargementCoordinateEquiv_center_single
    (k : Type*) [Field k] (d : M →+ Q) (u : Q × M) (c : k) :
    AddMonoidAlgebra.mapDomainBialgHom k (enlargementCenterRestriction Q W)
      (enlargementCoordinateEquiv Q W k d (AddMonoidAlgebra.single u c)) =
    AddMonoidAlgebra.single u.2 c := by
  change AddMonoidAlgebra.mapDomainBialgHom k (enlargementCenterRestriction Q W)
      (AddMonoidAlgebra.domCongr k k (enlargementCharacterEquiv Q W d)
        (AddMonoidAlgebra.single u c)) = _
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.mapDomainBialgHom_single]
  rfl

end LiuV3

#print axioms LiuV3.graphCharacterRestriction_surjective
#print axioms LiuV3.enlargementCharacters_eq_ker
#print axioms LiuV3.enlargementCharacterEquiv
#print axioms LiuV3.enlargementCoordinateEquiv
#print axioms LiuV3.enlargementCoordinateEquiv_center_single
