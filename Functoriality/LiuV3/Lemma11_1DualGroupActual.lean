/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1Perfect
import Functoriality.LiuV3.ActualRootLatticeBridge
import TauCeti.Algebra.MonoidAlgebra.Torsion

/-!
# Liu v3, Lemma 11.1(4), p. 147-148: the root lattice of the ACTUAL group `J` is saturated (root-datum level)

> (4) The dual group `Ĵ` has a simply connected derived group [...]

**Level.** This is about the root datum of the actual group scheme `J = liuJ G U hred ϖ` of
`Lemma11_1Geometry.lean` (`(G × 𝔾ₘ^m)/Z(G)`, any characteristic): the root datum
`SplitMaximalTorus.rootDatum hJ S` built from any split maximal torus `S` of `J`. The root datum
of `Ĵ` is its dual `.flip`. The statement is that the quotient of the cocharacters of `T_Ĵ` (the
characters `X*(S)`) by the coroot span of `Ĵ` (the root span of `J`) is torsion-free: this is the
defining condition of upstream `HasSimplyConnectedDerivedGroup` for a group with this root datum.
The complex group `Ĵ` is not used here; the group-level statement for every `Jd : DualGroup D` is
`lemma11_1_part4_dualGroup` in `Functoriality/LiuV3/Lemma11_1DualGroupSC.lean`.

**Proof.** Not the paper's (which uses the basis of (2)), but the dual one: the center of `J` is
`𝔾ₘ^m` (Lemma 11.1(1), `Lemma11_1Part1.center`), and it is also the diagonalizable group with
characters `X*(S)/ℤΦ` (`actualCenterCoordinateIso`, any characteristic). So `k[X*(S)/ℤΦ]` is a
domain, and `X*(S)/ℤΦ` is torsion-free.

Hypotheses: those of `lemma11_1_part1_of_semisimple` (`G` semisimple with split maximal torus `U`,
the `ϖ_i` generate `X*(Z(G))`).
-/

namespace LiuV3
open CategoryTheory TauCeti
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r m : ℕ} {ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)}

/-- If the group algebra `k[A]` is isomorphic, as a ring, to the coordinate ring `k[ℤ^m]` of a
split torus, then `A` is torsion-free. -/
private theorem isMulTorsionFree_of_ringEquiv {A : Type u} [CommGroup A]
    (e : MonoidAlgebra k A ≃+* MonoidAlgebra k (Multiplicative (ULift.{u} (Fin m) →₀ ℤ))) :
    IsMulTorsionFree A := by
  have : IsDomain (MonoidAlgebra k A) := MulEquiv.isDomain _ e.toMulEquiv
  exact isMulTorsionFree_of_isReduced_monoidAlgebra_of_connectedSpace k A

/-- **Liu v3, Lemma 11.1(4), p. 148, root-datum input for "`Ĵ_der` is simply connected"**, for the
root datum of the actual group `J` (the group-level statement is `lemma11_1_part4_dualGroup`): for every split maximal torus `S` of `J`, the quotient of
`X*(S) = X_*(T_Ĵ)` by the coroot span of the dual root datum (the root span of `J`) is
torsion-free. -/
theorem isTorsionFree_quotient_corootSpan_dual_actual (U : SplitMaximalTorus k G r)
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (hgen : LiuGenerates G U ϖ) {r' : ℕ} (S : SplitMaximalTorus k (liuJ G U hG.reductive ϖ) r') :
    Module.IsTorsionFree ℤ ((ULift.{u} (Fin r') →₀ ℤ) ⧸
      (Functoriality.SplitMaximalTorus.rootDatum
        (lemma11_1_part1_of_semisimple U hG hgen).reductive S).flip.corootSpan ℤ) := by
  set hJ := (lemma11_1_part1_of_semisimple U hG hgen).reductive
  have hχ : Function.Surjective (liuGraph G U hG.reductive ϖ).hom :=
    selectedWeightGraph_surjective _ _ _ hgen
  -- `Z(J)` is both `D(X*(S)/ℤΦ)` and `𝔾ₘ^m`
  let e := (actualCenterCoordinateIso S hJ).symm ≪≫ centralEnlargement_centerIso G _ _ hχ
  let f : MonoidAlgebra k (ActualCenterCharacters S) ≃+*
      MonoidAlgebra k (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) :=
    RingEquiv.ofRingHom (e.hom.hom : _ →ₐ[k] _).toRingHom (e.inv.hom : _ →ₐ[k] _).toRingHom
      (RingHom.ext fun x ↦ congrArg (fun φ ↦ φ.hom x) e.inv_hom_id)
      (RingHom.ext fun x ↦ congrArg (fun φ ↦ φ.hom x) e.hom_inv_id)
  have htf := isMulTorsionFree_of_ringEquiv f
  have hmem (z : ULift.{u} (Fin r') →₀ ℤ) :
      z ∈ (Functoriality.SplitMaximalTorus.rootDatum hJ S).flip.corootSpan ℤ ↔
        Multiplicative.ofAdd z ∈ actualRootLattice S := by
    rw [← Subgroup.mem_toAddSubgroup', actualRootLattice_toAddSubgroup_eq_rootSpan S hJ]
    rfl
  refine Submodule.isTorsionFree_quotient_iff.2 fun c z hc hz ↦ (hmem z).2 ?_
  rw [hmem, ofAdd_zsmul] at hz
  have h1 : (QuotientGroup.mk (Multiplicative.ofAdd z) : ActualCenterCharacters S) ^ c = 1 := by
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]
    exact hz
  exact (QuotientGroup.eq_one_iff _).1 ((IsMulTorsionFree.zpow_eq_one_iff_left hc.ne_zero).1 h1)

end
end LiuV3

#print axioms LiuV3.isTorsionFree_quotient_corootSpan_dual_actual
