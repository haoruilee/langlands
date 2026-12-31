/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CanonicalCenter
import Functoriality.Ported.TauCeti.SplitRootDatum
import TauCeti.LinearAlgebra.RootSystem.HomInvariance

/-! Relate the original, scheme-theoretically defined root lattice
used in the central graph to the root datum constructed from the
actual split reductive group, and transport it along a root-datum
isomorphism. The choice of a Dynkin classification is not assumed
to give a fact about the actual torus without this bridge. -/
namespace LiuV3
open CategoryTheory TauCeti Derivation
universe u v
noncomputable section
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k}
variable [Algebra.FiniteType k G] {r : ℕ} (U : SplitMaximalTorus k G r)
variable (hG : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
local notation "P" => Functoriality.SplitMaximalTorus.rootDatum hG U

/-- The root lattice used by the actual center is exactly the integral
root span of the actual reductive group's root datum. -/
theorem actualRootLattice_toAddSubgroup_eq_rootSpan :
    (actualRootLattice U).toAddSubgroup' = ((P).rootSpan ℤ).toAddSubgroup := by
  rw [actualRootLattice, Subgroup.toAddSubgroup'_closure,
    RootPairing.rootSpan, Submodule.span_int_eq_addSubgroupClosure]
  congr 1
  ext x
  change Multiplicative.ofAdd x ∈ nontrivialAdjointWeights U.coordinateMap.hom ↔
    x ∈ Set.range (P).root
  have hr := Functoriality.SplitMaximalTorus.range_ofAdd_rootDatum_root hG U
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := hr.ge hx
    exact ⟨i,Multiplicative.ofAdd.injective hi⟩
  · rintro ⟨i,rfl⟩
    exact hr.le ⟨i,rfl⟩

variable {ι' X' Y' : Type v} [AddCommGroup X'] [AddCommGroup Y']
variable {P' : RootDatum ι' X' Y'}

/-- An isomorphism of actual root data transports precisely the
root lattice cutting out the center, not just the generating roots. -/
theorem actualRootLattice_mem_iff_of_rootDatumEquiv
    (e : (Functoriality.SplitMaximalTorus.rootDatum hG U).Equiv P')
    (x : ULift.{u} (Fin r) →₀ ℤ) :
    Multiplicative.ofAdd x ∈ actualRootLattice U ↔ e.weightEquiv x ∈ P'.rootSpan ℤ := by
  rw [← Subgroup.mem_toAddSubgroup', actualRootLattice_toAddSubgroup_eq_rootSpan U hG]
  change x ∈ (P).rootSpan ℤ ↔ _
  constructor
  · intro hx
    exact e.toHom.weightMap_mem_rootSpan hx
  · intro hx
    have h := e.symm.toHom.weightMap_mem_rootSpan hx
    change (e.weightEquiv.symm (e.weightEquiv x)) ∈ (P).rootSpan ℤ at h
    simpa only [LinearEquiv.symm_apply_apply] using h

end
end LiuV3

#print axioms LiuV3.actualRootLattice_toAddSubgroup_eq_rootSpan
#print axioms LiuV3.actualRootLattice_mem_iff_of_rootDatumEquiv
