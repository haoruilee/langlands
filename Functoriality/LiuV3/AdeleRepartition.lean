/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.FunctionField.AdeleQuotient
import TauCeti.Topology.Algebra.RestrictedProduct.Box

/-!
# Repartitions are dense in the actual full adele ring

Use the global restricted product over every place in Functoriality.Adele,
not an arbitrary finite quotient or a finite-place-only adele ring.
The local density statements give a rational element at every place,
and the cofinitely integral property is built into the restricted product.
-/
namespace LiuV3
open Functoriality TauCeti Topology
open scoped RestrictedProduct PlaceCompletionExtension

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- Repartitions embedded componentwise in the full adele ring. -/
noncomputable def repartitionToAdele : ↥(repartitionSpace k F) →+ Adele k F where
  toFun b := ⟨fun v => v.completionEmbedding (b.val v), by
    filter_upwards [mem_repartitionSpace_iff_integers.mp b.property] with v hv
    change v.completionEmbedding (b.val v) ∈ v.completionPlace.integers
    exact (v.completionPlace.mem_filtration_zero_iff).mp
      (v.completionEmbedding_mem_filtration_iff.mpr ((v.mem_filtration_zero_iff).mpr hv))⟩
  map_zero' := RestrictedProduct.ext _ _ fun v => map_zero v.completionEmbedding
  map_add' a b := RestrictedProduct.ext _ _ fun v => map_add v.completionEmbedding _ _

@[simp]
theorem repartitionToAdele_apply (b : ↥(repartitionSpace k F)) (v : Place k F) :
    repartitionToAdele k F b v = v.completionEmbedding (b.val v) := rfl

/-- Componentwise multiplication by a rational function commutes with
the embedding in the adele ring. -/
theorem repartitionToAdele_mul (c : F) (b : ↥(repartitionSpace k F)) :
    repartitionToAdele k F (repartitionMul (IsGlobalFunctionField.isFunctionField k F) c b) =
      algebraMap F (Adele k F) c * repartitionToAdele k F b := by
  apply RestrictedProduct.ext
  intro v
  rw [repartitionToAdele_apply, coe_repartitionMul_apply]
  change v.completionEmbedding (c * b.val v) =
    (algebraMap F (Adele k F) c) v * v.completionEmbedding (b.val v)
  rw [map_mul, Adele.algebraMap_apply, v.algebraMap_completion]

/-- Density follows from the open-box neighbourhood basis and density
of the field in each completion. The open box is integral at almost
every place, so the chosen family really is a repartition. -/
theorem denseRange_repartitionToAdele :
    DenseRange (repartitionToAdele k F) := by
  classical
  intro a
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  obtain ⟨C, ⟨haC, hC, hCA⟩, hCU⟩ :=
    (RestrictedProduct.hasBasis_nhds_open_box
      (.of_forall fun v : Place k F => v.isOpen_completionPlace_integers) a).mem_iff.mp hU
  choose b hb using fun v : Place k F =>
    v.denseRange_completionEmbedding.mem_nhds ((hC v).mem_nhds (haC v))
  have hbmem : b ∈ repartitionSpace k F := by
    apply mem_repartitionSpace_iff_integers.mpr
    filter_upwards [hCA] with v hv
    rw [← Place.mem_filtration_zero_iff, ← v.completionEmbedding_mem_filtration_iff]
    have hi : v.completionEmbedding (b v) ∈ (v.completionPlace.integers : Set v.Completion) := by
      rw [← hv]
      exact hb v
    exact (v.completionPlace.mem_filtration_zero_iff).mpr hi
  refine ⟨repartitionToAdele k F ⟨b, hbmem⟩, hCU ?_, ⟨⟨b, hbmem⟩, rfl⟩⟩
  exact RestrictedProduct.mem_box.mpr hb

end LiuV3

#print axioms LiuV3.repartitionToAdele
#print axioms LiuV3.repartitionToAdele_mul
#print axioms LiuV3.denseRange_repartitionToAdele
