/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The scalar discreteness proof below is adapted from
Functoriality/Group/RationalPoints.lean, Deicyde/Langlands commit
f87adee19535a35624028a8eb037f29617cfff54. The Haar uniqueness wrapper is new.
-/
import Functoriality.LiuV3.RationalFourier
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.MeasureTheory.Group.Measure

namespace LiuV3
open Functoriality TauCeti Topology MeasureTheory
open scoped RestrictedProduct PlaceCompletionExtension
variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- Only finitely many elements of `F` are integral at all places. They are constants, that is, elements of `k`; this is
how the proof shows that there are finitely many. -/
theorem finite_setOf_forall_mem_integers :
    {x : F | ∀ v : Place k F, algebraMap F (Adele k F) x v ∈ v.completionPlace.integers}.Finite := by
  have : Finite k := IsGlobalFunctionField.finite F
  have : IsIntegrallyClosedIn k F := IsGlobalFunctionField.isIntegrallyClosedIn k F
  refine (Set.finite_range (algebraMap k F)).subset fun x hx ↦ ?_
  refine IsIntegrallyClosedIn.algebraMap_eq_of_integral (IsAlgebraic.isIntegral (mem_algebraicClosure_iff.1
    ((Place.mem_algebraicClosure_iff_forall_mem_integers (IsGlobalFunctionField.isFunctionField k F)).2 fun v ↦ ?_)))
  have h := hx v
  rwa [Adele.algebraMap_apply, v.algebraMap_completion, Place.mem_integers_iff_ord_nonneg, Place.ord_completionEmbedding,
    ← Place.mem_integers_iff_ord_nonneg] at h

/-- The diagonal embedding `F → 𝔸` has discrete image. -/
private theorem discreteTopology_range_algebraMap :
    DiscreteTopology (algebraMap F (Adele k F) : F →+ Adele k F).range := by
  -- the adeles that are integral at all places are an open neighbourhood of `0` with finitely many elements of `F`
  refine AddMonoidHom.discreteTopology_range_of_finite_preimage _
    ((RestrictedProduct.isOpen_forall_mem fun v ↦ v.isOpen_completionPlace_integers).mem_nhds fun v ↦ ?_)
    (finite_setOf_forall_mem_integers k F)
  exact zero_mem v.completionPlace.integers

/-- The function field is discrete in its ring of adeles. -/
theorem isDiscrete_range_algebraMap : IsDiscrete (Set.range (algebraMap F (Adele k F))) :=
  ⟨discreteTopology_range_algebraMap k F⟩

/-- The function field is closed in its ring of adeles. -/
theorem isClosed_range_algebraMap : IsClosed (Set.range (algebraMap F (Adele k F))) :=
  have := discreteTopology_range_algebraMap k F
  AddSubgroup.isClosed_of_discreteTopology (U := (algebraMap F (Adele k F) : F →+ Adele k F).range)

/-- The actual compact vector quotient is Hausdorff, because the
diagonal rational subgroup is closed. No separation premise is added. -/
theorem t2Space_vectorAdeleQuotient (r : ℕ) :
    T2Space (VectorAdeleQuotient k F r) := by
  letI : T1Space (AdditiveAdeleQuotient k F) :=
    QuotientAddGroup.t1Space_iff.mpr (isClosed_range_algebraMap k F)
  letI : T2Space (AdditiveAdeleQuotient k F) := inferInstance
  change T2Space (Fin r → AdditiveAdeleQuotient k F)
  infer_instance

/-- Rational Fourier uniqueness using any actual Haar measure on the
compact quotient. The finite mass and open positivity are derived
from Haar and compactness, not independent mathematical assumptions. -/
theorem vectorAdeleQuotient_rational_fourier_unique_haar
    (ψ₀ : AddChar (Adele k F) ℂ)
    (hp : ∀ c : F, ψ₀ (algebraMap F (Adele k F) c) = 1)
    (hψc : Continuous ψ₀) (hψ₀ : ψ₀ ≠ 1) (r : ℕ)
    [MeasurableSpace (VectorAdeleQuotient k F r)]
    [BorelSpace (VectorAdeleQuotient k F r)]
    (μ : Measure (VectorAdeleQuotient k F r)) [Measure.IsHaarMeasure μ]
    (f : VectorAdeleQuotient k F r → ℂ) (hf : IsLocallyConstant f)
    (hz : ∀ b : Fin r → F, ∫ x, f x * rationalFrequency k F ψ₀ hp r b x ∂μ = 0) :
    f = 0 := by
  letI : T2Space (VectorAdeleQuotient k F r) := t2Space_vectorAdeleQuotient k F r
  letI : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  exact vectorAdeleQuotient_rational_fourier_unique k F ψ₀ hp hψc hψ₀ r μ f hf hz

end LiuV3

#print axioms LiuV3.isClosed_range_algebraMap
#print axioms LiuV3.t2Space_vectorAdeleQuotient
#print axioms LiuV3.vectorAdeleQuotient_rational_fourier_unique_haar
