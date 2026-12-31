/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SplitUnipotentMeasure

/-! The normalized periodic integration measure pushed forward to the
actual coset space (inversion identifies left and right rational cosets). -/
namespace LiuV3
open CategoryTheory TauCeti Functoriality MeasureTheory Topology
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology Pointwise ENNReal

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable (H : _root_.CommHopfAlgCat.{0} F) [Algebra.FiniteType F H]

/-- In the Mathlib quotient xΓ, the point represented by x⁻¹ is Γx
in the paper's left quotient. Left multiplication by c corresponds to
right multiplication by c⁻¹ in the paper. -/
abbrev AdelicCoset := AdelicSchemePoints k F H ⧸ RationalSubgroup k F H

noncomputable def leftCosetProjection (x : AdelicSchemePoints k F H) :
    AdelicCoset k F H := QuotientGroup.mk x⁻¹

theorem continuous_leftCosetProjection :
    Continuous (leftCosetProjection k F H) :=
  QuotientGroup.continuous_mk.comp continuous_inv

theorem leftCosetProjection_rational_mul
    (γ : RationalSubgroup k F H) (x : AdelicSchemePoints k F H) :
    leftCosetProjection k F H (γ * x) = leftCosetProjection k F H x := by
  change QuotientGroup.mk ((γ : AdelicSchemePoints k F H) * x)⁻¹ =
    QuotientGroup.mk x⁻¹
  rw [mul_inv_rev]
  exact QuotientGroup.mk_mul_of_mem _ ((RationalSubgroup k F H).inv_mem γ.property)

theorem leftCosetProjection_mul_right
    (c x : AdelicSchemePoints k F H) :
    leftCosetProjection k F H (x * c) = c⁻¹ • leftCosetProjection k F H x := by
  change QuotientGroup.mk (x * c)⁻¹ = _
  rw [mul_inv_rev]
  rfl

local instance : DiscreteTopology (RationalSubgroup k F H) :=
  discreteTopology_rationalSubgroup k F H

variable [MeasurableSpace (AdelicSchemePoints k F H)] [BorelSpace (AdelicSchemePoints k F H)]
variable [MeasurableSpace (AdelicCoset k F H)] [BorelSpace (AdelicCoset k F H)]

/-- The actual left rational coset measure, expressed on Mathlib's
isomorphic right coset space by inversion. -/
noncomputable def adelicCosetMeasure (μ : Measure (AdelicSchemePoints k F H)) :
    Measure (AdelicCoset k F H) :=
  Measure.map (leftCosetProjection k F H) (adelicQuotientCutoff k F H μ)

theorem SplitGaFiltered.isProbabilityMeasure_adelicCosetMeasure
    (h : SplitGaFiltered H) (μ : Measure (AdelicSchemePoints k F H)) [μ.IsHaarMeasure] :
    IsProbabilityMeasure (adelicCosetMeasure k F H μ) := by
  letI := h.isProbabilityMeasure_adelicQuotientCutoff k F H μ
  constructor
  simp [adelicCosetMeasure, Measure.map_apply (continuous_leftCosetProjection k F H).measurable]

theorem SplitGaFiltered.smulInvariantMeasure_adelicCosetMeasure
    (h : SplitGaFiltered H) (μ : Measure (AdelicSchemePoints k F H)) [μ.IsHaarMeasure] :
    SMulInvariantMeasure (AdelicSchemePoints k F H) (AdelicCoset k F H)
      (adelicCosetMeasure k F H μ) := by
  letI := h.isMulRightInvariant_adelicHaar k F H μ
  have : Countable (RationalSubgroup k F H) :=
    (RationalSubgroup k F H).countable_of_discreteTopology
  have : MeasurableSMul₂ (RationalSubgroup k F H) (AdelicSchemePoints k F H) :=
    measurableSMul₂_of_countable
  letI : IsClosed (RationalSubgroup k F H : Set (AdelicSchemePoints k F H)) :=
    isClosed_rationalSubgroup k F H
  have : HasOrbitCutoff (Measure.count : Measure (RationalSubgroup k F H)) (AdelicSchemePoints k F H) :=
    MeasureTheory.Subgroup.hasOrbitCutoff_of_isClosed _
  let p := leftCosetProjection k F H
  let ν := (RationalSubgroup k F H).cutoffMeasure μ
  have hp : Measurable p := (continuous_leftCosetProjection k F H).measurable
  constructor
  intro c s hs
  have hmap : Measure.map (fun x => p (x * c⁻¹)) ν = Measure.map p ν :=
    (identDistrib_cutoffMeasure_mul_right
      (ν := (Measure.count : Measure (RationalSubgroup k F H))) (μ := μ)
      c⁻¹ hp (fun γ x => leftCosetProjection_rational_mul k F H γ x)).map_eq
  have he : (fun x => p (x * c⁻¹)) = (fun x => c • p x) := by
    funext x
    rw [show p (x * c⁻¹) = c⁻¹⁻¹ • p x from leftCosetProjection_mul_right k F H c⁻¹ x,
      inv_inv]
  rw [he] at hmap
  have hc : Measurable (fun x : AdelicCoset k F H => c • x) :=
    (continuous_const_smul c).measurable
  have hmap' : Measure.map (fun x : AdelicCoset k F H => c • x)
      (adelicCosetMeasure k F H μ) = adelicCosetMeasure k F H μ := by
    change Measure.map (fun x : AdelicCoset k F H => c • x)
      (Measure.map p ((ν Set.univ)⁻¹ • ν)) = Measure.map p ((ν Set.univ)⁻¹ • ν)
    rw [Measure.map_map hc hp, Measure.map_smul _ (hc.comp hp).aemeasurable, Measure.map_smul _ hp.aemeasurable]
    exact congrArg ((ν Set.univ)⁻¹ • ·) hmap
  rw [← Measure.map_apply hc hs, hmap']

end LiuV3

#print axioms LiuV3.continuous_leftCosetProjection
#print axioms LiuV3.leftCosetProjection_rational_mul
#print axioms LiuV3.leftCosetProjection_mul_right
#print axioms LiuV3.SplitGaFiltered.isProbabilityMeasure_adelicCosetMeasure
#print axioms LiuV3.SplitGaFiltered.smulInvariantMeasure_adelicCosetMeasure
