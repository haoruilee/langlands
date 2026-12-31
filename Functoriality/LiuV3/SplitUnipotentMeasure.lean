/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SplitUnipotentCompact
import Functoriality.Group.RationalPoints
import Functoriality.FunctionField.AdeleTopology
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Invariant normalized integration over actual unipotent adelic quotients

Use the counting-measure orbit cutoff of the actual diagonal rational
subgroup. The finite covolume and invariance are derived, rather than
assumed. A measure on adelic points representing integration of periodic
functions is then pushed forward to the actual left rational quotient.
-/
namespace LiuV3
open CategoryTheory TauCeti Functoriality MeasureTheory Topology
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology Pointwise ENNReal

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable (H : _root_.CommHopfAlgCat.{0} F) [Algebra.FiniteType F H]

abbrev AdelicSchemePoints := SchemePoints F H (Adele k F)
noncomputable abbrev RationalSubgroup := (schemeRational k F H).range

/-- Finite type is the usual algebraic-group hypothesis; discreteness is a
theorem about rational points in the full adelic points. -/
theorem discreteTopology_rationalSubgroup :
    DiscreteTopology (RationalSubgroup k F H) := by
  change DiscreteTopology ((schemeRational k F H).range : Set (AdelicSchemePoints k F H))
  exact (Points.isDiscrete_range_rational k (FiniteTypeCommHopfAlgCat.of F H)).1

/-- The diagonal rational subgroup is closed in the actual adelic group. -/
theorem isClosed_rationalSubgroup :
    IsClosed (RationalSubgroup k F H : Set (AdelicSchemePoints k F H)) :=
  Points.isClosed_range_rational k (FiniteTypeCommHopfAlgCat.of F H)

theorem SplitGaFiltered.exists_isCompact_rational_mul_eq_univ
    (h : SplitGaFiltered H) :
    ∃ C : Set (AdelicSchemePoints k F H), IsCompact C ∧
      (RationalSubgroup k F H : Set (AdelicSchemePoints k F H)) * C = Set.univ := by
  obtain ⟨C, hC, hc⟩ := h.hasAdelicCompactCover k F
  refine ⟨C, hC, Set.eq_univ_of_forall fun g => ?_⟩
  obtain ⟨γ, x, hx, hg⟩ := hc g
  exact ⟨schemeRational k F H γ, ⟨γ, rfl⟩, x, hx, hg.symm⟩

local instance : DiscreteTopology (RationalSubgroup k F H) :=
  discreteTopology_rationalSubgroup k F H

variable [MeasurableSpace (AdelicSchemePoints k F H)] [BorelSpace (AdelicSchemePoints k F H)]

/-- The actual rational quotient has finite covolume for any left Haar
measure. No assumption of unimodularity is needed. -/
theorem SplitGaFiltered.isFiniteMeasure_adelicCutoff
    (h : SplitGaFiltered H) (μ : Measure (AdelicSchemePoints k F H)) [μ.IsHaarMeasure] :
    IsFiniteMeasure ((RationalSubgroup k F H).cutoffMeasure μ) := by
  obtain ⟨C, hC, hc⟩ := h.exists_isCompact_rational_mul_eq_univ k F H
  exact (RationalSubgroup k F H).isFiniteMeasure_cutoffMeasure_of_isCompact hC hc

/-- Actual split-unipotent adelic groups are unimodular. -/
theorem SplitGaFiltered.isMulRightInvariant_adelicHaar
    (h : SplitGaFiltered H) (μ : Measure (AdelicSchemePoints k F H)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  letI := h.isFiniteMeasure_adelicCutoff k F H μ
  exact (RationalSubgroup k F H).isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure

/-- The normalized cutoff measure on adelic points computes the
probability integral of functions invariant under left rational
translation. It is not itself asserted to be invariant on all functions
on the noncompact adelic group. -/
noncomputable def adelicQuotientCutoff (μ : Measure (AdelicSchemePoints k F H)) :
    Measure (AdelicSchemePoints k F H) :=
  let ν := (RationalSubgroup k F H).cutoffMeasure μ
  (ν Set.univ)⁻¹ • ν

theorem SplitGaFiltered.isProbabilityMeasure_adelicQuotientCutoff
    (h : SplitGaFiltered H) (μ : Measure (AdelicSchemePoints k F H)) [μ.IsHaarMeasure] :
    IsProbabilityMeasure (adelicQuotientCutoff k F H μ) := by
  letI := h.isFiniteMeasure_adelicCutoff k F H μ
  let ν := (RationalSubgroup k F H).cutoffMeasure μ
  have hn : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 (NeZero.ne ν)
  have ht : ν Set.univ ≠ ∞ := measure_ne_top ν _
  constructor
  change ((ν Set.univ)⁻¹ • ν) Set.univ = 1
  rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hn ht]

/-- Continuous functions periodic under the actual rational subgroup are
integrable for the normalized quotient cutoff. -/
theorem SplitGaFiltered.integrable_adelicQuotientCutoff
    (h : SplitGaFiltered H) (μ : Measure (AdelicSchemePoints k F H)) [μ.IsHaarMeasure]
    (f : AdelicSchemePoints k F H → ℂ) (hf : Continuous f)
    (hper : ∀ γ : RationalSubgroup k F H, ∀ x, f (γ * x) = f x) :
    Integrable f (adelicQuotientCutoff k F H μ) := by
  obtain ⟨C,hC,hcover⟩ := h.exists_isCompact_rational_mul_eq_univ k F H
  let ν := (RationalSubgroup k F H).cutoffMeasure μ
  have hint : Integrable f ν :=
    (RationalSubgroup k F H).integrable_cutoffMeasure_of_isCompact hC hcover hf
      (fun γ hγ x => hper ⟨γ,hγ⟩ x)
  exact hint.smul_measure (by
    simpa only [ENNReal.inv_ne_top] using (Measure.measure_univ_ne_zero.2 (NeZero.ne ν)))

/-- The probability integral of left rational-periodic functions is
right-translation invariant, as required for N(F) \ N(A). -/
theorem SplitGaFiltered.integral_adelicQuotientCutoff_mul_right
    (h : SplitGaFiltered H) (μ : Measure (AdelicSchemePoints k F H)) [μ.IsHaarMeasure]
    (c : AdelicSchemePoints k F H) (f : AdelicSchemePoints k F H → ℂ)
    (hf : Continuous f) (hper : ∀ γ : RationalSubgroup k F H, ∀ x, f (γ * x) = f x) :
    ∫ x, f (x * c) ∂adelicQuotientCutoff k F H μ =
      ∫ x, f x ∂adelicQuotientCutoff k F H μ := by
  letI := h.isMulRightInvariant_adelicHaar k F H μ
  unfold adelicQuotientCutoff
  simp only [integral_smul_measure]
  rw [(RationalSubgroup k F H).integral_cutoffMeasure_mul_right c hf.measurable hper]

end LiuV3

#print axioms LiuV3.discreteTopology_rationalSubgroup
#print axioms LiuV3.isClosed_rationalSubgroup
#print axioms LiuV3.SplitGaFiltered.exists_isCompact_rational_mul_eq_univ
#print axioms LiuV3.SplitGaFiltered.isFiniteMeasure_adelicCutoff
#print axioms LiuV3.SplitGaFiltered.isMulRightInvariant_adelicHaar
#print axioms LiuV3.SplitGaFiltered.isProbabilityMeasure_adelicQuotientCutoff
#print axioms LiuV3.SplitGaFiltered.integrable_adelicQuotientCutoff
#print axioms LiuV3.SplitGaFiltered.integral_adelicQuotientCutoff_mul_right
