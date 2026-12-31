/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CompactFourier
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Fourier uniqueness for locally constant functions on compact abelian groups

The finite-character expansion is proved in CompactFourier. This file
uses actual Bochner integrals for a finite full-support measure, not an
abstract averaging functional. A Haar probability measure on the
compact adelic quotient is an instance of the measure conditions.
-/

namespace LiuV3

open MeasureTheory
open scoped ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]

theorem locallyConstant_eq_zero_of_integral_mul_character
    (f : G → ℂ) (hf : IsLocallyConstant f)
    (hz : ∀ χ : G →* ℂ, Continuous χ → ∫ x, f x * χ x ∂μ = 0) :
    f = 0 := by
  let S : Set (G → ℂ) := {g | ∃ χ : G →* ℂ, Continuous χ ∧ g = χ}
  have hfc := hf.continuous
  have hint (g : G → ℂ) (hg : Continuous g) : Integrable (fun x => f x * g x) μ :=
    (hfc.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hspan : ∀ g ∈ Submodule.span ℂ S,
      Continuous g ∧ ∫ x, f x * g x ∂μ = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨χ, hc, rfl⟩ := hg
      exact ⟨hc, hz χ hc⟩
    | zero => exact ⟨continuous_const, by simp⟩
    | add g h _ _ hg hh =>
      refine ⟨hg.1.add hh.1, ?_⟩
      simp only [Pi.add_apply, mul_add]
      rw [integral_add (hint g hg.1) (hint h hh.1), hg.2, hh.2, add_zero]
    | smul c g _ hg =>
      refine ⟨continuous_const.smul hg.1, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (f _)]
      rw [integral_const_mul, hg.2, mul_zero]
  have hconj : IsLocallyConstant (fun x => conj (f x)) := hf.comp _
  have hprod := (hspan _ (locallyConstant_mem_span_continuousCharacters _ hconj)).2
  have hreal : ∫ x, Complex.normSq (f x) ∂μ = 0 := by
    have he : (fun x => f x * conj (f x)) = fun x => (Complex.normSq (f x) : ℂ) :=
      funext fun x => Complex.mul_conj _
    rw [he, integral_complex_ofReal] at hprod
    exact Complex.ofReal_eq_zero.mp hprod
  have hncont : Continuous fun x => Complex.normSq (f x) := Complex.continuous_normSq.comp hfc
  have ha := (integral_eq_zero_iff_of_nonneg
    (fun x => Complex.normSq_nonneg (f x))
    (hncont.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hreal
  apply (hfc.ae_eq_iff_eq μ continuous_const).mp
  filter_upwards [ha] with x hx
  exact Complex.normSq_eq_zero.mp hx

end LiuV3

#print axioms LiuV3.locallyConstant_eq_zero_of_integral_mul_character
