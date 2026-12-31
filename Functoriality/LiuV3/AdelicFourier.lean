/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Algebra.Group.LocallyConstant
import Functoriality.FunctionField.AdeleQuotient

/-!
# Fourier uniqueness on compact abelian groups and on Y(A)/Y(F) (Liu v3, Lemma 8.1, p. 93)

1. Every locally constant complex function on a compact abelian topological
   group is a finite linear combination of continuous characters (the finite
   quotient and its character system are constructed, not supplied).
2. Fourier uniqueness: a locally constant function all of whose Fourier
   coefficients vanish, for an actual Bochner integral against a finite
   full-support measure, is zero.
3. The same on the actual compact additive adelic quotient (Ga^r)(A)/(Ga^r)(F)
   built in `Functoriality.FunctionField.AdeleQuotient`. The rational-frequency
   identification (Weil 1964, no. 29) is in `RationalFourier`.
-/

namespace LiuV3

open MeasureTheory
open scoped ComplexConjugate

section Compact
variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

/-- Every locally constant function on a compact abelian group belongs
to the complex linear span of its continuous group homomorphisms to
the multiplicative complex numbers. -/
theorem locallyConstant_mem_span_continuousCharacters
    (f : G → ℂ) (hf : IsLocallyConstant f) :
    f ∈ Submodule.span ℂ {g : G → ℂ | ∃ χ : G →* ℂ, Continuous χ ∧ g = χ} := by
  classical
  obtain ⟨U, g, hg⟩ := hf.exists_comp_quotientMk_eq
  let Q := G ⧸ U.toSubgroup
  letI : Finite Q := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  let g' : Additive Q → ℂ := fun q => g q.toMul
  let b := AddChar.complexBasis (Additive Q)
  letI : Fintype (AddChar (Additive Q) ℂ) := Fintype.ofFinite _
  let c (ψ : AddChar (Additive Q) ℂ) := (b.repr g') ψ
  let χ (ψ : AddChar (Additive Q) ℂ) : G →* ℂ :=
    ψ.toMonoidHom.comp (QuotientGroup.mk' U.toSubgroup)
  have hχ (ψ : AddChar (Additive Q) ℂ) : Continuous (χ ψ) := by
    change Continuous (fun x : G => ψ (Additive.ofMul (QuotientGroup.mk' U.toSubgroup x)))
    exact (continuous_of_discreteTopology : Continuous (fun q : Q => ψ (Additive.ofMul q))).comp
      QuotientGroup.continuous_mk
  have hχval (ψ : AddChar (Additive Q) ℂ) (x : G) :
      χ ψ x = ψ (Additive.ofMul (QuotientGroup.mk' U.toSubgroup x)) := rfl
  have he : f = ∑ ψ : AddChar (Additive Q) ℂ, c ψ • (χ ψ : G → ℂ) := by
    funext x
    have hb := congrFun (b.sum_repr g') (Additive.ofMul (QuotientGroup.mk' U.toSubgroup x))
    rw [← hg]
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hχval]
    simpa [g', b, c, Finset.sum_apply] using hb.symm
  rw [he]
  exact Submodule.sum_mem _ fun ψ _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨χ ψ, hχ ψ, rfl⟩)

end Compact

section Uniqueness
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

end Uniqueness

open Functoriality TauCeti
open scoped RestrictedProduct PlaceCompletionExtension

section Adelic
variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- Coordinates for the adelic quotient of the vector group Ga^r. -/
abbrev VectorAdeleQuotient (r : ℕ) :=
  Multiplicative (Fin r → (Adele k F ⧸
    (algebraMap F (Adele k F) : F →+ Adele k F).range))

/-- Fourier uniqueness on the actual compact additive adelic quotient.
The measure conditions hold for the chosen finite Haar probability
measure of full support; the frequency identification is separate. -/
theorem vectorAdeleQuotient_fourier_unique (r : ℕ)
    [MeasurableSpace (VectorAdeleQuotient k F r)]
    [BorelSpace (VectorAdeleQuotient k F r)]
    (μ : Measure (VectorAdeleQuotient k F r))
    [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [T2Space (VectorAdeleQuotient k F r)]
    (f : VectorAdeleQuotient k F r → ℂ) (hf : IsLocallyConstant f)
    (hz : ∀ χ : VectorAdeleQuotient k F r →* ℂ, Continuous χ →
      ∫ x, f x * χ x ∂μ = 0) : f = 0 :=
  locallyConstant_eq_zero_of_integral_mul_character μ f hf hz

end Adelic

end LiuV3

#print axioms LiuV3.locallyConstant_mem_span_continuousCharacters
#print axioms LiuV3.locallyConstant_eq_zero_of_integral_mul_character
#print axioms LiuV3.vectorAdeleQuotient_fourier_unique
