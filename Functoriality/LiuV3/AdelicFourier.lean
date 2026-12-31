/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.FourierUniqueness
import Functoriality.FunctionField.AdeleQuotient

/-!
# Finite Fourier expansion on the actual additive adelic quotient

For a finite-dimensional F-vector group, a choice of coordinates
identifies Y(A)/Y(F) with a finite power of the compact additive quotient
A/F. This theorem is stated on that actual quotient built in
Functoriality.FunctionField.AdeleQuotient, with no finite Fourier data
assumed. The rational-frequency identification (Weil 1964, no. 29) is
not included here.
-/

namespace LiuV3

open Functoriality TauCeti MeasureTheory
open scoped RestrictedProduct PlaceCompletionExtension

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- Coordinates for the adelic quotient of the vector group Ga^r. -/
abbrev VectorAdeleQuotient (r : ℕ) :=
  Multiplicative (Fin r → (Adele k F ⧸
    (algebraMap F (Adele k F) : F →+ Adele k F).range))

/-- A locally constant function on the vector adelic quotient is in the
span of its continuous characters, using compactness of A/F. -/
theorem vectorAdeleQuotient_fourier
    (r : ℕ) (f : VectorAdeleQuotient k F r → ℂ) (hf : IsLocallyConstant f) :
    f ∈ Submodule.span ℂ {g : VectorAdeleQuotient k F r → ℂ |
      ∃ χ : VectorAdeleQuotient k F r →* ℂ, Continuous χ ∧ g = χ} :=
  locallyConstant_mem_span_continuousCharacters f hf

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

end LiuV3

#print axioms LiuV3.vectorAdeleQuotient_fourier

#print axioms LiuV3.vectorAdeleQuotient_fourier_unique
