/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.RationalFourierHaar

/-!
# The paper's one-sided bilinear-pairing hypothesis suffices

The original lemma needs only surjectivity X(F) → Y(F)^*, not a
two-sided perfect pairing. This file discharges the precise Fourier
obligation under that hypothesis for actual vector adelic quotients
and Haar measure. The commutator and quotient-integral identities
of the unipotent groups remain separate obligations.
-/

namespace LiuV3
open Functoriality TauCeti MeasureTheory
open scoped RestrictedProduct PlaceCompletionExtension

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- The linear form with prescribed rational coefficients. -/
noncomputable def rationalLinearForm (r : ℕ) (b : Fin r → F) :
    (Fin r → F) →ₗ[F] F where
  toFun y := ∑ i, b i * y i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ac_rfl

/-- Every rational frequency vector is the coefficients of β(a,-) under
the paper's surjectivity onto all linear forms on Y(F). -/
theorem pairing_coefficients_surjective (m r : ℕ)
    (β : (Fin m → F) →ₗ[F] (Fin r → F) →ₗ[F] F)
    (hβ : Function.Surjective β) :
    Function.Surjective (fun a : Fin m → F => fun i : Fin r =>
      β a (fun j => if j = i then 1 else 0)) := by
  intro b
  obtain ⟨a, ha⟩ := hβ (rationalLinearForm F r b)
  refine ⟨a, funext fun i => ?_⟩
  change β a (fun j => if j = i then 1 else 0) = b i
  rw [ha]
  simp [rationalLinearForm, mul_ite]

/-- Haar Fourier uniqueness on the actual vector adelic quotient, tested
only by frequencies from X(F) via β, exactly the one-sided
surjectivity condition of Lemma 8.1(ii). -/
theorem vectorAdeleQuotient_pairing_fourier_unique_haar
    (ψ₀ : AddChar (Adele k F) ℂ)
    (hp : ∀ c : F, ψ₀ (algebraMap F (Adele k F) c) = 1)
    (hψc : Continuous ψ₀) (hψ₀ : ψ₀ ≠ 1)
    (m r : ℕ) (β : (Fin m → F) →ₗ[F] (Fin r → F) →ₗ[F] F)
    (hβ : Function.Surjective β)
    [MeasurableSpace (VectorAdeleQuotient k F r)]
    [BorelSpace (VectorAdeleQuotient k F r)]
    (μ : Measure (VectorAdeleQuotient k F r)) [Measure.IsHaarMeasure μ]
    (f : VectorAdeleQuotient k F r → ℂ) (hf : IsLocallyConstant f)
    (hz : ∀ a : Fin m → F, ∫ x, f x *
      rationalFrequency k F ψ₀ hp r (fun i => β a (fun j => if j = i then 1 else 0)) x ∂μ = 0) :
    f = 0 := by
  apply vectorAdeleQuotient_rational_fourier_unique_haar k F ψ₀ hp hψc hψ₀ r μ f hf
  intro b
  obtain ⟨a, rfl⟩ := pairing_coefficients_surjective F m r β hβ b
  exact hz a

end LiuV3

#print axioms LiuV3.rationalLinearForm
#print axioms LiuV3.pairing_coefficients_surjective
#print axioms LiuV3.vectorAdeleQuotient_pairing_fourier_unique_haar
