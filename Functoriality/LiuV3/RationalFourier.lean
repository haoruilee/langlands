/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.VectorRationalFrequency
import Functoriality.LiuV3.AdelicFourier

/-!
# Rational Fourier uniqueness on the actual vector adelic quotient

This combines actual rational-frequency classification with the previous
Bochner-integral Fourier uniqueness theorem. Vanishing for rational
frequency vectors suffices; there is no additional duality assumption.
The nilpotent group root-exchange and its integration/disintegration
identities still need to be proved on the actual group schemes.
-/

namespace LiuV3
open Functoriality TauCeti MeasureTheory
open scoped RestrictedProduct PlaceCompletionExtension

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

abbrev AdditiveAdeleQuotient := Adele k F ⧸ (algebraMap F (Adele k F) : F →+ Adele k F).range

variable (ψ₀ : AddChar (Adele k F) ℂ)
variable (hp : ∀ c : F, ψ₀ (algebraMap F (Adele k F) c) = 1)

/-- The character ψ₀(ca) descends to A/F for every rational frequency c. -/
noncomputable def scalarRationalFrequency (c : F) : AddChar (AdditiveAdeleQuotient k F) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift _ (ψ₀.mulShift (algebraMap F (Adele k F) c)).toAddMonoidHom (by
      rintro a ⟨x, rfl⟩
      change Additive.ofMul (ψ₀ (algebraMap F (Adele k F) c * algebraMap F (Adele k F) x)) = 0
      rw [← map_mul, hp]
      rfl))

@[simp]
theorem scalarRationalFrequency_mk (c : F) (a : Adele k F) :
    scalarRationalFrequency k F ψ₀ hp c (QuotientAddGroup.mk a) =
      ψ₀ (algebraMap F (Adele k F) c * a) := by
  simp [scalarRationalFrequency]

/-- Actual rational-frequency function on the quotient of a vector group. -/
noncomputable def rationalFrequency (r : ℕ) (b : Fin r → F) :
    VectorAdeleQuotient k F r → ℂ :=
  fun x => ∏ i, scalarRationalFrequency k F ψ₀ hp (b i) (x.toAdd i)

/-- All continuous characters of the actual vector adelic quotient have
the required rational-frequency formula. -/
theorem vectorAdeleQuotient_character_rational_frequency
    (hψc : Continuous ψ₀) (hψ₀ : ψ₀ ≠ 1)
    (r : ℕ) (χ : VectorAdeleQuotient k F r →* ℂ) (hχ : Continuous χ) :
    ∃ b : Fin r → F, (χ : VectorAdeleQuotient k F r → ℂ) =
      rationalFrequency k F ψ₀ hp r b := by
  classical
  let q : (Fin r → Adele k F) →+ (Fin r → AdditiveAdeleQuotient k F) :=
    { toFun := fun a i => QuotientAddGroup.mk (a i)
      map_zero' := by ext i; rfl
      map_add' := by intro a b; ext i; rfl }
  let χQ : AddChar (Fin r → AdditiveAdeleQuotient k F) ℂ :=
    AddChar.toMonoidHomEquiv.symm χ
  let χA : AddChar (Fin r → Adele k F) ℂ := χQ.compAddMonoidHom q
  have hq : Continuous q := continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  have hχA : Continuous χA := hχ.comp hq
  have hdiag (c : Fin r → F) :
      χA (fun i => algebraMap F (Adele k F) (c i)) = 1 := by
    have he : q (fun i => algebraMap F (Adele k F) (c i)) = 0 := by
      ext i
      change QuotientAddGroup.mk (algebraMap F (Adele k F) (c i)) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨c i, rfl⟩
    change χ (Multiplicative.ofAdd (q _)) = 1
    rw [he]
    exact map_one χ
  obtain ⟨b, hb⟩ := vector_adele_character_rational_frequency k F r ψ₀ χA hψc hχA hψ₀ hp hdiag
  refine ⟨b, funext fun x => ?_⟩
  choose a ha using fun i : Fin r => QuotientAddGroup.mk_surjective (x.toAdd i)
  have hx : x = Multiplicative.ofAdd (q a) := by
    apply Multiplicative.toAdd.injective
    funext i
    exact (ha i).symm
  calc
    χ x = χA a := by rw [hx]; rfl
    _ = ψ₀ (∑ i, algebraMap F (Adele k F) (b i) * a i) := hb a
    _ = ∏ i, ψ₀ (algebraMap F (Adele k F) (b i) * a i) := by rw [ψ₀.map_sum_eq_prod]
    _ = rationalFrequency k F ψ₀ hp r b x := by
      unfold rationalFrequency
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← ha i, scalarRationalFrequency_mk]

/-- Under the paper's nontrivial continuous additive character of A/F,
vanishing of all rational Fourier coefficients forces a locally constant
function on the actual compact vector quotient to vanish. -/
theorem vectorAdeleQuotient_rational_fourier_unique
    (hψc : Continuous ψ₀) (hψ₀ : ψ₀ ≠ 1) (r : ℕ)
    [MeasurableSpace (VectorAdeleQuotient k F r)]
    [BorelSpace (VectorAdeleQuotient k F r)]
    (μ : Measure (VectorAdeleQuotient k F r))
    [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    [T2Space (VectorAdeleQuotient k F r)]
    (f : VectorAdeleQuotient k F r → ℂ) (hf : IsLocallyConstant f)
    (hz : ∀ b : Fin r → F, ∫ x, f x * rationalFrequency k F ψ₀ hp r b x ∂μ = 0) :
    f = 0 := by
  apply vectorAdeleQuotient_fourier_unique k F r μ f hf
  intro χ hχ
  obtain ⟨b, hb⟩ := vectorAdeleQuotient_character_rational_frequency k F ψ₀ hp hψc hψ₀ r χ hχ
  change (∫ x, f x * (χ : VectorAdeleQuotient k F r → ℂ) x ∂μ) = 0
  rw [hb]
  exact hz b

end LiuV3

#print axioms LiuV3.scalarRationalFrequency
#print axioms LiuV3.scalarRationalFrequency_mk
#print axioms LiuV3.rationalFrequency
#print axioms LiuV3.vectorAdeleQuotient_character_rational_frequency
#print axioms LiuV3.vectorAdeleQuotient_rational_fourier_unique
