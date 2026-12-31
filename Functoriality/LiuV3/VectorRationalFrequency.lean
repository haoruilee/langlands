/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.AdeleRationalFrequency
import TauCeti.Algebra.Group.AddChar.Basic

/-!
# Rational frequencies on finite-dimensional adelic vector groups
The coordinate linear forms on a finite power of the actual adele ring
are given by rational coefficient vectors, assuming the character is
trivial on the full diagonal vector group. This derives the classification
from the proved scalar statement, not a perfect pairing assumption.
-/

namespace LiuV3
open Functoriality TauCeti
open scoped RestrictedProduct PlaceCompletionExtension

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- Coordinate injection of one adele into an adelic vector. -/
noncomputable def adeleCoordinate (r : ℕ) (i : Fin r) :
    Adele k F →+ (Fin r → Adele k F) := by
  classical
  exact
    { toFun := fun a j => if j = i then a else 0
      map_zero' := by ext j; simp
      map_add' := by
        intro a b
        ext j
        by_cases h : j = i <;> simp [h] }

theorem continuous_adeleCoordinate (r : ℕ) (i : Fin r) :
    Continuous (adeleCoordinate k F r i) := by
  classical
  apply continuous_pi
  intro j
  by_cases h : j = i
  · have he : (fun a : Adele k F => adeleCoordinate k F r i a j) = id := by
      funext a
      simp [adeleCoordinate, h]
    rw [he]
    exact continuous_id
  · simpa [adeleCoordinate, h] using (continuous_const : Continuous (fun _ : Adele k F => (0 : Adele k F)))

/-- Any continuous additive character of the adelic vector group,
trivial on the rational vectors, is the fixed scalar character
evaluated against a rational linear form. -/
theorem vector_adele_character_rational_frequency
    (r : ℕ) (ψ₀ : AddChar (Adele k F) ℂ) (χ : AddChar (Fin r → Adele k F) ℂ)
    (hψc : Continuous ψ₀) (hχc : Continuous χ) (hψ₀ : ψ₀ ≠ 1)
    (hp : ∀ c : F, ψ₀ (algebraMap F (Adele k F) c) = 1)
    (hq : ∀ c : Fin r → F, χ (fun i => algebraMap F (Adele k F) (c i)) = 1) :
    ∃ b : Fin r → F, ∀ a : Fin r → Adele k F,
      χ a = ψ₀ (∑ i, algebraMap F (Adele k F) (b i) * a i) := by
  classical
  let χi (i : Fin r) := χ.compAddMonoidHom (adeleCoordinate k F r i)
  have hχi (i : Fin r) : Continuous (χi i) :=
    hχc.comp (continuous_adeleCoordinate k F r i)
  have hdi (i : Fin r) (c : F) : χi i (algebraMap F (Adele k F) c) = 1 := by
    have hi := hq (fun j => if j = i then c else 0)
    have he : adeleCoordinate k F r i (algebraMap F (Adele k F) c) =
        fun j => algebraMap F (Adele k F) (if j = i then c else 0) := by
      ext j
      by_cases h : j = i <;> simp [adeleCoordinate, h]
    change χ (adeleCoordinate k F r i _) = 1
    rw [he]
    exact hi
  choose b hb using fun i : Fin r =>
    adele_character_rational_frequency k F ψ₀ (χi i) hψc (hχi i) hψ₀ hp (hdi i)
  refine ⟨b, fun a => ?_⟩
  have he : (∑ i, adeleCoordinate k F r i (a i)) = a := by
    ext j
    simp [adeleCoordinate, Finset.sum_apply]
  calc
    χ a = χ (∑ i, adeleCoordinate k F r i (a i)) := congrArg χ he.symm
    _ = ∏ i, χi i (a i) := by rw [χ.map_sum_eq_prod]; rfl
    _ = ∏ i, ψ₀ (algebraMap F (Adele k F) (b i) * a i) :=
      Finset.prod_congr rfl fun i _ => hb i (a i)
    _ = ψ₀ (∑ i, algebraMap F (Adele k F) (b i) * a i) := by rw [ψ₀.map_sum_eq_prod]

end LiuV3

#print axioms LiuV3.adeleCoordinate
#print axioms LiuV3.continuous_adeleCoordinate
#print axioms LiuV3.vector_adele_character_rational_frequency
