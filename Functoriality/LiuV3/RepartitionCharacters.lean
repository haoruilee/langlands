/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.FiniteFieldCharacters
import TauCeti.FieldTheory.FunctionField.Differential.Dimension

/-!
# Rational-frequency identification on the repartition space

For the bounded additive characters of the actual repartition space of
an algebraic function field (trivial on its diagonal and on a divisor
filtration), Weil differentials give the scalar-multiplication
classification. This is one step towards Liu v3 Lemma 8.1. In the
adelic setting one must still show restriction to repartitions is
dense, detects nontrivial continuous characters, and is bounded by
a divisor; then extend the equality back to the full adelic quotient.
-/
namespace LiuV3

open TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Finite k]

/-- A character trivial on the bounded subspace gives a Weil differential.
The bounded condition is explicit here, not an assumed adelic duality. -/
theorem exists_weilDifferential_of_bounded_character
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (χ : AddChar ↥(repartitionSpace k F) ℂ) (D : Divisor k F)
    (hχ : ∀ a ∈ submoduleOfAdeleFiltrationSupDiagonalRepartitions D, χ a = 1) :
    ∃ ω : Module.Dual k ↥(repartitionSpace k F),
      ω ∈ weilDifferentialSpace k F ∧ ∀ a, χ a = ψ (ω a) := by
  obtain ⟨ω, hω, -⟩ := existsUnique_linearFunctional_of_addChar ψ hψ χ
  refine ⟨ω, mem_weilDifferentialSpace_iff.mpr ⟨D,
    mem_weilDifferentialFiltration_iff.mpr ?_⟩, hω⟩
  intro a ha
  apply (finiteField_mulShift_bijective ψ hψ).injective
  ext b
  change ψ (ω a * b) = ψ (0 * b)
  rw [zero_mul, ψ.map_zero_eq_one, mul_comm]
  rw [← smul_eq_mul, ← map_smul, ← hω]
  exact hχ _ (Submodule.smul_mem _ b ha)

/-- On the actual repartition space, a nontrivial bounded additive
character gives all bounded characters by rational-frequency shifts,
using one-dimensionality of Weil differentials over the function field. -/
theorem repartitionCharacter_rational_frequency
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (ψ₀ χ : AddChar ↥(repartitionSpace k F) ℂ) (hψ₀ : ψ₀ ≠ 1)
    (D₀ D : Divisor k F)
    (hD₀ : ∀ a ∈ submoduleOfAdeleFiltrationSupDiagonalRepartitions D₀, ψ₀ a = 1)
    (hD : ∀ a ∈ submoduleOfAdeleFiltrationSupDiagonalRepartitions D, χ a = 1) :
    ∃ c : F, ∀ a, χ a = ψ₀ (repartitionMul hF c a) := by
  obtain ⟨ω₀, hw₀, he₀⟩ := exists_weilDifferential_of_bounded_character ψ hψ ψ₀ D₀ hD₀
  obtain ⟨ω, hw, he⟩ := exists_weilDifferential_of_bounded_character ψ hψ χ D hD
  have hwnz : ω₀ ≠ 0 := by
    intro hz
    apply hψ₀
    ext a
    rw [he₀, hz]
    simp
  obtain ⟨c, hc⟩ := exists_repartitionDualMul_eq hF hex hw₀ hwnz hw
  refine ⟨c, fun a => ?_⟩
  rw [he, ← hc, repartitionDualMul_apply_apply, ← he₀]

end LiuV3

#print axioms LiuV3.exists_weilDifferential_of_bounded_character
#print axioms LiuV3.repartitionCharacter_rational_frequency
