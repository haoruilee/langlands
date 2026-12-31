/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Linearizing additive characters over the exact finite constant field

An additive character on a vector space over a finite field has a unique
linear functional behind it, once a nontrivial character of the field
has been chosen. The vector space itself need not be finite-dimensional.
This is a prerequisite for identifying characters of the global function
field adelic quotient with Weil differentials. It does not assert adelic
self-duality or rational-frequency identification.
-/

namespace LiuV3

variable {k V : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V]

/-- All characters of a finite field are multiplicative shifts of a fixed
nontrivial character. -/
theorem finiteField_mulShift_bijective (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) :
    Function.Bijective ψ.mulShift := by
  classical
  letI := Fintype.ofFinite k
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ),
      (AddChar.card_eq (α := k)).symm⟩

/-- Restrict an additive character to the line through a vector. -/
def scalarSlice (χ : AddChar V ℂ) (v : V) : AddChar k ℂ :=
  χ.compAddMonoidHom
    { toFun := fun a => a • v
      map_zero' := zero_smul k v
      map_add' := fun a b => add_smul a b v }

/-- Every additive character is uniquely induced from a k-linear functional.
The proof identifies the scalar slice at each vector using finite-field
character duality, then derives linearity from the character identity. -/
theorem existsUnique_linearFunctional_of_addChar
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (χ : AddChar V ℂ) :
    ∃! ℓ : V →ₗ[k] k, ∀ v, χ v = ψ (ℓ v) := by
  classical
  have hj := finiteField_mulShift_bijective ψ hψ
  choose l hl using fun v : V => hj.surjective (scalarSlice χ v)
  have H (v : V) (a : k) : ψ (l v * a) = χ (a • v) :=
    DFunLike.congr_fun (hl v) a
  let ℓ : V →ₗ[k] k :=
    { toFun := l
      map_add' := by
        intro v w
        apply hj.injective
        ext a
        change ψ (l (v + w) * a) = ψ ((l v + l w) * a)
        calc
          ψ (l (v + w) * a) = χ (a • (v + w)) := H _ _
          _ = χ (a • v) * χ (a • w) := by rw [smul_add, χ.map_add_eq_mul]
          _ = ψ (l v * a) * ψ (l w * a) := by rw [H, H]
          _ = ψ ((l v + l w) * a) := by rw [add_mul, ψ.map_add_eq_mul]
      map_smul' := by
        intro b v
        apply hj.injective
        ext a
        change ψ (l (b • v) * a) = ψ ((b * l v) * a)
        calc
          ψ (l (b • v) * a) = χ (a • (b • v)) := H _ _
          _ = χ ((a * b) • v) := by rw [smul_smul]
          _ = ψ (l v * (a * b)) := (H _ _).symm
          _ = ψ ((b * l v) * a) := by congr 1; ac_rfl }
  refine ⟨ℓ, ?_, ?_⟩
  · intro v
    simpa [ℓ] using (H v 1).symm
  · intro l' hl'
    ext v
    apply hj.injective
    ext a
    change ψ (l' v * a) = ψ (l v * a)
    rw [H, hl' (a • v), map_smul]
    simp [smul_eq_mul, mul_comm]

end LiuV3

#print axioms LiuV3.finiteField_mulShift_bijective
#print axioms LiuV3.existsUnique_linearFunctional_of_addChar
