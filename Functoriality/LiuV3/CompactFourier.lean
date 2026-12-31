/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The finite-quotient Fourier bridge needed for Lemma 8.1 (v3, p. 93)

Every locally constant complex function on a compact abelian topological
group is a finite linear combination of continuous characters. The
finite quotient and the character system are *constructed*, not supplied
as arbitrary finite data. This is the analytic ingredient for Fourier
uniqueness on Y(A)/Y(F). The adelic self-duality and root-exchange
coefficient identities still have to be proved for the actual algebraic
groups.
-/

namespace LiuV3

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

end LiuV3

#print axioms LiuV3.locallyConstant_mem_span_continuousCharacters
