/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SplitUnipotentCompact
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Topology
import Mathlib.LinearAlgebra.Basis.Defs

/-! Coordinate equivalence for the actual affine vector group
Spec(Sym M), natural in every value algebra and in the point topology. -/
namespace LiuV3
open CategoryTheory TauCeti WithConv SymmetricAlgebra Topology
open scoped TauCeti.PointTopology
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]
variable {r : ℕ} (b : Module.Basis (Fin r) F M)
variable (A : Type) [CommRing A] [Algebra F A]

/-- Every vector-scheme point, over every value algebra, is given by its
coordinates on a basis of linear generators. -/
noncomputable def vectorSchemePointsMulEquiv :
    WithConv (SymmetricAlgebra F M →ₐ[F] A) ≃* Multiplicative (Fin r → A) :=
  AdditiveGroup.pointsMulEquiv.trans ((b.constr F (M' := A)).symm.toAddEquiv.toMultiplicative)

theorem vectorSchemePointsMulEquiv_apply (x : WithConv (SymmetricAlgebra F M →ₐ[F] A))
    (j : Fin r) :
    (vectorSchemePointsMulEquiv b A x).toAdd j = x.ofConv (ι F M (b j)) :=
  AdditiveGroup.toAdd_pointsMulEquiv_apply x (b j)

theorem vectorSchemePointsMulEquiv_symm_apply
    (v : Multiplicative (Fin r → A)) (j : Fin r) :
    ((vectorSchemePointsMulEquiv b A).symm v).ofConv (ι F M (b j)) = v.toAdd j := by
  rw [← vectorSchemePointsMulEquiv_apply b A, MulEquiv.apply_symm_apply]

/-- The equivalence is natural under extension of the value algebra. -/
theorem vectorSchemePointsMulEquiv_mapValue {B : Type} [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) (x : WithConv (SymmetricAlgebra F M →ₐ[F] A)) (j : Fin r) :
    (vectorSchemePointsMulEquiv b B (AlgHom.mapValue f x)).toAdd j =
      f ((vectorSchemePointsMulEquiv b A x).toAdd j) := by
  rw [vectorSchemePointsMulEquiv_apply, vectorSchemePointsMulEquiv_apply]
  rfl

/-- The coordinate equivalence is a topological group equivalence,
not just a bijection. This identifies the scheme point topology with
the topology of the actual finite power of the value ring. -/
noncomputable def vectorSchemePointsContinuousMulEquiv
    [TopologicalSpace A] [IsTopologicalRing A] :
    WithConv (SymmetricAlgebra F M →ₐ[F] A) ≃ₜ* Multiplicative (Fin r → A) where
  toMulEquiv := vectorSchemePointsMulEquiv b A
  continuous_toFun := by
    apply continuous_ofAdd.comp
    apply continuous_pi
    intro j
    exact (PointTopology.continuous_eval_ofConv (ι F M (b j))).congr
      (fun x => (vectorSchemePointsMulEquiv_apply b A x j).symm)
  continuous_invFun := by
    have h := adjoin_range_ι_comp_eq_top_of_span_eq_top b b.span_eq
    refine ((PointTopology.isEmbedding_eval_generators h).comp
      PointTopology.isHomeomorph_ofConv.isEmbedding).continuous_iff.2 (continuous_pi fun j => ?_)
    exact ((continuous_apply j).comp continuous_toAdd).congr
      (fun v => (vectorSchemePointsMulEquiv_symm_apply b A v j).symm)

end LiuV3

#print axioms LiuV3.vectorSchemePointsMulEquiv
#print axioms LiuV3.vectorSchemePointsMulEquiv_mapValue
#print axioms LiuV3.vectorSchemePointsContinuousMulEquiv
