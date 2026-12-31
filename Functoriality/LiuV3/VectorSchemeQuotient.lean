/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.VectorSchemePoints
import Functoriality.LiuV3.AdelicFourier

/-! Connecting the affine vector group specified by its coordinate Hopf
algebra to the compact vector quotient used in the Fourier argument. -/
namespace LiuV3
open CategoryTheory TauCeti Functoriality Topology WithConv
open scoped TauCeti.PointTopology RestrictedProduct PlaceCompletionExtension
variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {M : Type} [AddCommGroup M] [Module F M] {r : ℕ} (b : Module.Basis (Fin r) F M)

/-- A vector-scheme adelic point maps to its actual compact quotient by
rational points. The quotient map is coordinatewise reduction modulo F. -/
noncomputable def vectorSchemeQuotientMap :
    SchemePoints F (_root_.CommHopfAlgCat.of F (SymmetricAlgebra F M)) (Adele k F) →*
      VectorAdeleQuotient k F r where
  toFun x := Multiplicative.ofAdd (fun j =>
    QuotientAddGroup.mk ((vectorSchemePointsMulEquiv b (Adele k F) x).toAdd j))
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext j
    simp [map_one]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext j
    simp only [map_mul]
    rfl

theorem vectorSchemeQuotientMap_surjective :
    Function.Surjective (vectorSchemeQuotientMap k F b) := by
  intro v
  choose a ha using fun j => QuotientAddGroup.mk_surjective (v.toAdd j)
  refine ⟨(vectorSchemePointsMulEquiv b (Adele k F)).symm (Multiplicative.ofAdd a), ?_⟩
  apply Multiplicative.toAdd.injective
  funext j
  change QuotientAddGroup.mk ((vectorSchemePointsMulEquiv b (Adele k F)
    ((vectorSchemePointsMulEquiv b (Adele k F)).symm (Multiplicative.ofAdd a))).toAdd j) = _
  rw [MulEquiv.apply_symm_apply]
  exact ha j

/-- The kernel is exactly the diagonal rational points, including in
positive characteristic. No assumed identification of quotient kernels. -/
theorem vectorSchemeQuotientMap_ker :
    (vectorSchemeQuotientMap k F b).ker =
      (schemeRational k F (_root_.CommHopfAlgCat.of F (SymmetricAlgebra F M))).range := by
  ext x
  constructor
  · intro hx
    have hz (j : Fin r) : QuotientAddGroup.mk
        ((vectorSchemePointsMulEquiv b (Adele k F) x).toAdd j) =
          (0 : Adele k F ⧸ (algebraMap F (Adele k F) : F →+ Adele k F).range) :=
      congrFun (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hx)) j
    choose a ha using fun j => (QuotientAddGroup.eq_zero_iff _).mp (hz j)
    let y := (vectorSchemePointsMulEquiv b F).symm (Multiplicative.ofAdd a)
    refine ⟨y, ?_⟩
    apply (vectorSchemePointsMulEquiv b (Adele k F)).injective
    apply Multiplicative.toAdd.injective
    funext j
    change (vectorSchemePointsMulEquiv b (Adele k F)
      (AlgHom.mapValue (Algebra.ofId F (Adele k F)) y)).toAdd j = _
    rw [vectorSchemePointsMulEquiv_mapValue, show vectorSchemePointsMulEquiv b F y = Multiplicative.ofAdd a
      from MulEquiv.apply_symm_apply _ _]
    exact ha j
  · rintro ⟨y,rfl⟩
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    funext j
    change QuotientAddGroup.mk ((vectorSchemePointsMulEquiv b (Adele k F)
      (AlgHom.mapValue (Algebra.ofId F (Adele k F)) y)).toAdd j) = 0
    rw [vectorSchemePointsMulEquiv_mapValue]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨_,rfl⟩

/-- The quotient map is open and continuous: it is a topological
coordinate equivalence followed by a product of open quotient maps. -/
theorem vectorSchemeQuotientMap_isOpenQuotientMap :
    IsOpenQuotientMap (vectorSchemeQuotientMap k F b) := by
  let e := vectorSchemePointsContinuousMulEquiv b (Adele k F)
  have h : IsOpenQuotientMap (fun v : Fin r → Adele k F => fun j =>
      (QuotientAddGroup.mk (v j) :
        Adele k F ⧸ (algebraMap F (Adele k F) : F →+ Adele k F).range)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact h.comp (e.toHomeomorph.isOpenQuotientMap)

end LiuV3

#print axioms LiuV3.vectorSchemeQuotientMap_surjective
#print axioms LiuV3.vectorSchemeQuotientMap_ker
#print axioms LiuV3.vectorSchemeQuotientMap_isOpenQuotientMap
