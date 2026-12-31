/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.Group.ZExtension.HilbertNinety
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
import TauCeti.RingTheory.Flat.Amitsur.Basic

/-!
# Descent for the additive group, over arbitrary affine base rings
The fppf cocycles of Ga are coboundaries by additive Amitsur exactness.
Consequently, an exact sequence of actual affine group schemes with
kernel Ga is surjective on points over *every* base algebra, not just
over fields. This is a prerequisite for the split-unipotent lift in
Liu v3 Lemma 8.1.
-/

namespace LiuV3

open CategoryTheory TauCeti TauCeti.CommHopfAlgCat WithConv
open Algebra.TensorProduct TensorProduct Functoriality
open scoped TensorProduct

universe u

variable {F : Type u} [CommRing F]
variable {R C : Type u} [CommRing R] [CommRing C]
variable [Algebra F R] [Algebra F C] [Algebra R C] [IsScalarTower F R C]
variable [Module.FaithfullyFlat R C]

/-- Every faithfully flat descent cocycle of the actual Ga group scheme is
a coboundary, using the scalar additive Amitsur theorem. -/
theorem ga_isDescentCoboundary
    (n : WithConv (SymmetricAlgebra F F →ₐ[F] C ⊗[R] C))
    (hn : IsDescentCocycle n) : IsDescentCoboundary n := by
  let c := Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv n)
  have hc : Algebra.TensorProduct.map (.id R C)
        (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] C) c +
        (1 : C) ⊗ₜ[R] c =
      Algebra.TensorProduct.map (.id R C)
        (Algebra.TensorProduct.includeRight : C →ₐ[R] C ⊗[R] C) c := by
    unfold IsDescentCocycle at hn
    have h := congrArg (fun x => Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv x)) hn
    simp only [map_mul] at h
    change (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue (coproj₁₂ F R C) n)).toAdd +
      (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue (coproj₂₃ F R C) n)).toAdd =
      (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue (coproj₁₃ F R C) n)).toAdd at h
    simp only [AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue] at h
    exact h
  obtain ⟨b, hb⟩ := TauCeti.Amitsur.exists_tmul_one_sub_one_tmul_eq hc
  refine ⟨(AdditiveGroup.gaPointsMulEquiv (R := F) (A := C)).symm (Multiplicative.ofAdd b), ?_⟩
  apply (AdditiveGroup.gaPointsMulEquiv (R := F) (A := C ⊗[R] C)).injective
  apply Multiplicative.toAdd.injective
  rw [map_mul, map_inv]
  change c = (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue (coprojLeft F R C)
      (AdditiveGroup.gaPointsMulEquiv.symm (Multiplicative.ofAdd b)))).toAdd -
    (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue (coprojRight F R C)
      (AdditiveGroup.gaPointsMulEquiv.symm (Multiplicative.ofAdd b)))).toAdd
  rw [AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue, AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue,
    MulEquiv.apply_symm_apply]
  change c = b ⊗ₜ[R] 1 - 1 ⊗ₜ[R] b
  exact hb.symm

/-- Exact sequences with kernel Ga lift arbitrary algebra-valued points.
The kernel is identified as the actual additive group, not a point group. -/
theorem mapDomain_surjective_of_ga_kernel
    {M E N : _root_.CommHopfAlgCat.{u} F} {p : M ⟶ E} {i : E ⟶ N}
    (h : IsShortExact p i)
    (e : N ≅ _root_.CommHopfAlgCat.of F (SymmetricAlgebra F F)) :
    Function.Surjective (BialgHom.mapDomain (A := R) p.hom) := by
  apply Functoriality.mapDomain_surjective_of_isShortExact R h
  intro S _ _ _ _ _ n hn
  have hc := ga_isDescentCoboundary (BialgHom.mapDomain e.inv.hom n)
    (hn.mapDomain e.inv.hom)
  have hh := hc.mapDomain e.hom.hom
  have he : BialgHom.mapDomain e.hom.hom (BialgHom.mapDomain e.inv.hom n) = n := by
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp,
      Iso.hom_inv_id]
    change BialgHom.mapDomain (BialgHom.id F N) n = n
    rw [BialgHom.mapDomain_id, MonoidHom.id_apply]
  rwa [he] at hh

end LiuV3

#print axioms LiuV3.ga_isDescentCoboundary
#print axioms LiuV3.mapDomain_surjective_of_ga_kernel
