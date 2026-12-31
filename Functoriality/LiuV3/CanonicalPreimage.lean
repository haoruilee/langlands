/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage

/-! Construct the two preimage diagrams in Liu v3 Lemma 8.1 from
the single quotient map and the closed subgroup inclusions. The
general exact preimage theorem in TauCeti is applied to the
actual Hopf ideals; the two given coordinate algebras are recovered
by the canonical quotient and kernel isomorphisms. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
open _root_.CommHopfAlgCat.Hom
universe u
variable {F : Type u} [Field F]
variable {Q N K P : _root_.CommHopfAlgCat.{u} F}
variable (p : Q ⟶ N) (e : Q ⟶ P) (he : Function.Surjective e.hom)

/-- The coordinate ring of the scheme-theoretic inverse image of
the closed subgroup Spec P ⊂ Spec Q. -/
noncomputable abbrev preimageAlgebra :=
  _root_.CommHopfAlgCat.quotient N ((HopfIdeal.kerOfSurjective e.hom he).map p.hom)

/-- Inclusion of the preimage as a closed subgroup. -/
noncomputable def preimageInclusion : N ⟶ preimageAlgebra p e he :=
  _root_.CommHopfAlgCat.mkQuotient N _

/-- Restricted quotient map to the original specified subgroup P. -/
noncomputable def preimageProjection : P ⟶ preimageAlgebra p e he :=
  (e.quotientKerOfSurjectiveIso he).inv ≫
    _root_.CommHopfAlgCat.quotientMap (HopfIdeal.kerOfSurjective e.hom he) _ p le_rfl

theorem preimageInclusion_surjective : Function.Surjective (preimageInclusion p e he).hom :=
  _root_.CommHopfAlgCat.mkQuotient_surjective N _

theorem preimageProjection_square :
    p ≫ preimageInclusion p e he = e ≫ preimageProjection p e he := by
  unfold preimageProjection preimageInclusion
  rw [← Category.assoc, _root_.CommHopfAlgCat.Hom.comp_quotientKerOfSurjectiveIso_inv,
    _root_.CommHopfAlgCat.mkQuotient_comp_quotientMap]

variable {p} {i : N ⟶ K}

/-- Map from the preimage coordinate algebra to the given kernel,
using the canonical kernel isomorphism of the original exact sequence. -/
noncomputable def preimageKernel (h : IsShortExact p i) : preimageAlgebra p e he ⟶ K :=
  liftQuotient ((HopfIdeal.kerOfSurjective e.hom he).map p.hom)
    (_root_.CommHopfAlgCat.mkQuotient N (kernelHopfIdeal p)) (by
      rw [_root_.CommHopfAlgCat.mkQuotient_ker, kernelHopfIdeal_def]
      exact HopfIdeal.map_mono _ (HopfIdeal.le_augmentation _ _ _)) ≫ h.kernelIso.hom

theorem preimageKernel_square (h : IsShortExact p i) :
    preimageInclusion p e he ≫ preimageKernel e he h = i := by
  unfold preimageKernel preimageInclusion
  rw [← Category.assoc, _root_.CommHopfAlgCat.mkQuotient_comp_liftQuotient,
    h.mkQuotient_comp_kernelIso_hom]

/-- The inverse image is an extension of the specified subgroup by the
specified kernel. This follows from the previously proved scheme
base-change theorem, not from an additional hypothesis. -/
theorem preimage_exact (h : IsShortExact p i) :
    IsShortExact (preimageProjection p e he) (preimageKernel e he h) := by
  let I := HopfIdeal.kerOfSurjective e.hom he
  have h₀ := isShortExact_quotientMap p h.faithfullyFlat I
  have h₁ := h₀.of_iso (e.quotientKerOfSurjectiveIso he)
    (Iso.refl (preimageAlgebra p e he)) h.kernelIso
  simpa only [preimageProjection,preimageKernel,I,Iso.refl_hom,Iso.refl_inv,
    Category.comp_id,Category.id_comp] using h₁

/-- Finite type is inherited by the actual closed preimage. -/
theorem preimage_finiteType [Algebra.FiniteType F N] :
    Algebra.FiniteType F (preimageAlgebra p e he) :=
  Algebra.FiniteType.of_surjective (preimageInclusion p e he).hom.toAlgHom
    (preimageInclusion_surjective p e he)

end LiuV3

#print axioms LiuV3.preimageInclusion_surjective
#print axioms LiuV3.preimageProjection_square
#print axioms LiuV3.preimageKernel_square
#print axioms LiuV3.preimage_exact
#print axioms LiuV3.preimage_finiteType
