/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import Functoriality.LiuV3.SplitUnipotentDescent

/-! Construct the two preimage diagrams in Liu v3 Lemma 8.1 from
the single quotient map and the closed subgroup inclusions. The
general exact preimage theorem in TauCeti is applied to the
actual Hopf ideals; the two given coordinate algebras are recovered
by the canonical quotient and kernel isomorphisms.
`preimage_points` checks that the construction really is the preimage:
on R-valued points, for every base algebra R, it is the inverse image
of the given subgroup. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
open _root_.CommHopfAlgCat.Hom WithConv
universe u

section ExactDiagram
variable {F : Type u} [CommRing F]
variable {Q N K P L : _root_.CommHopfAlgCat.{u} F}
variable {p : Q ⟶ N} {i : N ⟶ K} {pL : P ⟶ L} {iL : L ⟶ K}
variable (j : N ⟶ L) (e : Q ⟶ P)

/-- A commuting diagram with the same split kernel represents the
preimage on all algebra-valued points. The only lifting fact needed is
the proved descent theorem for the split kernel. -/
theorem schemeExactDiagram_preimage_points
    (hN : IsShortExact p i) (hL : IsShortExact pL iL) (hK : SplitGaFiltered K)
    (hsq : p ≫ j = e ≫ pL) (hsqK : j ≫ iL = i)
    (R : Type u) [CommRing R] [Algebra F R]
    (g : WithConv (N →ₐ[F] R)) :
    (∃ x : WithConv (P →ₐ[F] R),
      BialgHom.mapDomain p.hom g = BialgHom.mapDomain e.hom x) ↔
      ∃ l : WithConv (L →ₐ[F] R), BialgHom.mapDomain j.hom l = g := by
  let pR := BialgHom.mapDomain (A := R) p.hom
  let pLR := BialgHom.mapDomain (A := R) pL.hom
  let iR := BialgHom.mapDomain (A := R) i.hom
  let iLR := BialgHom.mapDomain (A := R) iL.hom
  let jR := BialgHom.mapDomain (A := R) j.hom
  let eR := BialgHom.mapDomain (A := R) e.hom
  have hc : pR.comp jR = eR.comp pLR := by
    dsimp [pR,jR,eR,pLR]
    rw [← BialgHom.mapDomain_comp, ← BialgHom.mapDomain_comp,
      ← _root_.CommHopfAlgCat.hom_comp, ← _root_.CommHopfAlgCat.hom_comp, hsq]
  have hck : jR.comp iLR = iR := by
    dsimp [jR,iLR,iR]
    rw [← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, hsqK]
  change (∃ x, pR g = eR x) ↔ ∃ l, jR l = g
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨l,hl⟩ := mapDomain_surjective_of_splitGaFiltered_kernel R hL hK x
    have hk : g*(jR l)⁻¹ ∈ pR.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hx]
      have hpl : pR (jR l) = eR (pLR l) := DFunLike.congr_fun hc l
      rw [hpl,hl,mul_inv_cancel]
    obtain ⟨n,hn⟩ : ∃ n : WithConv (K →ₐ[F] R), iR n = g*(jR l)⁻¹ :=
      (hN.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of F R)).le hk
    refine ⟨iLR n*l,?_⟩
    rw [map_mul]
    have hn' : jR (iLR n) = iR n := DFunLike.congr_fun hck n
    rw [hn',hn,inv_mul_cancel_right]
  · rintro ⟨l,rfl⟩
    exact ⟨pLR l,DFunLike.congr_fun hc l⟩

end ExactDiagram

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

/-- The canonical preimage is the scheme-theoretic inverse image of the
closed subgroup `Spec P ⊂ Spec Q` on R-valued points, for every base
algebra R: a point g of N lies in the preimage iff its image p(g) lies in P. -/
theorem preimage_points (h : IsShortExact p i) (hK : SplitGaFiltered K)
    (R : Type u) [CommRing R] [Algebra F R] (g : WithConv (N →ₐ[F] R)) :
    (∃ x : WithConv (P →ₐ[F] R),
      BialgHom.mapDomain p.hom g = BialgHom.mapDomain e.hom x) ↔
      ∃ l : WithConv (preimageAlgebra p e he →ₐ[F] R),
        BialgHom.mapDomain (preimageInclusion p e he).hom l = g :=
  schemeExactDiagram_preimage_points (preimageInclusion p e he) e h (preimage_exact e he h) hK
    (preimageProjection_square p e he) (preimageKernel_square e he h) R g

end LiuV3

#print axioms LiuV3.schemeExactDiagram_preimage_points

#print axioms LiuV3.preimageInclusion_surjective
#print axioms LiuV3.preimageProjection_square
#print axioms LiuV3.preimageKernel_square
#print axioms LiuV3.preimage_exact
#print axioms LiuV3.preimage_finiteType
#print axioms LiuV3.preimage_points
