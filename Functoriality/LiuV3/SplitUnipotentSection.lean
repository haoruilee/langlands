/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SplitUnipotentDescent

/-!
# Point decomposition using the scheme section
Actual scheme sections constructed by split-unipotent descent give a
bijection between the product of the kernel points and the quotient
points and the full group points over every allowed base algebra.
The section is a morphism of schemes, not assumed to be a homomorphism.
This is the algebraic part of the quotient-coordinate decomposition
in the root-exchange proof; measure disintegration is not yet asserted.
-/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality WithConv
universe u
variable {F : Type u} [CommRing F]
variable {M E N : _root_.CommHopfAlgCat.{u} F} {p : M ⟶ E} {i : E ⟶ N}
variable (R : Type u) [CommRing R] [Algebra F R]

/-- Applying a scheme section to an algebra-valued point. -/
def quotientSectionPoints (s : E →ₐ[F] M) (m : WithConv (M →ₐ[F] R)) :
    WithConv (E →ₐ[F] R) := toConv (m.ofConv.comp s)

/-- The section lifts every quotient point. -/
theorem quotientSectionPoints_rightInverse (s : E →ₐ[F] M)
    (hs : s.comp p.hom.toAlgHom = AlgHom.id F M)
    (m : WithConv (M →ₐ[F] R)) :
    BialgHom.mapDomain p.hom (quotientSectionPoints R s m) = m := by
  apply WithConv.ofConv_injective
  change (m.ofConv.comp s).comp p.hom.toAlgHom = m.ofConv
  rw [AlgHom.comp_assoc, hs, AlgHom.comp_id]

/-- The product of the scheme kernel and the quotient, via a section,
is bijective on points for every base algebra. -/
theorem quotientSectionPoints_mul_bijective (h : IsShortExact p i)
    (s : E →ₐ[F] M) (hs : s.comp p.hom.toAlgHom = AlgHom.id F M) :
    Function.Bijective (fun x : WithConv (N →ₐ[F] R) × WithConv (M →ₐ[F] R) =>
      BialgHom.mapDomain i.hom x.1 * quotientSectionPoints R s x.2) := by
  constructor
  · rintro ⟨n,m⟩ ⟨n',m'⟩ he
    have hm : m = m' := by
      have hh := congrArg (BialgHom.mapDomain (A := R) p.hom) he
      simpa only [map_mul, h.mapDomain_hom_mapDomain_hom_eq_one, one_mul,
        quotientSectionPoints_rightInverse R s hs] using hh
    subst m'
    have hn : n = n' := BialgHom.mapDomain_injective_of_surjective i.hom h.surjective
      (mul_right_cancel he)
    cases hn
    rfl
  · intro g
    let m := BialgHom.mapDomain p.hom g
    let l := quotientSectionPoints R s m
    have hk : g * l⁻¹ ∈ (BialgHom.mapDomain (A := R) p.hom).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      change m * (BialgHom.mapDomain p.hom (quotientSectionPoints R s m))⁻¹ = 1
      rw [quotientSectionPoints_rightInverse R s hs, mul_inv_cancel]
    obtain ⟨n, hn⟩ := (h.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of F R)).le hk
    refine ⟨⟨n,m⟩, ?_⟩
    change BialgHom.mapDomain i.hom n * l = g
    change BialgHom.mapDomain i.hom n = g * l⁻¹ at hn
    rw [hn, inv_mul_cancel_right]

/-- A section and the decomposition are obtained from the actual
split-unipotent hypothesis; no section is assumed in this result. -/
theorem exists_splitGaFiltered_point_decomposition (h : IsShortExact p i)
    (hN : SplitGaFiltered N) :
    ∃ s : E →ₐ[F] M, s.comp p.hom.toAlgHom = AlgHom.id F M ∧
      Function.Bijective (fun x : WithConv (N →ₐ[F] R) × WithConv (M →ₐ[F] R) =>
        BialgHom.mapDomain i.hom x.1 * quotientSectionPoints R s x.2) := by
  obtain ⟨s, hs⟩ := exists_splitGaFiltered_quotient_section h hN
  exact ⟨s, hs, quotientSectionPoints_mul_bijective R h s hs⟩

end LiuV3

#print axioms LiuV3.quotientSectionPoints_rightInverse
#print axioms LiuV3.quotientSectionPoints_mul_bijective
#print axioms LiuV3.exists_splitGaFiltered_point_decomposition
