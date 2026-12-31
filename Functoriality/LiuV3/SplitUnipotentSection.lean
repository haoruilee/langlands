/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SplitUnipotentDescent
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Point decomposition using the scheme section
Actual scheme sections constructed by split-unipotent descent give a
bijection between the product of the kernel points and the quotient
points and the full group points over every allowed base algebra.
The section is a morphism of schemes, not assumed to be a homomorphism.
This is the algebraic part of the quotient-coordinate decomposition
in the root-exchange proof.

For any topological base algebra the decomposition is moreover a
homeomorphism, for the evaluation topology on scheme points and the
closed-subgroup embedding of the kernel (not an extra assumption of an
open continuous splitting).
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

section Topology
open Topology
open scoped TauCeti.PointTopology
variable [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_sectionPoints (s : E →ₐ[F] M) :
    Continuous (quotientSectionPoints R s) := by
  apply PointTopology.continuous_withConv_iff.mpr
  intro a
  change Continuous fun x : WithConv (M →ₐ[F] R) => x.ofConv (s a)
  exact PointTopology.continuous_eval_ofConv _

/-- A scheme section trivializes the actual topological extension as a
product of its kernel and quotient spaces. -/
noncomputable def quotientSectionPoints_homeomorph (h : IsShortExact p i)
    (s : E →ₐ[F] M) (hs : s.comp p.hom.toAlgHom = AlgHom.id F M) :
    (WithConv (N →ₐ[F] R) × WithConv (M →ₐ[F] R)) ≃ₜ WithConv (E →ₐ[F] R) := by
  let e := Equiv.ofBijective _ (quotientSectionPoints_mul_bijective R h s hs)
  have he (g : WithConv (E →ₐ[F] R)) :
      BialgHom.mapDomain i.hom (e.symm g).1 * quotientSectionPoints R s (e.symm g).2 = g :=
    e.apply_symm_apply g
  have hm (g : WithConv (E →ₐ[F] R)) :
      (e.symm g).2 = BialgHom.mapDomain p.hom g := by
    have hh := congrArg (BialgHom.mapDomain (A := R) p.hom) (he g)
    simpa only [map_mul, h.mapDomain_hom_mapDomain_hom_eq_one, one_mul,
      quotientSectionPoints_rightInverse R s hs] using hh
  have hn (g : WithConv (E →ₐ[F] R)) :
      BialgHom.mapDomain i.hom (e.symm g).1 =
        g * (quotientSectionPoints R s (BialgHom.mapDomain p.hom g))⁻¹ := by
    calc
      BialgHom.mapDomain i.hom (e.symm g).1 =
          BialgHom.mapDomain i.hom (e.symm g).1 * quotientSectionPoints R s (e.symm g).2 *
            (quotientSectionPoints R s (e.symm g).2)⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = g * (quotientSectionPoints R s (BialgHom.mapDomain p.hom g))⁻¹ := by
        rw [he g, hm g]
  refine
    { toEquiv := e
      continuous_toFun := ((BialgHom.continuous_mapDomain _).comp continuous_fst).mul
        ((continuous_sectionPoints R s).comp continuous_snd)
      continuous_invFun := ?_ }
  have hfst : Continuous (fun g : WithConv (E →ₐ[F] R) => (e.symm g).1) := by
    apply ((BialgHom.isEmbedding_mapDomain_of_surjective (R := R) i.hom h.surjective).isInducing.continuous_iff).mpr
    exact (continuous_id.mul (((continuous_sectionPoints R s).comp
      (BialgHom.continuous_mapDomain p.hom)).inv)).congr (fun g => (hn g).symm)
  have hsnd : Continuous (fun g : WithConv (E →ₐ[F] R) => (e.symm g).2) :=
    (BialgHom.continuous_mapDomain p.hom).congr (fun g => (hm g).symm)
  exact hfst.prodMk hsnd

end Topology

end LiuV3

#print axioms LiuV3.quotientSectionPoints_rightInverse
#print axioms LiuV3.quotientSectionPoints_mul_bijective
#print axioms LiuV3.continuous_sectionPoints
#print axioms LiuV3.quotientSectionPoints_homeomorph
