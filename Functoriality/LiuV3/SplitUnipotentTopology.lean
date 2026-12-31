/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SplitUnipotentSection
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Topological section coordinates of an actual split-unipotent quotient

For any topological base algebra, the actual group-point decomposition
induced by a scheme section is a homeomorphism. This uses the evaluation
topology on scheme points and the closed-subgroup embedding of the
kernel, not an extra assumption of an open continuous splitting.
-/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Topology WithConv
open scoped TauCeti.PointTopology
universe u
variable {F : Type u} [CommRing F]
variable {M E N : _root_.CommHopfAlgCat.{u} F} {p : M ⟶ E} {i : E ⟶ N}
variable (R : Type u) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]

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

/-- The topological product is constructed from splitness itself. -/
theorem exists_splitGaFiltered_points_homeomorph (h : IsShortExact p i)
    (hN : SplitGaFiltered N) :
    Nonempty ((WithConv (N →ₐ[F] R) × WithConv (M →ₐ[F] R)) ≃ₜ WithConv (E →ₐ[F] R)) := by
  obtain ⟨s, hs⟩ := exists_splitGaFiltered_quotient_section h hN
  exact ⟨quotientSectionPoints_homeomorph R h s hs⟩

end LiuV3

#print axioms LiuV3.continuous_sectionPoints
#print axioms LiuV3.quotientSectionPoints_homeomorph
#print axioms LiuV3.exists_splitGaFiltered_points_homeomorph
