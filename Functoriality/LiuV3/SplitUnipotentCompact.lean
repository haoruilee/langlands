/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SplitUnipotentSection
import Functoriality.FunctionField.AdeleQuotient
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Topology
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# Compact fundamental sets for split-unipotent adelic points

Use a Ga filtration and the actual scheme-theoretic sections proved by
faithfully flat descent. This supplies compactness of rational quotients
for general split-unipotent groups, rather than only parabolic radicals.
-/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality WithConv Topology
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

abbrev SchemePoints (H : _root_.CommHopfAlgCat.{0} F) (A : Type) [CommRing A] [Algebra F A] :=
  WithConv (H →ₐ[F] A)

noncomputable def schemeRational (H : _root_.CommHopfAlgCat.{0} F) :
    SchemePoints F H F →* SchemePoints F H (Adele k F) :=
  AlgHom.mapValue (Algebra.ofId F (Adele k F))

/-- An actual compact set meeting every left rational coset. -/
def HasAdelicCompactCover (H : _root_.CommHopfAlgCat.{0} F) : Prop :=
  ∃ K : Set (SchemePoints F H (Adele k F)), IsCompact K ∧
    ∀ g, ∃ γ : SchemePoints F H F, ∃ x ∈ K, g = schemeRational k F H γ * x

/-- Morphisms of group schemes commute with rational embeddings. -/
theorem schemeRational_mapDomain {G H : _root_.CommHopfAlgCat.{0} F} (f : G ⟶ H)
    (a : SchemePoints F H F) :
    BialgHom.mapDomain f.hom (schemeRational k F H a) =
      schemeRational k F G (BialgHom.mapDomain f.hom a) := by
  exact (BialgHom.mapDomain_mapValue_apply _ _ _).symm.symm

/-- The actual scheme section is continuous on adelic points. -/
theorem continuous_quotientSectionPoints
    {M E : _root_.CommHopfAlgCat.{0} F} (s : E →ₐ[F] M) :
    Continuous (quotientSectionPoints (Adele k F) s) := by
  apply PointTopology.continuous_withConv_iff.mpr
  intro a
  change Continuous fun x : SchemePoints F M (Adele k F) => x.ofConv (s a)
  exact PointTopology.continuous_eval_ofConv _

/-- Ga admits a compact fundamental set by the actual additive
adelic decomposition A = F + C. -/
theorem hasAdelicCompactCover_ga :
    HasAdelicCompactCover k F (_root_.CommHopfAlgCat.of F (SymmetricAlgebra F F)) := by
  let H := _root_.CommHopfAlgCat.of F (SymmetricAlgebra F F)
  obtain ⟨C, hC, -, hcover⟩ := Adele.exists_isCompact_isOpen_forall_exists_sub_mem k F
  let e := AdditiveGroup.gaPointsContinuousMulEquiv F (Adele k F)
  let er := AdditiveGroup.gaPointsMulEquiv (R := F) (A := F)
  let K : Set (SchemePoints F H (Adele k F)) :=
    (fun a : Adele k F => e.symm (Multiplicative.ofAdd a)) '' (C : Set (Adele k F))
  have hcont : Continuous (fun a : Adele k F => e.symm (Multiplicative.ofAdd a)) :=
    e.symm.continuous.comp continuous_ofAdd
  refine ⟨K, hC.image hcont, ?_⟩
  intro g
  let a := (e g).toAdd
  obtain ⟨c, hc⟩ := hcover a
  let γ := er.symm (Multiplicative.ofAdd c)
  let x := e.symm (Multiplicative.ofAdd (a - algebraMap F (Adele k F) c))
  refine ⟨γ, x, ⟨_, hc, rfl⟩, ?_⟩
  apply (AdditiveGroup.gaPointsMulEquiv (R := F) (A := Adele k F)).injective
  apply Multiplicative.toAdd.injective
  rw [map_mul]
  change a = (AdditiveGroup.gaPointsMulEquiv (schemeRational k F H γ)).toAdd +
    (AdditiveGroup.gaPointsMulEquiv x).toAdd
  have hγ : (AdditiveGroup.gaPointsMulEquiv (schemeRational k F H γ)).toAdd =
      algebraMap F (Adele k F) c := by
    calc
      _ = (Algebra.ofId F (Adele k F)) ((AdditiveGroup.gaPointsMulEquiv γ).toAdd) :=
        AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue (Algebra.ofId F (Adele k F)) γ
      _ = _ := by dsimp [γ, er]; rw [MulEquiv.apply_symm_apply]; rfl
  rw [hγ]
  simp only [x, e, AdditiveGroup.gaPointsContinuousMulEquiv_symm_apply,
    MulEquiv.apply_symm_apply]
  change a = algebraMap F (Adele k F) c + (a - algebraMap F (Adele k F) c)
  abel

/-- Compact fundamental sets transfer across a group-scheme isomorphism. -/
theorem HasAdelicCompactCover.of_iso {G H : _root_.CommHopfAlgCat.{0} F}
    (hG : HasAdelicCompactCover k F G) (e : H ≅ G) :
    HasAdelicCompactCover k F H := by
  obtain ⟨K, hK, hcover⟩ := hG
  let f := BialgHom.mapDomain (A := Adele k F) e.hom.hom
  refine ⟨f '' K, hK.image (BialgHom.continuous_mapDomain _), ?_⟩
  intro g
  let y := BialgHom.mapDomain (A := Adele k F) e.inv.hom g
  obtain ⟨γ, x, hx, he⟩ := hcover y
  have he' : f y = g := by
    dsimp [f,y]
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp,
      Iso.hom_inv_id]
    change BialgHom.mapDomain (BialgHom.id F H) g = g
    rw [BialgHom.mapDomain_id, MonoidHom.id_apply]
  refine ⟨BialgHom.mapDomain e.hom.hom γ, f x, ⟨x, hx, rfl⟩, ?_⟩
  rw [← he', he, map_mul]
  congr 1

/-- Compact coverings for a quotient and its split-unipotent kernel
give a compact covering of the extension. -/
theorem hasAdelicCompactCover_extension
    {M E N : _root_.CommHopfAlgCat.{0} F} {p : M ⟶ E} {i : E ⟶ N}
    (h : IsShortExact p i) (hNsplit : SplitGaFiltered N)
    (hM : HasAdelicCompactCover k F M) (hN : HasAdelicCompactCover k F N) :
    HasAdelicCompactCover k F E := by
  obtain ⟨KM, hKM, hMc⟩ := hM
  obtain ⟨KN, hKN, hNc⟩ := hN
  obtain ⟨s, hs⟩ := exists_splitGaFiltered_quotient_section h hNsplit
  let K : Set (SchemePoints F E (Adele k F)) :=
    (fun x : SchemePoints F N (Adele k F) × SchemePoints F M (Adele k F) =>
      BialgHom.mapDomain i.hom x.1 * quotientSectionPoints (Adele k F) s x.2) '' (KN ×ˢ KM)
  refine ⟨K, (hKN.prod hKM).image ((BialgHom.continuous_mapDomain _).comp continuous_fst |>.mul
      ((continuous_quotientSectionPoints k F s).comp continuous_snd)), ?_⟩
  intro g
  let gM := BialgHom.mapDomain p.hom g
  obtain ⟨γM, m, hm, hgm⟩ := hMc gM
  let γE := quotientSectionPoints F s γM
  let g' := (schemeRational k F E γE)⁻¹ * g
  have hg' : BialgHom.mapDomain p.hom g' = m := by
    dsimp [g']
    rw [map_mul, map_inv, schemeRational_mapDomain, quotientSectionPoints_rightInverse F s hs]
    change (schemeRational k F M γM)⁻¹ * gM = m
    rw [hgm, inv_mul_cancel_left]
  let l := quotientSectionPoints (Adele k F) s m
  have hker : g' * l⁻¹ ∈ (BialgHom.mapDomain (A := Adele k F) p.hom).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg']
    change m * (BialgHom.mapDomain p.hom (quotientSectionPoints (Adele k F) s m))⁻¹ = 1
    rw [quotientSectionPoints_rightInverse (Adele k F) s hs, mul_inv_cancel]
  obtain ⟨n, hn⟩ := (h.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of F (Adele k F))).le hker
  obtain ⟨γN, x, hx, hn'⟩ := hNc n
  let γ := γE * BialgHom.mapDomain i.hom γN
  let u := BialgHom.mapDomain i.hom x * l
  refine ⟨γ, u, ⟨⟨x,m⟩, ⟨hx,hm⟩,rfl⟩, ?_⟩
  change BialgHom.mapDomain i.hom n = g' * l⁻¹ at hn
  have hgl : g' = BialgHom.mapDomain i.hom n * l := by
    rw [hn, inv_mul_cancel_right]
  have hg : g = schemeRational k F E γE * g' := by
    dsimp [g']
    rw [mul_inv_cancel_left]
  rw [hg, hgl, hn', map_mul, schemeRational_mapDomain]
  dsimp [γ,u]
  rw [map_mul]
  group

/-- The trivial group has a singleton compact fundamental set. -/
theorem hasAdelicCompactCover_trivial :
    HasAdelicCompactCover k F (_root_.CommHopfAlgCat.of F F) := by
  refine ⟨{1}, isCompact_singleton, fun g => ⟨1, 1, Set.mem_singleton _, ?_⟩⟩
  have he : g = 1 := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    exact (g.ofConv.commutes x).trans ((1 : WithConv (F →ₐ[F] Adele k F)).ofConv.commutes x).symm
  simp [he]

/-- The actual group of adelic points of a Ga-filtered group has a compact
fundamental set for its rational points. -/
theorem SplitGaFiltered.hasAdelicCompactCover {H : _root_.CommHopfAlgCat.{0} F}
    (h : SplitGaFiltered H) : HasAdelicCompactCover k F H := by
  induction h with
  | trivial => exact hasAdelicCompactCover_trivial k F
  | ga => exact hasAdelicCompactCover_ga k F
  | ofIso _ e ih => exact ih.of_iso k F e
  | extension h _ hN ihM ihN =>
    exact hasAdelicCompactCover_extension k F h hN ihM ihN

/-- The left quotient N(F) \ N(A) is compact for a split Ga-filtered
group, with the actual quotient topology. -/
theorem SplitGaFiltered.compactSpace_leftRationalQuotient {H : _root_.CommHopfAlgCat.{0} F}
    (h : SplitGaFiltered H) :
    CompactSpace (Quotient (QuotientGroup.rightRel (schemeRational k F H).range)) := by
  obtain ⟨K, hK, hcover⟩ := h.hasAdelicCompactCover k F
  refine ⟨Set.eq_univ_of_forall (fun q => ?_) ▸ hK.image continuous_quotient_mk'⟩
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  obtain ⟨γ, x, hx, hg⟩ := hcover g
  refine ⟨x, hx, Quotient.sound ?_⟩
  change QuotientGroup.rightRel (schemeRational k F H).range x g
  rw [QuotientGroup.rightRel_apply, hg, mul_inv_cancel_right]
  exact ⟨γ, rfl⟩

end LiuV3

#print axioms LiuV3.hasAdelicCompactCover_ga
#print axioms LiuV3.hasAdelicCompactCover_extension
#print axioms LiuV3.SplitGaFiltered.hasAdelicCompactCover

#print axioms LiuV3.SplitGaFiltered.compactSpace_leftRationalQuotient
