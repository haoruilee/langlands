/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.LocallyEllipticExtension
import Functoriality.LiuV3.SplitUnipotentTopology
import Functoriality.LiuV3.SplitUnipotentCompact
import Functoriality.FunctionField.AdeleTopology

/-! Actual adelic points of Ga-filtered algebraic groups are exhausted
by compact open subgroups. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality Topology WithConv Filter
open scoped TauCeti.PointTopology RestrictedProduct PlaceCompletionExtension

theorem isLocallyElliptic_of_equiv {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsLocallyElliptic G]
    (e : G ≃ₜ* H) : IsLocallyElliptic H := by
  constructor
  intro S hS
  obtain ⟨C,hC⟩ := IsLocallyElliptic.exists_compactOpenSubgroup_subset (hS.image e.symm.continuous)
  refine ⟨e.compactOpenSubgroupOrderIso C, fun x hx => ?_⟩
  exact (e.mem_compactOpenSubgroupOrderIso C).mpr (hC ⟨x,hx,rfl⟩)

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- Every compact subset of the actual additive adeles fits in a compact
open subgroup: multiply uniformly into a fixed compact open subgroup by
an adelic unit close to zero. -/
theorem isLocallyElliptic_multiplicativeAdele :
    IsLocallyElliptic (Multiplicative (Adele k F)) := by
  constructor
  intro S hS
  obtain ⟨C,hC,hCo,_⟩ := Adele.exists_isCompact_isOpen_forall_exists_sub_mem k F
  let B := Multiplicative.toAdd '' S
  have hB : IsCompact B := hS.image continuous_toAdd
  have hev : ∀ᶠ t : Adele k F in 𝓝 0, ∀ x ∈ B, t*x ∈ C := by
    apply hB.eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun z : Adele k F × Adele k F => z.1 * z.2) :=
      continuous_fst.mul continuous_snd
    refine hc.continuousAt.eventually_mem ?_
    change (C : Set (Adele k F)) ∈ 𝓝 ((0 : Adele k F) * x)
    rw [zero_mul]
    exact hCo.mem_nhds C.zero_mem
  have hf : ∃ᶠ t : Adele k F in 𝓝 0, IsUnit t :=
    frequently_iff_neBot.mpr (Adele.neBot_nhdsWithin_isUnit (k := k) (F := F))
  obtain ⟨_, ⟨u,rfl⟩, hu⟩ := (hf.and_eventually hev).exists
  let f : Adele k F →+ Adele k F := AddMonoidHom.mulLeft (u : Adele k F)
  let D : AddSubgroup (Adele k F) := C.comap f
  have hDo : IsOpen (D : Set (Adele k F)) := hCo.preimage (continuous_const_mul _)
  have hDc : IsCompact (D : Set (Adele k F)) := by
    let e : Adele k F ≃ₜ Adele k F :=
      { toFun := fun a => (u : Adele k F) * a
        invFun := fun a => (↑u⁻¹ : Adele k F) * a
        left_inv := fun a => by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul]
        right_inv := fun a => by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul]
        continuous_toFun := continuous_const_mul _
        continuous_invFun := continuous_const_mul _ }
    exact e.isCompact_preimage.mpr hC
  refine ⟨⟨⟨D.toSubgroup, hDo⟩,hDc⟩,fun x hx => ?_⟩
  exact hu x.toAdd ⟨x,hx,rfl⟩

/-- Exactness and a closed scheme immersion identify the actual kernel of
the quotient map with the adelic points of the kernel scheme. -/
noncomputable def adelicKernelEquiv {M E N : _root_.CommHopfAlgCat.{0} F}
    {p : M ⟶ E} {i : E ⟶ N} (h : IsShortExact p i) :
    SchemePoints F N (Adele k F) ≃ₜ*
      (BialgHom.mapDomain (A := Adele k F) p.hom).ker := by
  let pA := BialgHom.mapDomain (A := Adele k F) p.hom
  let iA := BialgHom.mapDomain (A := Adele k F) i.hom
  let f : SchemePoints F N (Adele k F) →* pA.ker :=
    iA.codRestrict pA.ker (fun x => by
      rw [MonoidHom.mem_ker]
      exact h.mapDomain_hom_mapDomain_hom_eq_one x)
  have hinj : Function.Injective f := fun x y hxy =>
    BialgHom.mapDomain_injective_of_surjective i.hom h.surjective (congrArg Subtype.val hxy)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨n, hn⟩ := (h.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of F (Adele k F))).le x.property
    exact ⟨n, Subtype.ext hn⟩
  let e := MulEquiv.ofBijective f ⟨hinj,hsurj⟩
  have hEmb : IsEmbedding f := by
    apply (IsEmbedding.subtypeVal.of_comp_iff).mp
    exact BialgHom.isEmbedding_mapDomain_of_surjective (R := Adele k F) i.hom h.surjective
  exact ⟨e, hEmb.continuous, hEmb.isInducing.continuous_iff.mpr (by
    change Continuous (fun x => f (e.symm x))
    simpa only [show (fun x => f (e.symm x)) = id from funext e.apply_symm_apply] using continuous_id)⟩

theorem isLocallyElliptic_schemeExtension
    {M E N : _root_.CommHopfAlgCat.{0} F} {p : M ⟶ E} {i : E ⟶ N}
    (h : IsShortExact p i) (hN : SplitGaFiltered N)
    [IsLocallyElliptic (SchemePoints F N (Adele k F))]
    [IsLocallyElliptic (SchemePoints F M (Adele k F))] :
    IsLocallyElliptic (SchemePoints F E (Adele k F)) := by
  obtain ⟨s,hs⟩ := exists_splitGaFiltered_quotient_section h hN
  let pA := BialgHom.mapDomain (A := Adele k F) p.hom
  let sA := quotientSectionPoints (Adele k F) s
  let s' := fun y => (sA 1)⁻¹ * sA y
  have hs' : Continuous s' := continuous_const.mul (continuous_sectionPoints (Adele k F) s)
  have hps' (y) : pA (s' y) = y := by
    dsimp [s',pA,sA]
    rw [map_mul,map_inv,quotientSectionPoints_rightInverse (Adele k F) s hs,
      quotientSectionPoints_rightInverse (Adele k F) s hs,inv_one,one_mul]
  have hs1 : s' 1 = 1 := inv_mul_cancel _
  letI : IsLocallyElliptic pA.ker := isLocallyElliptic_of_equiv (adelicKernelEquiv k F h)
  exact isLocallyElliptic_of_section pA (BialgHom.continuous_mapDomain _) s' hs' hps' hs1

/-- An F-split Ga filtration provides the compact open exhaustion of the
actual adelic point group, with no assumption of a parabolic realization. -/
theorem SplitGaFiltered.isLocallyElliptic_adelicPoints
    {H : _root_.CommHopfAlgCat.{0} F} (h : SplitGaFiltered H) :
    IsLocallyElliptic (SchemePoints F H (Adele k F)) := by
  induction h with
  | trivial =>
    have : Subsingleton (SchemePoints F (_root_.CommHopfAlgCat.of F F) (Adele k F)) :=
      ⟨fun x y => WithConv.ofConv_injective (AlgHom.ext fun a =>
        (x.ofConv.commutes a).trans (y.ofConv.commutes a).symm)⟩
    infer_instance
  | ga =>
    letI := isLocallyElliptic_multiplicativeAdele k F
    exact isLocallyElliptic_of_equiv (AdditiveGroup.gaPointsContinuousMulEquiv F (Adele k F)).symm
  | ofIso _ e ih =>
    letI := ih
    exact isLocallyElliptic_of_equiv ((_root_.CommHopfAlgCat.ofIso e).mapDomainContinuousMulEquiv (R := Adele k F))
  | extension h _ hN ihM ihN =>
    letI := ihM
    letI := ihN
    exact isLocallyElliptic_schemeExtension k F h hN

/-- In particular an actual compact open subgroup meets every rational
coset, so the mean-value and quotient integral results apply. -/
theorem SplitGaFiltered.exists_compactOpenSubgroup_rational_cover
    {H : _root_.CommHopfAlgCat.{0} F} (h : SplitGaFiltered H) :
    ∃ C : CompactOpenSubgroup (SchemePoints F H (Adele k F)),
      ∀ n, ∃ γ ∈ (schemeRational k F H).range, γ * n ∈ C := by
  letI := h.isLocallyElliptic_adelicPoints k F
  obtain ⟨K,hK,hcover⟩ := h.hasAdelicCompactCover k F
  obtain ⟨C,hC⟩ := IsLocallyElliptic.exists_compactOpenSubgroup_subset hK
  refine ⟨C,fun n => ?_⟩
  obtain ⟨γ,x,hx,he⟩ := hcover n
  refine ⟨(schemeRational k F H γ)⁻¹, (schemeRational k F H).range.inv_mem ⟨γ,rfl⟩, ?_⟩
  rw [he,inv_mul_cancel_left]
  exact hC hx

end LiuV3

#print axioms LiuV3.SplitGaFiltered.isLocallyElliptic_adelicPoints
#print axioms LiuV3.SplitGaFiltered.exists_compactOpenSubgroup_rational_cover
#print axioms LiuV3.isLocallyElliptic_of_equiv
#print axioms LiuV3.isLocallyElliptic_multiplicativeAdele
#print axioms LiuV3.adelicKernelEquiv
#print axioms LiuV3.isLocallyElliptic_schemeExtension
