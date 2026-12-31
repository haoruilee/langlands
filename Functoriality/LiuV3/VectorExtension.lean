/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.WeightedDescent
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-! For the preimages of vector summands, the necessary adelic covering
and locally elliptic properties are derived from the exact sequence,
rather than included as extra hypotheses. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality Topology MeasureTheory
open scoped TauCeti.PointTopology RestrictedProduct PlaceCompletionExtension
variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {M : Type} [AddCommGroup M] [Module F M] {r : ℕ} (b : Module.Basis (Fin r) F M)
variable {G L K : _root_.CommHopfAlgCat.{0} F}
  [Algebra.FiniteType F G] [Algebra.FiniteType F L] [Algebra.FiniteType F K]
variable {p : _root_.CommHopfAlgCat.of F (SymmetricAlgebra F M) ⟶ L} {i : L ⟶ K}

theorem isLocallyElliptic_finitePi {ι : Type*} [Finite ι] {H : Type*}
    [Group H] [TopologicalSpace H] [IsLocallyElliptic H] :
    IsLocallyElliptic (ι → H) := by
  constructor
  intro S hS
  choose C hC using fun j : ι => IsLocallyElliptic.exists_compactOpenSubgroup_subset
    (hS.image (continuous_apply j))
  let P : Subgroup (ι → H) := Subgroup.pi Set.univ (fun j => (C j).toSubgroup)
  refine ⟨⟨⟨P,?_⟩,?_⟩,?_⟩
  · exact isOpen_set_pi Set.finite_univ (fun j _ => (C j).isOpen)
  · change IsCompact (P : Set (ι → H))
    convert isCompact_pi_infinite (fun j => (C j).isCompact) using 1
    ext x
    change (∀ j ∈ (Set.univ : Set ι), x j ∈ (C j).toSubgroup) ↔ ∀ j, x j ∈ C j
    simp
  · intro x hx j _
    exact hC j ⟨x,hx,rfl⟩

include b in
theorem isLocallyElliptic_vectorSchemePoints :
    IsLocallyElliptic (SchemePoints F (_root_.CommHopfAlgCat.of F (SymmetricAlgebra F M)) (Adele k F)) := by
  letI := isLocallyElliptic_multiplicativeAdele k F
  letI : IsLocallyElliptic (Fin r → Multiplicative (Adele k F)) := isLocallyElliptic_finitePi
  let e : (Fin r → Multiplicative (Adele k F)) ≃ₜ* Multiplicative (Fin r → Adele k F) :=
    { toFun := fun x => Multiplicative.ofAdd (fun j => (x j).toAdd)
      invFun := fun x j => Multiplicative.ofAdd (x.toAdd j)
      left_inv := by intro x; funext j; rfl
      right_inv := by intro x; rfl
      map_mul' := by intro x y; rfl
      continuous_toFun := continuous_ofAdd.comp (continuous_pi fun j => continuous_toAdd.comp (continuous_apply j))
      continuous_invFun := continuous_pi fun j => continuous_ofAdd.comp ((continuous_apply j).comp continuous_toAdd) }
  letI : IsLocallyElliptic (Multiplicative (Fin r → Adele k F)) := isLocallyElliptic_of_equiv e
  exact isLocallyElliptic_of_equiv (vectorSchemePointsContinuousMulEquiv b (Adele k F)).symm

include b in
theorem hasAdelicCompactCover_vectorScheme :
    HasAdelicCompactCover k F (_root_.CommHopfAlgCat.of F (SymmetricAlgebra F M)) := by
  obtain ⟨C,hC,-,hcover⟩ := Adele.exists_isCompact_isOpen_forall_exists_sub_mem k F
  let e := vectorSchemePointsContinuousMulEquiv b (Adele k F)
  let er := vectorSchemePointsMulEquiv b F
  let K₀ : Set (Fin r → Adele k F) := Set.univ.pi fun _ => (C : Set (Adele k F))
  let U := (fun a : Fin r → Adele k F => e.symm (Multiplicative.ofAdd a)) '' K₀
  have hK₀ : IsCompact K₀ := by
    simpa [K₀,Set.pi] using (isCompact_pi_infinite (s := fun _ : Fin r => (C : Set (Adele k F))) fun _ => hC)
  have hU : IsCompact U := hK₀.image (show Continuous
    (fun a : Fin r → Adele k F => e.symm (Multiplicative.ofAdd a)) from
      e.symm.continuous.comp continuous_ofAdd)
  refine ⟨U,hU,?_⟩
  intro g
  let a := (e g).toAdd
  choose c hc using fun j : Fin r => hcover (a j)
  let γ := er.symm (Multiplicative.ofAdd c)
  let v := fun j => a j - algebraMap F (Adele k F) (c j)
  let x := e.symm (Multiplicative.ofAdd v)
  refine ⟨γ,x,⟨v,fun j _ => hc j,rfl⟩,?_⟩
  apply (vectorSchemePointsMulEquiv b (Adele k F)).injective
  apply Multiplicative.toAdd.injective
  funext j
  rw [map_mul]
  change a j = (vectorSchemePointsMulEquiv b (Adele k F)
      (AlgHom.mapValue (Algebra.ofId F (Adele k F)) γ)).toAdd j +
        (vectorSchemePointsMulEquiv b (Adele k F) x).toAdd j
  rw [vectorSchemePointsMulEquiv_mapValue,
    show er γ = Multiplicative.ofAdd c from er.apply_symm_apply _]
  have hx : vectorSchemePointsMulEquiv b (Adele k F) x = Multiplicative.ofAdd v :=
    e.apply_symm_apply _
  rw [hx]
  change a j = algebraMap F (Adele k F) (c j) + (a j - algebraMap F (Adele k F) (c j))
  abel

include b in
theorem isLocallyElliptic_vectorExtension (h : IsShortExact p i) (hK : SplitGaFiltered K) :
    IsLocallyElliptic (AdelicSchemePoints k F L) := by
  letI := hK.isLocallyElliptic_adelicPoints k F
  letI := isLocallyElliptic_vectorSchemePoints k F b
  exact isLocallyElliptic_schemeExtension k F h hK

include b in
theorem exists_compactOpenSubgroup_vectorExtension_cover
    (h : IsShortExact p i) (hK : SplitGaFiltered K) :
    ∃ C : CompactOpenSubgroup (AdelicSchemePoints k F L),
      ∀ n, ∃ γ ∈ RationalSubgroup k F L, γ*n ∈ C := by
  letI := isLocallyElliptic_vectorExtension k F b h hK
  obtain ⟨S,hS,hcover⟩ := hasAdelicCompactCover_extension k F h hK
    (hasAdelicCompactCover_vectorScheme k F b) (hK.hasAdelicCompactCover k F)
  obtain ⟨C,hC⟩ := IsLocallyElliptic.exists_compactOpenSubgroup_subset hS
  refine ⟨C,fun n => ?_⟩
  obtain ⟨γ,x,hx,he⟩ := hcover n
  refine ⟨(schemeRational k F L γ)⁻¹, (schemeRational k F L).range.inv_mem ⟨γ,rfl⟩, ?_⟩
  rw [he,inv_mul_cancel_left]
  exact hC hx

/-- The character is smooth as a consequence of continuity: the actual
adelic point group is locally compact totally disconnected, hence
nonarchimedean, and complex units have no small subgroups. -/
theorem isLocallyConstant_adelicCharacter
    (χ : AdelicSchemePoints k F L →* ℂˣ)
    (hc : Continuous fun y : AdelicSchemePoints k F L => (↑(χ y) : ℂ)) :
    IsLocallyConstant χ := by
  letI : NonarchimedeanGroup (AdelicSchemePoints k F L) :=
    TauCeti.IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  let χc : AdelicSchemePoints k F L →ₜ* ℂˣ :=
    { toMonoidHom := χ
      continuous_toFun := Units.continuous_iff.mpr ⟨hc, by
        exact (hc.comp continuous_inv).congr fun y => congrArg Units.val (map_inv χ y)⟩ }
  exact isSmoothCharacter_iff_isLocallyConstant.mp χc.isSmoothCharacter

include b in
/-- Iterated mean identity in a genuine extension of a vector scheme;
there is no need to assume splitness of the preimage as a separate axiom. -/
theorem schemeWeightedMean_stages_vectorExtension
    (h : IsShortExact p i) (hK : SplitGaFiltered K)
    (j : G ⟶ L) (χ : AdelicSchemePoints k F L →* ℂˣ)
    (hχc : Continuous fun y : AdelicSchemePoints k F L => (↑(χ y) : ℂ))
    (hχ : RationalSubgroup k F L ≤ χ.ker)
    (f : AdelicSchemePoints k F G → ℂ) (hf : Continuous f)
    (hper : ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (g : AdelicSchemePoints k F G) :
    weightedMean (BialgHom.mapDomain j.hom) χ f g =
      compactOpenMean (fun y =>
        weightedMean ((BialgHom.mapDomain j.hom).comp (BialgHom.mapDomain i.hom))
          (χ.comp (BialgHom.mapDomain i.hom)) f (BialgHom.mapDomain j.hom y*g) *
        (↑(χ y⁻¹) : ℂ)) := by
  letI := hK.isLocallyElliptic_adelicPoints k F
  letI := isLocallyElliptic_vectorExtension k F b h hK
  obtain ⟨C,hC⟩ := hK.exists_compactOpenSubgroup_rational_cover k F
  apply weightedMean_stages (BialgHom.mapDomain i.hom) (BialgHom.continuous_mapDomain _)
    (BialgHom.mapDomain j.hom) (BialgHom.continuous_mapDomain _)
    χ hχc f hf (RationalSubgroup k F K) C hC
  · rintro _ ⟨γ,rfl⟩
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,schemeRational_mapDomain]
    exact MonoidHom.mem_ker.mp (hχ ⟨_,rfl⟩)
  · rintro _ ⟨γ,rfl⟩ x
    rw [schemeRational_mapDomain,schemeRational_mapDomain]
    exact hper _ ⟨_,rfl⟩ x

include b in
/-- The normalized invariant quotient probability measure on the
actual preimage groups exists uniquely, by the compact-open cover
derived above. -/
theorem existsUnique_vectorExtension_adelicQuotientProbability
    (h : IsShortExact p i) (hK : SplitGaFiltered K)
    [MeasurableSpace (AdelicSchemePoints k F L ⧸ RationalSubgroup k F L)]
    [BorelSpace (AdelicSchemePoints k F L ⧸ RationalSubgroup k F L)] :
    ∃! ν : Measure (AdelicSchemePoints k F L ⧸ RationalSubgroup k F L),
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure (AdelicSchemePoints k F L) _ ν := by
  letI := isLocallyElliptic_vectorExtension k F b h hK
  obtain ⟨C,hC⟩ := exists_compactOpenSubgroup_vectorExtension_cover k F b h hK
  exact existsUnique_isProbabilityMeasure_smulInvariantMeasure hC

include b in
/-- The weighted mean is precisely the ordinary quotient integral in the
paper, on the normalized invariant probability measure. The inverse
representative converts Mathlib's right cosets to left rational cosets. -/
theorem weightedMean_eq_vectorExtension_quotientIntegral
    (h : IsShortExact p i) (hK : SplitGaFiltered K)
    [MeasurableSpace (AdelicSchemePoints k F L ⧸ RationalSubgroup k F L)]
    [BorelSpace (AdelicSchemePoints k F L ⧸ RationalSubgroup k F L)]
    (ν : Measure (AdelicSchemePoints k F L ⧸ RationalSubgroup k F L))
    [IsProbabilityMeasure ν] [SMulInvariantMeasure (AdelicSchemePoints k F L) _ ν]
    (j : G ⟶ L) (χ : AdelicSchemePoints k F L →* ℂˣ)
    (hχc : Continuous fun y : AdelicSchemePoints k F L => (↑(χ y) : ℂ))
    (hχ : RationalSubgroup k F L ≤ χ.ker)
    (f : AdelicSchemePoints k F G → ℂ) (hf : Continuous f)
    (hper : ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (g : AdelicSchemePoints k F G) :
    weightedMean (BialgHom.mapDomain j.hom) χ f g =
      ∫ x, f (BialgHom.mapDomain j.hom x.out⁻¹*g) * (↑(χ x.out) : ℂ) ∂ν := by
  letI := isLocallyElliptic_vectorExtension k F b h hK
  obtain ⟨C,hC⟩ := exists_compactOpenSubgroup_vectorExtension_cover k F b h hK
  let v := fun n : AdelicSchemePoints k F L =>
    f (BialgHom.mapDomain j.hom n*g) * (↑(χ n⁻¹) : ℂ)
  have hv : Continuous v :=
    (hf.comp ((BialgHom.continuous_mapDomain j.hom).mul continuous_const)).mul
      (hχc.comp continuous_inv)
  have hpv : ∀ γ ∈ RationalSubgroup k F L, ∀ n, v (γ*n) = v n := by
    apply weightedMean_integrand_periodic _ χ f (RationalSubgroup k F L) hχ
    rintro _ ⟨γ,rfl⟩ x
    rw [schemeRational_mapDomain]
    exact hper _ ⟨_,rfl⟩ x
  change compactOpenMean v = _
  rw [compactOpenMean_eq_integral_quotient hC ν hv hpv]
  simp only [v,inv_inv]

end LiuV3

#print axioms LiuV3.isLocallyElliptic_finitePi
#print axioms LiuV3.isLocallyElliptic_vectorSchemePoints
#print axioms LiuV3.hasAdelicCompactCover_vectorScheme
#print axioms LiuV3.isLocallyElliptic_vectorExtension
#print axioms LiuV3.exists_compactOpenSubgroup_vectorExtension_cover
#print axioms LiuV3.isLocallyConstant_adelicCharacter
#print axioms LiuV3.schemeWeightedMean_stages_vectorExtension

#print axioms LiuV3.existsUnique_vectorExtension_adelicQuotientProbability
#print axioms LiuV3.weightedMean_eq_vectorExtension_quotientIntegral
