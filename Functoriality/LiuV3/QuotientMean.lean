/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SplitUnipotentLocallyElliptic
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import Functoriality.FunctionField.AdeleTopology
import TauCeti.Topology.Algebra.PointTopology.Separation

/-! Quotient measure and integration in stages on actual split-unipotent
adelic point groups. -/
namespace LiuV3
open CategoryTheory TauCeti Functoriality Topology MeasureTheory
open scoped TauCeti.PointTopology RestrictedProduct PlaceCompletionExtension

/-- A surjective continuous homomorphism to a compact quotient group,
killing the left rational period subgroup, preserves the probability
mean. The image of a compact-open covering subgroup is the whole target,
and Haar probability on it pushes forward to the target Haar measure. -/
theorem compactOpenMean_eq_integral_comp_surjective
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [IsLocallyElliptic G] [SecondCountableTopology G]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] [CompactSpace V]
    (Γ : Subgroup G) (C : CompactOpenSubgroup G) (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C)
    (p : G →* V) (hp : Continuous p) (hs : Function.Surjective p)
    (hΓ : Γ ≤ p.ker) (ν : Measure V) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (f : V → ℂ) (hf : Continuous f) :
    compactOpenMean (fun g => f (p g)) = ∫ v, f v ∂ν := by
  borelize G
  let ρ : Measure C.toSubgroup := .haarMeasure ⊤
  letI : IsProbabilityMeasure ρ := ⟨Measure.haarMeasure_self⟩
  let pC := p.comp C.toSubgroup.subtype
  have hsurj : Function.Surjective pC := by
    intro v
    obtain ⟨g,rfl⟩ := hs v
    obtain ⟨γ,hγ,hγg⟩ := hC g
    refine ⟨⟨γ*g,hγg⟩, ?_⟩
    change p (γ*g) = p g
    rw [map_mul, MonoidHom.mem_ker.mp (hΓ hγ),one_mul]
  have hmeas : Measurable pC := (hp.comp continuous_subtypeVal).measurable
  have hpres : MeasurePreserving pC ρ ν := pC.measurePreserving_of_isProbabilityMeasure hmeas hsurj
  rw [compactOpenMean_eq_integral ρ hC (fun γ hγ g => by
    rw [map_mul,MonoidHom.mem_ker.mp (hΓ hγ),one_mul])]
  rw [← hpres.map_eq, integral_map hmeas.aemeasurable hf.aestronglyMeasurable]
  rfl

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- For a split-unipotent algebraic group the ordinary invariant
probability measure on its coset space exists and is unique. -/
theorem SplitGaFiltered.existsUnique_adelicQuotientProbability
    {H : _root_.CommHopfAlgCat.{0} F} [Algebra.FiniteType F H] (h : SplitGaFiltered H)
    [MeasurableSpace (SchemePoints F H (Adele k F) ⧸ (schemeRational k F H).range)]
    [BorelSpace (SchemePoints F H (Adele k F) ⧸ (schemeRational k F H).range)] :
    ∃! ν : Measure (SchemePoints F H (Adele k F) ⧸ (schemeRational k F H).range),
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure (SchemePoints F H (Adele k F)) _ ν := by
  letI := h.isLocallyElliptic_adelicPoints k F
  obtain ⟨C,hC⟩ := h.exists_compactOpenSubgroup_rational_cover k F
  exact existsUnique_isProbabilityMeasure_smulInvariantMeasure hC

/-- The compact-open expression for a continuous periodic function is
exactly the normalized invariant quotient integral. -/
theorem SplitGaFiltered.compactOpenMean_eq_adelicQuotientIntegral
    {H : _root_.CommHopfAlgCat.{0} F} [Algebra.FiniteType F H] (h : SplitGaFiltered H)
    [MeasurableSpace (SchemePoints F H (Adele k F) ⧸ (schemeRational k F H).range)]
    [BorelSpace (SchemePoints F H (Adele k F) ⧸ (schemeRational k F H).range)]
    (ν : Measure (SchemePoints F H (Adele k F) ⧸ (schemeRational k F H).range))
    [IsProbabilityMeasure ν] [SMulInvariantMeasure (SchemePoints F H (Adele k F)) _ ν]
    (f : SchemePoints F H (Adele k F) → ℂ) (hf : Continuous f)
    (hper : ∀ γ ∈ (schemeRational k F H).range, ∀ x, f (γ*x) = f x) :
    compactOpenMean f = ∫ x, f x.out⁻¹ ∂ν := by
  letI := h.isLocallyElliptic_adelicPoints k F
  obtain ⟨C,hC⟩ := h.exists_compactOpenSubgroup_rational_cover k F
  exact compactOpenMean_eq_integral_quotient hC ν hf hper

/-- For an actual morphism of split-unipotent group schemes, averaging a
continuous rational-periodic function over the smaller group before
averaging over the larger group leaves the result unchanged. -/
theorem splitGaFiltered_compactOpenMean_compactOpenMean
    {H G : _root_.CommHopfAlgCat.{0} F} [Algebra.FiniteType F H] [Algebra.FiniteType F G]
    (hH : SplitGaFiltered H) (hG : SplitGaFiltered G) (i : G ⟶ H)
    (f : SchemePoints F G (Adele k F) → ℂ) (hf : Continuous f)
    (hper : ∀ γ ∈ (schemeRational k F G).range, ∀ x, f (γ*x) = f x) :
    compactOpenMean (fun x => compactOpenMean (fun y =>
      f (BialgHom.mapDomain i.hom y * x))) = compactOpenMean f := by
  letI := hH.isLocallyElliptic_adelicPoints k F
  letI := hG.isLocallyElliptic_adelicPoints k F
  obtain ⟨C,hC⟩ := hH.exists_compactOpenSubgroup_rational_cover k F
  apply compactOpenMean_compactOpenMean (ι := BialgHom.mapDomain i.hom)
    (BialgHom.continuous_mapDomain _) hC hf
  rintro _ ⟨γ,rfl⟩ x
  rw [schemeRational_mapDomain]
  exact hper _ ⟨_,rfl⟩ x

end LiuV3

#print axioms LiuV3.compactOpenMean_eq_integral_comp_surjective
#print axioms LiuV3.SplitGaFiltered.existsUnique_adelicQuotientProbability
#print axioms LiuV3.SplitGaFiltered.compactOpenMean_eq_adelicQuotientIntegral
#print axioms LiuV3.splitGaFiltered_compactOpenMean_compactOpenMean
