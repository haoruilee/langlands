/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SplitUnipotentLocallyElliptic
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import Functoriality.FunctionField.AdeleTopology
import TauCeti.Topology.Algebra.PointTopology.Separation

/-! Character-weighted mean identities using the actual quotient integrals,
rather than postulated averaging axioms. The algebraic-group application
uses scheme-induced maps and the compact open exhaustions proved above.
`compactOpenMean_eq_integral_comp_surjective` identifies the compact-open
mean with the Haar probability integral on a compact quotient. -/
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

section Weighted
variable {K L E : Type*} [Group K] [Group L] [Group E]
  [TopologicalSpace K] [TopologicalSpace L] [TopologicalSpace E]
  [IsTopologicalGroup K] [IsTopologicalGroup L] [IsTopologicalGroup E]
  [LocallyCompactSpace K] [LocallyCompactSpace L]
  [IsLocallyElliptic K] [IsLocallyElliptic L]

/-- We use the genuine mean of a character-weighted function, with
characters valued in complex units. -/
noncomputable def weightedMean (i : K →* E) (χ : K →* ℂˣ)
    (f : E → ℂ) (g : E) : ℂ :=
  compactOpenMean (fun n => f (i n * g) * (↑(χ n⁻¹) : ℂ))

variable (i : K →* E) (χ : K →* ℂˣ) (f : E → ℂ)
  (Γ : Subgroup K) (C : CompactOpenSubgroup K)
  (hC : ∀ n, ∃ γ ∈ Γ, γ * n ∈ C)
  (hχ : Γ ≤ χ.ker) (hper : ∀ γ ∈ Γ, ∀ x, f (i γ * x) = f x)

include hχ hper in
theorem weightedMean_integrand_periodic (g : E) :
    ∀ γ ∈ Γ, ∀ x, f (i (γ*x) * g) * (↑(χ (γ*x)⁻¹) : ℂ) =
      f (i x * g) * (↑(χ x⁻¹) : ℂ) := by
  intro γ hγ x
  have hχγ := MonoidHom.mem_ker.mp (hχ hγ)
  rw [map_mul,mul_assoc,hper γ hγ, mul_inv_rev, map_mul, map_inv χ γ, hχγ, inv_one, mul_one]

include hC hχ hper in
/-- The partial Fourier coefficient transforms by its character under
left translation by an adelic kernel point. -/
theorem weightedMean_mul (g : E) (a : K) :
    weightedMean i χ f (i a * g) = (↑(χ a) : ℂ) * weightedMean i χ f g := by
  let F := fun n => f (i n * g) * (↑(χ n⁻¹) : ℂ)
  have hF : ∀ γ ∈ Γ, ∀ n, F (γ*n) = F n :=
    weightedMean_integrand_periodic i χ f Γ hχ hper g
  have hF' : ∀ γ ∈ Γ, ∀ n, F (γ*n*a) = F (n*a) := by
    intro γ hγ n
    rw [mul_assoc,hF γ hγ]
  have hfun : (fun n => f (i n * (i a*g)) * (↑(χ n⁻¹) : ℂ)) =
      fun n => (↑(χ a) : ℂ) • F (n*a) := by
    funext n
    change f (i n * (i a*g)) * (↑(χ n⁻¹) : ℂ) =
      (↑(χ a) : ℂ) * (f (i (n*a) * g) * (↑(χ (n*a)⁻¹) : ℂ))
    rw [map_mul, mul_assoc, mul_inv_rev, map_mul]
    simp only [Units.val_mul]
    rw [map_inv χ a]
    have hc : (↑(χ a) : ℂ) * (↑((χ a)⁻¹) : ℂ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]
      rfl
    calc _ = f (i n * (i a*g)) * (↑(χ n⁻¹) : ℂ) := rfl
         _ = _ := by
           calc _ = (f (i n * (i a*g)) * (↑(χ n⁻¹) : ℂ)) * 1 := by rw [mul_one]
                _ = _ := by rw [← hc]; ring

  unfold weightedMean
  rw [hfun, compactOpenMean_smul hC hF' (↑(χ a) : ℂ), compactOpenMean_mul_right]
  rfl

/-- The averaged function inherits every right translation symmetry of
the original function; no continuity of a parameterized integral is
required to obtain its local constancy. -/
theorem weightedMean_right_invariant (U : Subgroup E)
    (hU : ∀ u ∈ U, ∀ x, f (x*u) = f x) (u : E) (hu : u ∈ U) (g : E) :
    weightedMean i χ f (g*u) = weightedMean i χ f g := by
  unfold weightedMean
  congr 1
  funext n
  rw [← mul_assoc,hU u hu]

/-- A rational left translation normalizing the kernel and preserving
its character does not change the partial Fourier coefficient. The
change of variables is an actual topological group automorphism. -/
theorem weightedMean_rational_normalizer (a : E) (ha : ∀ x, f (a*x) = f x)
    (e : K ≃ₜ* K) (he : ∀ n, i (e n) = a⁻¹ * i n * a)
    (hχe : ∀ n, χ (e n) = χ n) (g : E) :
    weightedMean i χ f (a*g) = weightedMean i χ f g := by
  unfold weightedMean
  have hf : (fun n => f (i n*(a*g)) * (↑(χ n⁻¹) : ℂ)) =
      fun n => f (i (e n)*g) * (↑(χ (e n)⁻¹) : ℂ) := by
    funext n
    have harg : a * (i (e n) * g) = i n * (a*g) := by
      rw [he]
      group
    rw [← harg,ha,← map_inv e,hχe]
  rw [hf]
  exact compactOpenMean_comp_continuousMulEquiv e (fun n => f (i n * g) * (↑(χ n⁻¹) : ℂ))

/-- The genuine weighted quotient mean can be computed in stages.
The smaller character is the restriction of the larger one. No
Fubini identity for an abstract averaging operation is postulated. -/
theorem weightedMean_stages
    (j : K →* L) (hj : Continuous j) (l : L →* E) (hl : Continuous l)
    (χL : L →* ℂˣ) (hχL : Continuous fun y : L => (↑(χL y) : ℂ))
    (f₀ : E → ℂ) (hf : Continuous f₀)
    (ΓK : Subgroup K) (CK : CompactOpenSubgroup K)
    (hCK : ∀ n, ∃ γ ∈ ΓK, γ*n ∈ CK)
    (hχK : ΓK ≤ (χL.comp j).ker)
    (hperK : ∀ γ ∈ ΓK, ∀ x, f₀ (l (j γ)*x) = f₀ x)
    (g : E) :
    weightedMean l χL f₀ g =
      compactOpenMean (fun y => weightedMean (l.comp j) (χL.comp j) f₀ (l y * g) *
        (↑(χL y⁻¹) : ℂ)) := by
  let F₀ := fun y => f₀ (l y*g) * (↑(χL y⁻¹) : ℂ)
  have hF₀ : Continuous F₀ := (hf.comp (hl.mul continuous_const)).mul (hχL.comp continuous_inv)
  have hΓ : ∀ γ ∈ ΓK, ∀ y, F₀ (j γ*y) = F₀ y := by
    intro γ hγ y
    have hχ' : χL (j γ) = 1 := MonoidHom.mem_ker.mp (hχK hγ)
    dsimp [F₀]
    rw [map_mul,mul_assoc,hperK γ hγ,mul_inv_rev,map_mul,map_inv χL (j γ),hχ',inv_one,mul_one]
  have h := compactOpenMean_compactOpenMean (ι := j) hj hCK hF₀ hΓ
  unfold weightedMean
  rw [← h]
  congr 1
  funext y
  let f₁ := fun n : K => f₀ ((l.comp j) n * (l y*g)) * (↑((χL.comp j) n⁻¹) : ℂ)
  have h₁ : ∀ γ ∈ ΓK, ∀ n, f₁ (γ*n) = f₁ n :=
    weightedMean_integrand_periodic (l.comp j) (χL.comp j) f₀ ΓK hχK hperK (l y*g)
  have heq : (fun n : K => F₀ (j n*y)) = fun n => (↑(χL y⁻¹) : ℂ) • f₁ n := by
    funext n
    dsimp [F₀,f₁]
    rw [map_mul,mul_assoc,mul_inv_rev,map_mul,map_inv j]
    simp only [Units.val_mul]
    ring
  rw [heq, compactOpenMean_smul hCK h₁]
  exact mul_comm _ _

end Weighted
end LiuV3

#print axioms LiuV3.compactOpenMean_eq_integral_comp_surjective
#print axioms LiuV3.weightedMean_integrand_periodic
#print axioms LiuV3.weightedMean_mul
#print axioms LiuV3.weightedMean_right_invariant
#print axioms LiuV3.weightedMean_rational_normalizer

#print axioms LiuV3.weightedMean_stages
