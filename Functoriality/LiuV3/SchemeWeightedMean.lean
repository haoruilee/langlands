/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.WeightedMean
import Functoriality.LiuV3.SplitUnipotentMeasure

/-! Applying the weighted mean identities to the real adelic points
of algebraic groups and their rational subgroups. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality Topology MeasureTheory
open scoped TauCeti.PointTopology RestrictedProduct PlaceCompletionExtension
variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {G L K : _root_.CommHopfAlgCat.{0} F}
  [Algebra.FiniteType F G] [Algebra.FiniteType F L] [Algebra.FiniteType F K]

/-- Weighted integration in stages for actual group schemes K → L → G,
using only splitness and rational-periodicity. -/
theorem schemeWeightedMean_stages
    (hK : SplitGaFiltered K) (hL : SplitGaFiltered L)
    (i : L ⟶ K) (j : G ⟶ L) (χ : AdelicSchemePoints k F L →* ℂˣ)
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
  letI := hL.isLocallyElliptic_adelicPoints k F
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

/-- The genuine character-weighted coefficient is equivariant under
translation by actual K(A), with character trivial on K(F). -/
theorem schemeWeightedMean_mul (hK : SplitGaFiltered K)
    (i : G ⟶ K) (χ : AdelicSchemePoints k F K →* ℂˣ)
    (hχ : RationalSubgroup k F K ≤ χ.ker)
    (f : AdelicSchemePoints k F G → ℂ)
    (hper : ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (g : AdelicSchemePoints k F G) (a : AdelicSchemePoints k F K) :
    weightedMean (BialgHom.mapDomain i.hom) χ f (BialgHom.mapDomain i.hom a*g) =
      (↑(χ a) : ℂ) * weightedMean (BialgHom.mapDomain i.hom) χ f g := by
  letI := hK.isLocallyElliptic_adelicPoints k F
  obtain ⟨C,hC⟩ := hK.exists_compactOpenSubgroup_rational_cover k F
  apply weightedMean_mul (BialgHom.mapDomain i.hom) χ f (RationalSubgroup k F K) C hC hχ
  rintro _ ⟨γ,rfl⟩ x
  rw [schemeRational_mapDomain]
  exact hper _ ⟨_,rfl⟩ x

/-- Conjugation by an adelic point of L acts continuously on the actual
kernel of L → M. Transport through the closed scheme embedding. -/
noncomputable def kernelConjugation {M : _root_.CommHopfAlgCat.{0} F}
    {p : M ⟶ L} {i : L ⟶ K} (h : IsShortExact p i)
    (a : AdelicSchemePoints k F L) :
    AdelicSchemePoints k F K ≃ₜ* AdelicSchemePoints k F K := by
  let pA := BialgHom.mapDomain (A := Adele k F) p.hom
  let e := adelicKernelEquiv k F h
  let c : pA.ker ≃ₜ* pA.ker :=
    { toFun := fun n => ⟨a⁻¹ * n * a, by
        rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp n.property,
          mul_one,inv_mul_cancel]⟩
      invFun := fun n => ⟨a * n * a⁻¹, by
        rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp n.property,
          mul_one,mul_inv_cancel]⟩
      left_inv := fun n => by apply Subtype.ext; dsimp; group
      right_inv := fun n => by apply Subtype.ext; dsimp; group
      map_mul' := fun n m => by apply Subtype.ext; dsimp; group
      continuous_toFun := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
        (fun n => by change a⁻¹ * (n : AdelicSchemePoints k F L) * a ∈ pA.ker
                     rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp n.property,mul_one,inv_mul_cancel])
      continuous_invFun := Continuous.subtype_mk
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const)
        (fun n => by change a * (n : AdelicSchemePoints k F L) * a⁻¹ ∈ pA.ker
                     rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp n.property,mul_one,mul_inv_cancel]) }
  exact e.trans (c.trans e.symm)

theorem kernelConjugation_apply {M : _root_.CommHopfAlgCat.{0} F}
    {p : M ⟶ L} {i : L ⟶ K} (h : IsShortExact p i)
    (a : AdelicSchemePoints k F L) (n : AdelicSchemePoints k F K) :
    BialgHom.mapDomain i.hom (kernelConjugation k F h a n) =
      a⁻¹ * BialgHom.mapDomain i.hom n * a := by
  change ((adelicKernelEquiv k F h) (kernelConjugation k F h a n)).val = _
  simp [kernelConjugation, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- Invariance under rational left translation by L(F) for the Fourier
coefficient along the actual normal kernel K. The character invariance
comes from its extension to L, not an extra independent hypothesis. -/
theorem schemeWeightedMean_rational_left {M : _root_.CommHopfAlgCat.{0} F}
    {p : M ⟶ L} {i : L ⟶ K} (h : IsShortExact p i) (hK : SplitGaFiltered K)
    (j : G ⟶ L) (χ : AdelicSchemePoints k F L →* ℂˣ)
    (f : AdelicSchemePoints k F G → ℂ)
    (hper : ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (a₀ : SchemePoints F L F) (g : AdelicSchemePoints k F G) :
    weightedMean ((BialgHom.mapDomain j.hom).comp (BialgHom.mapDomain i.hom))
      (χ.comp (BialgHom.mapDomain i.hom)) f
      (BialgHom.mapDomain j.hom (schemeRational k F L a₀)*g) =
    weightedMean ((BialgHom.mapDomain j.hom).comp (BialgHom.mapDomain i.hom))
      (χ.comp (BialgHom.mapDomain i.hom)) f g := by
  letI := hK.isLocallyElliptic_adelicPoints k F
  let a := schemeRational k F L a₀
  apply weightedMean_rational_normalizer _ _ f (BialgHom.mapDomain j.hom a) ?_
    (kernelConjugation k F h a)
  · intro n
    simp only [MonoidHom.comp_apply,kernelConjugation_apply,map_mul,map_inv]
  · intro n
    simp only [MonoidHom.comp_apply,kernelConjugation_apply,map_mul,map_inv]
    rw [mul_comm (χ a)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  · intro x
    dsimp [a]
    rw [schemeRational_mapDomain]
    exact hper _ ⟨_,rfl⟩ x

end LiuV3

#print axioms LiuV3.schemeWeightedMean_stages
#print axioms LiuV3.schemeWeightedMean_mul
#print axioms LiuV3.kernelConjugation_apply
#print axioms LiuV3.schemeWeightedMean_rational_left
