/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.VectorExtension
import Functoriality.LiuV3.PairingFourier

/-! The exchange calculation with genuine adelic weighted periods.
This formulation uses the exact diagrams of the two preimages and
the commutator identity on rational X lifts. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality Topology MeasureTheory
open scoped TauCeti.PointTopology RestrictedProduct PlaceCompletionExtension
variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {G LX LY K : _root_.CommHopfAlgCat.{0} F}
  [Algebra.FiniteType F G] [Algebra.FiniteType F LX] [Algebra.FiniteType F LY] [Algebra.FiniteType F K]
variable {MX MY : Type} [AddCommGroup MX] [Module F MX] [AddCommGroup MY] [Module F MY]
  {m r : ℕ} (bX : Module.Basis (Fin m) F MX) (bY : Module.Basis (Fin r) F MY)
variable {pX : _root_.CommHopfAlgCat.of F (SymmetricAlgebra F MX) ⟶ LX} {iX : LX ⟶ K}
variable {pY : _root_.CommHopfAlgCat.of F (SymmetricAlgebra F MY) ⟶ LY} {iY : LY ⟶ K}

/-- The coordinate expression of the rational pairing character on
the adelic vector group, as a frequency on its actual quotient. -/
theorem rationalFrequency_vectorSchemeQuotientMap
    (ψ : AddChar (Adele k F) ℂ)
    (hp : ∀ c : F, ψ (algebraMap F (Adele k F) c) = 1)
    (c : Fin r → F)
    (v : SchemePoints F (_root_.CommHopfAlgCat.of F (SymmetricAlgebra F MY)) (Adele k F)) :
    rationalFrequency k F ψ hp r c (vectorSchemeQuotientMap k F bY v) =
      ψ (∑ j, algebraMap F (Adele k F) (c j) *
        (vectorSchemePointsMulEquiv bY (Adele k F) v).toAdd j) := by
  rw [ψ.map_sum_eq_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact scalarRationalFrequency_mk k F ψ hp (c j) _

/-- The group-theoretic exchange identity: a rational X-translation
creates the character of the commutator in the partial coefficient. -/
theorem schemeWeightedMean_exchange_identity
    (hX : IsShortExact pX iX) (hK : SplitGaFiltered K)
    (jX : G ⟶ LX) (jY : G ⟶ LY) (hj : jX ≫ iX = jY ≫ iY)
    (χX : AdelicSchemePoints k F LX →* ℂˣ) (χY : AdelicSchemePoints k F LY →* ℂˣ)
    (hrestr : χX.comp (BialgHom.mapDomain iX.hom) = χY.comp (BialgHom.mapDomain iY.hom))
    (hχY : RationalSubgroup k F LY ≤ χY.ker)
    (f : AdelicSchemePoints k F G → ℂ)
    (hper : ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (a : SchemePoints F LX F) (y : AdelicSchemePoints k F LY)
    (n : AdelicSchemePoints k F K)
    (hcomm : BialgHom.mapDomain jX.hom (schemeRational k F LX a) *
      BialgHom.mapDomain jY.hom y *
      (BialgHom.mapDomain jX.hom (schemeRational k F LX a))⁻¹ *
      (BialgHom.mapDomain jY.hom y)⁻¹ =
      BialgHom.mapDomain (jY ≫ iY).hom n)
    (g : AdelicSchemePoints k F G) :
    weightedMean ((BialgHom.mapDomain jY.hom).comp (BialgHom.mapDomain iY.hom))
      (χY.comp (BialgHom.mapDomain iY.hom)) f
      (BialgHom.mapDomain jY.hom y *
        ((BialgHom.mapDomain jX.hom (schemeRational k F LX a))⁻¹*g)) =
    (↑(χY (BialgHom.mapDomain iY.hom n)) : ℂ) *
      weightedMean ((BialgHom.mapDomain jY.hom).comp (BialgHom.mapDomain iY.hom))
        (χY.comp (BialgHom.mapDomain iY.hom)) f (BialgHom.mapDomain jY.hom y*g) := by
  let jXA := BialgHom.mapDomain (A := Adele k F) jX.hom
  let jYA := BialgHom.mapDomain (A := Adele k F) jY.hom
  let iXA := BialgHom.mapDomain (A := Adele k F) iX.hom
  let iYA := BialgHom.mapDomain (A := Adele k F) iY.hom
  let x := jXA (schemeRational k F LX a)
  let z := jYA y
  let f' := weightedMean (jYA.comp iYA) (χY.comp iYA) f
  have hmapX : BialgHom.mapDomain (A := Adele k F) (jX ≫ iX).hom = jXA.comp iXA := by
    rw [_root_.CommHopfAlgCat.hom_comp,BialgHom.mapDomain_comp] <;> rfl
  have hmapY : BialgHom.mapDomain (A := Adele k F) (jY ≫ iY).hom = jYA.comp iYA := by
    rw [_root_.CommHopfAlgCat.hom_comp,BialgHom.mapDomain_comp] <;> rfl
  have hmaps : jXA.comp iXA = jYA.comp iYA := by rw [← hmapX, hj, hmapY]
  have hleft : f' (x * (z*(x⁻¹*g))) = f' (z*(x⁻¹*g)) := by
    have hh := schemeWeightedMean_rational_left k F hX hK jX χX f hper a (z*(x⁻¹*g))
    change weightedMean (jXA.comp iXA) (χX.comp iXA) f
      (x*(z*(x⁻¹*g))) = weightedMean (jXA.comp iXA) (χX.comp iXA) f (z*(x⁻¹*g)) at hh
    rw [hmaps, hrestr] at hh
    exact hh
  have hχK : RationalSubgroup k F K ≤ (χY.comp iYA).ker := by
    rintro _ ⟨a₀,rfl⟩
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,schemeRational_mapDomain]
    exact MonoidHom.mem_ker.mp (hχY ⟨_,rfl⟩)
  have hchange : x * (z*(x⁻¹*g)) = (jYA.comp iYA) n * (z*g) := by
    change x*z*x⁻¹*z⁻¹ = BialgHom.mapDomain (jY ≫ iY).hom n at hcomm
    rw [hmapY] at hcomm
    rw [← hcomm]
    group
  change f' (z*(x⁻¹*g)) = (↑(χY (iYA n)) : ℂ) * f' (z*g)
  rw [← hleft,hchange]
  have hh := schemeWeightedMean_mul k F hK (jY ≫ iY) (χY.comp iYA) hχK f hper (z*g) n
  rw [hmapY] at hh
  exact hh

set_option maxHeartbeats 1500000 in
/-- Root exchange on the actual preimage exact diagrams, for one fixed
automorphic function. No closure of a space of functions under right
translation is needed. The splitness and commutation hypotheses here
describe the two preimage diagrams; their canonical construction from N
is given in CanonicalPreimage.lean and CanonicalRootExchange.lean. -/
theorem rootExchange_on_exact_diagrams
    (hX : IsShortExact pX iX) (hY : IsShortExact pY iY)
    (hK : SplitGaFiltered K)
    (jX : G ⟶ LX) (jY : G ⟶ LY) (hj : jX ≫ iX = jY ≫ iY)
    (χX : AdelicSchemePoints k F LX →* ℂˣ) (χY : AdelicSchemePoints k F LY →* ℂˣ)
    (hrestr : χX.comp (BialgHom.mapDomain iX.hom) = χY.comp (BialgHom.mapDomain iY.hom))
    (hχXc : Continuous fun y : AdelicSchemePoints k F LX => (↑(χX y) : ℂ))
    (hχYc : Continuous fun y : AdelicSchemePoints k F LY => (↑(χY y) : ℂ))
    (hχY : RationalSubgroup k F LY ≤ χY.ker)
    (hχX : RationalSubgroup k F LX ≤ χX.ker)
    (ψ : AddChar (Adele k F) ℂ)
    (hp : ∀ c : F, ψ (algebraMap F (Adele k F) c) = 1)
    (hψc : Continuous ψ) (hψ : ψ ≠ 1)
    (β : (Fin m → F) →ₗ[F] (Fin r → F) →ₗ[F] F)
    (hβ : Function.Surjective β)
    (hcomm : ∀ a : SchemePoints F LX F, ∀ y : AdelicSchemePoints k F LY,
      ∃ n : AdelicSchemePoints k F K,
        BialgHom.mapDomain jX.hom (schemeRational k F LX a) *
          BialgHom.mapDomain jY.hom y *
          (BialgHom.mapDomain jX.hom (schemeRational k F LX a))⁻¹ *
          (BialgHom.mapDomain jY.hom y)⁻¹ = BialgHom.mapDomain (jY ≫ iY).hom n ∧
        (↑(χY (BialgHom.mapDomain iY.hom n)) : ℂ) =
          ψ (∑ j, algebraMap F (Adele k F)
            (β ((vectorSchemePointsMulEquiv bX F
              (BialgHom.mapDomain pX.hom a)).toAdd) (fun l => if l = j then 1 else 0)) *
              (vectorSchemePointsMulEquiv bY (Adele k F)
                (BialgHom.mapDomain pY.hom y)).toAdd j))
    (f : AdelicSchemePoints k F G → ℂ)
    (hper : ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (U : CompactOpenSubgroup (AdelicSchemePoints k F G))
    (hU : ∀ u ∈ U.toSubgroup, ∀ x, f (x*u) = f x)
    (hnz : ∃ g, weightedMean (BialgHom.mapDomain jX.hom) χX f g ≠ 0) :
    ∃ g, weightedMean (BialgHom.mapDomain jY.hom) χY f g ≠ 0 := by
  classical
  by_contra! hz
  let jXA := BialgHom.mapDomain (A := Adele k F) jX.hom
  let jYA := BialgHom.mapDomain (A := Adele k F) jY.hom
  let iXA := BialgHom.mapDomain (A := Adele k F) iX.hom
  let iYA := BialgHom.mapDomain (A := Adele k F) iY.hom
  let f' := weightedMean (jYA.comp iYA) (χY.comp iYA) f
  let q := schemeVectorQuotientMap k F bY pY
  have hq : IsOpenQuotientMap q := schemeVectorQuotientMap_isOpenQuotientMap k F bY hY hK
  letI := isLocallyElliptic_vectorExtension k F bY hY hK
  letI := isLocallyElliptic_vectorExtension k F bX hX hK
  letI : T2Space (VectorAdeleQuotient k F r) := t2Space_vectorAdeleQuotient k F r
  letI : MeasurableSpace (VectorAdeleQuotient k F r) := borel _
  letI : BorelSpace (VectorAdeleQuotient k F r) := ⟨rfl⟩
  let ν : Measure (VectorAdeleQuotient k F r) := Measure.haarMeasure ⊤
  letI : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  obtain ⟨C,hC⟩ := exists_compactOpenSubgroup_vectorExtension_cover k F bY hY hK
  have hΓ : RationalSubgroup k F LY ≤ q.ker := by
    rintro _ ⟨y,rfl⟩
    rw [MonoidHom.mem_ker]
    change vectorSchemeQuotientMap k F bY
      (BialgHom.mapDomain pY.hom (schemeRational k F LY y)) = 1
    rw [schemeRational_mapDomain, ← MonoidHom.mem_ker, vectorSchemeQuotientMap_ker]
    exact ⟨_,rfl⟩
  have hf : Continuous f := (isLocallyConstant_of_le_rightTranslationStabilizer U.isOpen
    (fun u hu => mem_rightTranslationStabilizer.2 (hU u hu))).continuous
  have hpartial (g : AdelicSchemePoints k F G) : f' g = 0 := by
    obtain ⟨w,hwlc,hw⟩ := schemeWeightedMean_desc_locallyConstant k F bY hY hK
      jY χY hχY (isLocallyConstant_adelicCharacter k F χY hχYc) f hper U hU g
    have hwzero : w = 0 := by
      apply vectorAdeleQuotient_pairing_fourier_unique_haar k F ψ hp hψc hψ m r β hβ ν w hwlc
      intro c
      let a₀ := (vectorSchemePointsMulEquiv bX F).symm (Multiplicative.ofAdd c)
      obtain ⟨a,ha⟩ := mapDomain_surjective_of_splitGaFiltered_kernel F hX hK a₀
      let x := jXA (schemeRational k F LX a)
      let freq := rationalFrequency k F ψ hp r (fun j => β c (fun l => if l = j then 1 else 0))
      have hcoef : ∀ y : AdelicSchemePoints k F LY,
          w (q y) * freq (q y) =
          f' (jYA y*(x⁻¹*g)) * (↑(χY y⁻¹) : ℂ) := by
        intro y
        obtain ⟨n,hn,hχn⟩ := hcomm a y
        rw [ha, MulEquiv.apply_symm_apply] at hχn
        have hfq : (↑(χY (iYA n)) : ℂ) = freq (q y) := by
          change _ = rationalFrequency k F ψ hp r _
            (vectorSchemeQuotientMap k F bY (BialgHom.mapDomain pY.hom y))
          rw [rationalFrequency_vectorSchemeQuotientMap]
          exact hχn
        have hex := schemeWeightedMean_exchange_identity k F hX hK jX jY hj
          χX χY hrestr hχY f hper a y n hn g
        change f' (jYA y*(x⁻¹*g)) = (↑(χY (iYA n)) : ℂ) * f' (jYA y*g) at hex
        rw [hw, hex, hfq]
        change f' (jYA y*g) * (↑(χY y⁻¹) : ℂ) * freq (q y) =
          freq (q y) * f' (jYA y*g) * (↑(χY y⁻¹) : ℂ)
        ring
      have hcont : Continuous (fun v => w v * freq v) := by
        apply hq.isQuotientMap.continuous_iff.mpr
        have hh : ((fun v => w v * freq v) ∘ q) =
            fun y => f' (jYA y*(x⁻¹*g)) * (↑(χY y⁻¹) : ℂ) := funext hcoef
        rw [hh]
        have hmaps : BialgHom.mapDomain (A := Adele k F) (jY ≫ iY).hom = jYA.comp iYA := by
          rw [_root_.CommHopfAlgCat.hom_comp,BialgHom.mapDomain_comp] <;> rfl
        have hc := weightedMean_isLocallyConstant_of_right_open k F hK (jY ≫ iY)
          (χY.comp iYA) f U hU
        rw [hmaps] at hc
        exact (hc.continuous.comp ((BialgHom.continuous_mapDomain jY.hom).mul continuous_const)).mul
          (hχYc.comp continuous_inv)
      change (∫ v, w v * freq v ∂ν) = 0
      rw [← compactOpenMean_eq_integral_comp_surjective (RationalSubgroup k F LY) C hC
        q hq.continuous hq.surjective hΓ ν _ hcont]
      simp only [hcoef]
      have hstage := schemeWeightedMean_stages_vectorExtension k F bY hY hK jY χY hχYc hχY f hf hper (x⁻¹*g)
      rw [← hstage]
      exact hz _
    have hh := hw (1 : AdelicSchemePoints k F LY)
    rw [hwzero] at hh
    change 0 = f' (jYA 1*g) * (↑(χY (1 : AdelicSchemePoints k F LY)⁻¹) : ℂ) at hh
    simp only [map_one,one_mul,inv_one,Units.val_one,mul_one] at hh
    exact hh.symm
  have hmX : BialgHom.mapDomain (A := Adele k F) (jX ≫ iX).hom = jXA.comp iXA := by
    rw [_root_.CommHopfAlgCat.hom_comp,BialgHom.mapDomain_comp] <;> rfl
  have hmY : BialgHom.mapDomain (A := Adele k F) (jY ≫ iY).hom = jYA.comp iYA := by
    rw [_root_.CommHopfAlgCat.hom_comp,BialgHom.mapDomain_comp] <;> rfl
  have hm : jXA.comp iXA = jYA.comp iYA := by rw [← hmX,hj,hmY]
  obtain ⟨g,hg⟩ := hnz
  apply hg
  rw [schemeWeightedMean_stages_vectorExtension k F bX hX hK jX χX hχXc hχX f hf hper]
  change compactOpenMean (fun y => weightedMean (jXA.comp iXA) (χX.comp iXA)
      f (jXA y*g) * (↑(χX y⁻¹) : ℂ)) = 0
  rw [hm,hrestr]
  change compactOpenMean (fun y => f' (jXA y*g) * (↑(χX y⁻¹) : ℂ)) = 0
  simp only [hpartial, zero_mul]
  exact compactOpenMean_const 0

end LiuV3

#print axioms LiuV3.rationalFrequency_vectorSchemeQuotientMap
#print axioms LiuV3.schemeWeightedMean_exchange_identity

#print axioms LiuV3.rootExchange_on_exact_diagrams
