/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SchemeWeightedMean
import Functoriality.LiuV3.VectorSchemeQuotient
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Nonarchimedean

/-! Descent of the actual character-weighted partial coefficient through
the vector quotient by rational points. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality Topology MeasureTheory
open scoped TauCeti.PointTopology RestrictedProduct PlaceCompletionExtension
variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {G L K : _root_.CommHopfAlgCat.{0} F}
  [Algebra.FiniteType F G] [Algebra.FiniteType F L] [Algebra.FiniteType F K]
variable {M : Type} [AddCommGroup M] [Module F M] {r : ℕ} (b : Module.Basis (Fin r) F M)
variable {p : _root_.CommHopfAlgCat.of F (SymmetricAlgebra F M) ⟶ L} {i : L ⟶ K}

/-- An actual split-unipotent quotient map is open, by its proved scheme section. -/
theorem splitGaFiltered_isOpenQuotientMap
    {P : _root_.CommHopfAlgCat.{0} F} {p : P ⟶ L} {i : L ⟶ K}
    (h : IsShortExact p i) (hK : SplitGaFiltered K) :
    IsOpenQuotientMap (BialgHom.mapDomain (A := Adele k F) p.hom) := by
  obtain ⟨s,hs⟩ := exists_splitGaFiltered_quotient_section h hK
  let e := quotientSectionPoints_homeomorph (Adele k F) h s hs
  have he : (BialgHom.mapDomain (A := Adele k F) p.hom : AdelicSchemePoints k F L → _) =
      Prod.snd ∘ e.symm := by
    funext x
    have hh := congrArg (BialgHom.mapDomain (A := Adele k F) p.hom) (e.apply_symm_apply x)
    change BialgHom.mapDomain p.hom
        (BialgHom.mapDomain i.hom (e.symm x).1 * quotientSectionPoints (Adele k F) s (e.symm x).2) = _ at hh
    simpa only [map_mul,h.mapDomain_hom_mapDomain_hom_eq_one,one_mul,
      quotientSectionPoints_rightInverse _ s hs, Function.comp_apply] using hh.symm
  rw [he]
  exact isOpenQuotientMap_snd.comp e.symm.isOpenQuotientMap

/-- Quotient by the actual normal kernel and then the diagonal rational
points of the vector group. -/
noncomputable def schemeVectorQuotientMap
    (p : _root_.CommHopfAlgCat.of F (SymmetricAlgebra F M) ⟶ L) :
    AdelicSchemePoints k F L →* VectorAdeleQuotient k F r :=
  (vectorSchemeQuotientMap k F b).comp (BialgHom.mapDomain p.hom)

theorem schemeVectorQuotientMap_isOpenQuotientMap
    (h : IsShortExact p i) (hK : SplitGaFiltered K) :
    IsOpenQuotientMap (schemeVectorQuotientMap k F b p) :=
  (vectorSchemeQuotientMap_isOpenQuotientMap k F b).comp
    (splitGaFiltered_isOpenQuotientMap k F h hK)

/-- A point in the kernel of the composed projection is a rational L-point
times a K-adelic point. Rational lifts are obtained from splitness. -/
theorem schemeVectorQuotientMap_ker_decomposition
    (h : IsShortExact p i) (hK : SplitGaFiltered K)
    (y : AdelicSchemePoints k F L) (hy : schemeVectorQuotientMap k F b p y = 1) :
    ∃ a : SchemePoints F L F, ∃ n : AdelicSchemePoints k F K,
      y = schemeRational k F L a * BialgHom.mapDomain i.hom n := by
  have hm : BialgHom.mapDomain (A := Adele k F) p.hom y ∈
      (vectorSchemeQuotientMap k F b).ker := hy
  rw [vectorSchemeQuotientMap_ker] at hm
  obtain ⟨a₀,ha₀⟩ := hm
  obtain ⟨a,ha⟩ := mapDomain_surjective_of_splitGaFiltered_kernel F h hK a₀
  let z := (schemeRational k F L a)⁻¹ * y
  have hz : z ∈ (BialgHom.mapDomain (A := Adele k F) p.hom).ker := by
    rw [MonoidHom.mem_ker]
    dsimp [z]
    rw [map_mul,map_inv,schemeRational_mapDomain,ha,ha₀,inv_mul_cancel]
  obtain ⟨n,hn⟩ : ∃ n : AdelicSchemePoints k F K,
      BialgHom.mapDomain i.hom n = z :=
    (h.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of F (Adele k F))).le hz
  refine ⟨a,n,?_⟩
  rw [hn]
  dsimp [z]
  group

/-- The weighted partial coefficient has the local constancy of the
original function's right open stabilizer. -/
theorem weightedMean_isLocallyConstant_of_right_open
    (hK : SplitGaFiltered K) (j : G ⟶ K)
    (χ : AdelicSchemePoints k F K →* ℂˣ)
    (f : AdelicSchemePoints k F G → ℂ)
    (U : CompactOpenSubgroup (AdelicSchemePoints k F G))
    (hU : ∀ u ∈ U.toSubgroup, ∀ x, f (x*u) = f x) :
    IsLocallyConstant (weightedMean (BialgHom.mapDomain j.hom) χ f) := by
  letI := hK.isLocallyElliptic_adelicPoints k F
  apply isLocallyConstant_of_le_rightTranslationStabilizer U.isOpen
  intro u hu
  exact mem_rightTranslationStabilizer.2
    (fun g => weightedMean_right_invariant _ _ f U.toSubgroup hU u hu g)

/-- The twisted partial coefficient descends to the actual Y(A)/Y(F).
Both transformations used here are proved character-weighted mean
identities on the actual scheme-point groups. -/
theorem schemeWeightedMean_desc
    (h : IsShortExact p i) (hK : SplitGaFiltered K) (j : G ⟶ L)
    (χ : AdelicSchemePoints k F L →* ℂˣ)
    (hχ : RationalSubgroup k F L ≤ χ.ker)
    (f : AdelicSchemePoints k F G → ℂ)
    (hper : ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (g : AdelicSchemePoints k F G) :
    ∃ w : VectorAdeleQuotient k F r → ℂ, ∀ y : AdelicSchemePoints k F L,
      w (schemeVectorQuotientMap k F b p y) =
        weightedMean ((BialgHom.mapDomain j.hom).comp (BialgHom.mapDomain i.hom))
          (χ.comp (BialgHom.mapDomain i.hom)) f (BialgHom.mapDomain j.hom y*g) *
          (↑(χ y⁻¹) : ℂ) := by
  classical
  letI := hK.isLocallyElliptic_adelicPoints k F
  let jA := BialgHom.mapDomain (A := Adele k F) j.hom
  let iA := BialgHom.mapDomain (A := Adele k F) i.hom
  let f' := weightedMean (jA.comp iA) (χ.comp iA) f
  let v := fun y : AdelicSchemePoints k F L => f' (jA y*g) * (↑(χ y⁻¹) : ℂ)
  let q := schemeVectorQuotientMap k F b p
  have hs : Function.Surjective q := (schemeVectorQuotientMap_isOpenQuotientMap k F b h hK).surjective
  have hχK : RationalSubgroup k F K ≤ (χ.comp iA).ker := by
    rintro _ ⟨a,rfl⟩
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,schemeRational_mapDomain]
    exact MonoidHom.mem_ker.mp (hχ ⟨_,rfl⟩)
  have hleftK (n : AdelicSchemePoints k F K) (y : AdelicSchemePoints k F L) :
      v (iA n*y) = v y := by
    dsimp [v]
    rw [map_mul,mul_assoc]
    have he : f' (jA (iA n) * (jA y*g)) =
        (↑(χ (iA n)) : ℂ) * f' (jA y*g) := by
      have hj : BialgHom.mapDomain (A := Adele k F) (j ≫ i).hom = jA.comp iA := by
        rw [_root_.CommHopfAlgCat.hom_comp,BialgHom.mapDomain_comp] <;> rfl
      have hh := schemeWeightedMean_mul k F hK (j ≫ i) (χ.comp iA) hχK f hper (jA y*g) n
      rw [hj] at hh
      exact hh
    rw [he,mul_inv_rev,map_mul,map_inv χ (iA n)]
    simp only [Units.val_mul]
    have hc : (↑(χ (iA n)) : ℂ) * (↑((χ (iA n))⁻¹) : ℂ) = 1 := by
      rw [← Units.val_mul,mul_inv_cancel]
      rfl
    calc _ = (f' (jA y*g) * (↑(χ y⁻¹) : ℂ)) *
          ((↑(χ (iA n)) : ℂ) * (↑((χ (iA n))⁻¹) : ℂ)) := by ring
      _ = _ := by rw [hc,mul_one]
  have hleftR (a : SchemePoints F L F) (y : AdelicSchemePoints k F L) :
      v (schemeRational k F L a*y) = v y := by
    dsimp [v]
    rw [map_mul,mul_assoc]
    have he : f' (jA (schemeRational k F L a) * (jA y*g)) = f' (jA y*g) :=
      schemeWeightedMean_rational_left k F h hK j χ f hper a _
    rw [he,mul_inv_rev,map_mul,map_inv χ (schemeRational k F L a),
      MonoidHom.mem_ker.mp (hχ ⟨a,rfl⟩),inv_one,mul_one]
  have hconstant (y z : AdelicSchemePoints k F L) (hyz : q y = q z) : v y = v z := by
    have hy : q (y*z⁻¹) = 1 := by
      rw [map_mul,map_inv,hyz]
      exact mul_inv_cancel (q z)
    obtain ⟨a,n,hn⟩ := schemeVectorQuotientMap_ker_decomposition k F b h hK _ hy
    have hz : y = schemeRational k F L a * (iA n*z) := by
      calc y = (y*z⁻¹)*z := by group
        _ = _ := by rw [hn,mul_assoc]
    rw [hz,hleftR,hleftK]
  exact ⟨fun x => v (hs x).choose, fun y => hconstant _ _ (hs (q y)).choose_spec⟩

/-- Local constancy descends along an open surjection, without any
assumption that its fibres are discrete. -/
theorem isLocallyConstant_of_comp_openQuotient {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {q : A → B}
    (hq : IsOpenQuotientMap q) (w : B → C)
    (hw : IsLocallyConstant (w ∘ q)) : IsLocallyConstant w := by
  intro s
  exact hq.isQuotientMap.isCoinducing.isOpen_preimage.mp (hw s)

/-- The descended coefficient is locally constant if the original
function has open right stabilizer and the character is locally constant. -/
theorem schemeWeightedMean_desc_locallyConstant
    (h : IsShortExact p i) (hK : SplitGaFiltered K) (j : G ⟶ L)
    (χ : AdelicSchemePoints k F L →* ℂˣ)
    (hχ : RationalSubgroup k F L ≤ χ.ker)
    (hχlc : IsLocallyConstant χ)
    (f : AdelicSchemePoints k F G → ℂ)
    (hper : ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (U : CompactOpenSubgroup (AdelicSchemePoints k F G))
    (hU : ∀ u ∈ U.toSubgroup, ∀ x, f (x*u) = f x)
    (g : AdelicSchemePoints k F G) :
    ∃ w : VectorAdeleQuotient k F r → ℂ, IsLocallyConstant w ∧
      ∀ y : AdelicSchemePoints k F L, w (schemeVectorQuotientMap k F b p y) =
        weightedMean ((BialgHom.mapDomain j.hom).comp (BialgHom.mapDomain i.hom))
          (χ.comp (BialgHom.mapDomain i.hom)) f (BialgHom.mapDomain j.hom y*g) *
          (↑(χ y⁻¹) : ℂ) := by
  obtain ⟨w,hw⟩ := schemeWeightedMean_desc k F b h hK j χ hχ f hper g
  refine ⟨w, isLocallyConstant_of_comp_openQuotient
    (schemeVectorQuotientMap_isOpenQuotientMap k F b h hK) w ?_,hw⟩
  have hj : BialgHom.mapDomain (A := Adele k F) (j ≫ i).hom =
      (BialgHom.mapDomain j.hom).comp (BialgHom.mapDomain i.hom) := by
    rw [_root_.CommHopfAlgCat.hom_comp,BialgHom.mapDomain_comp]
  have hloc := weightedMean_isLocallyConstant_of_right_open k F hK (j ≫ i)
    (χ.comp (BialgHom.mapDomain i.hom)) f U hU
  rw [hj] at hloc
  have heq : (w ∘ schemeVectorQuotientMap k F b p) = _ := funext hw
  rw [heq]
  exact (hloc.comp_continuous ((BialgHom.continuous_mapDomain j.hom).mul continuous_const)).mul
    ((hχlc.comp ((↑) : ℂˣ → ℂ)).comp_continuous continuous_inv)

end LiuV3

#print axioms LiuV3.splitGaFiltered_isOpenQuotientMap
#print axioms LiuV3.schemeVectorQuotientMap_isOpenQuotientMap
#print axioms LiuV3.schemeVectorQuotientMap_ker_decomposition
#print axioms LiuV3.weightedMean_isLocallyConstant_of_right_open
#print axioms LiuV3.schemeWeightedMean_desc

#print axioms LiuV3.isLocallyConstant_of_comp_openQuotient
#print axioms LiuV3.schemeWeightedMean_desc_locallyConstant
