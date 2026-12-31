/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.SchemeRootExchange
import Functoriality.LiuV3.ExactPreimage
import TauCeti.Algebra.AlgebraicGroup.Product
set_option maxHeartbeats 1500000

/-! Actual group-scheme formulation of the root-exchange argument:
the quotient of N is the product of the two vector groups and the
two subgroups are represented by commuting preimage exact diagrams.
-/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality Topology MeasureTheory
open scoped TauCeti.PointTopology RestrictedProduct PlaceCompletionExtension TensorProduct
variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {MX MY : Type} [AddCommGroup MX] [Module F MX] [AddCommGroup MY] [Module F MY]
  {m r : ℕ} (bX : Module.Basis (Fin m) F MX) (bY : Module.Basis (Fin r) F MY)

noncomputable abbrev vectorProduct := _root_.CommHopfAlgCat.of F
  (SymmetricAlgebra F MX ⊗[F] SymmetricAlgebra F MY)

noncomputable def vectorProductLeft :
    vectorProduct F (MX := MX) (MY := MY) ⟶ _root_.CommHopfAlgCat.of F (SymmetricAlgebra F MX) :=
  _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectLeft
    (R := F) (H₁ := SymmetricAlgebra F MX) (H₂ := SymmetricAlgebra F MY))

noncomputable def vectorProductRight :
    vectorProduct F (MX := MX) (MY := MY) ⟶ _root_.CommHopfAlgCat.of F (SymmetricAlgebra F MY) :=
  _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectRight
    (R := F) (H₁ := SymmetricAlgebra F MX) (H₂ := SymmetricAlgebra F MY))

include bX bY in
/-- The specified quotient is an actual commutative group scheme on
adelic points, via the product and vector point equivalences. -/
theorem vectorProduct_points_comm
    (x y : SchemePoints F (vectorProduct F (MX := MX) (MY := MY)) (Adele k F)) :
    x*y = y*x := by
  let e := AffineGroup.Product.pointsMulEquiv (R := F) (A := Adele k F)
    (H₁ := SymmetricAlgebra F MX) (H₂ := SymmetricAlgebra F MY)
  apply e.injective
  rw [map_mul,map_mul]
  apply Prod.ext
  · apply (vectorSchemePointsMulEquiv bX (Adele k F)).injective
    change vectorSchemePointsMulEquiv bX (Adele k F) ((e x).1*(e y).1) =
      vectorSchemePointsMulEquiv bX (Adele k F) ((e y).1*(e x).1)
    rw [map_mul,map_mul,mul_comm]
  · apply (vectorSchemePointsMulEquiv bY (Adele k F)).injective
    change vectorSchemePointsMulEquiv bY (Adele k F) ((e x).2*(e y).2) =
      vectorSchemePointsMulEquiv bY (Adele k F) ((e y).2*(e x).2)
    rw [map_mul,map_mul,mul_comm]

/-- Scalar extension of a rational bilinear form, in chosen coordinates. -/
noncomputable def pairingOnAdeles
    (β : (Fin m → F) →ₗ[F] (Fin r → F) →ₗ[F] F)
    (x : Fin m → Adele k F) (y : Fin r → Adele k F) : Adele k F :=
  ∑ j, (∑ i, x i * algebraMap F (Adele k F)
      (β (fun l => if l = i then 1 else 0) (fun l => if l = j then 1 else 0))) * y j

theorem pairingOnAdeles_rational_left
    (β : (Fin m → F) →ₗ[F] (Fin r → F) →ₗ[F] F) (a : Fin m → F)
    (y : Fin r → Adele k F) :
    pairingOnAdeles k F β (fun i => algebraMap F (Adele k F) (a i)) y =
      ∑ j, algebraMap F (Adele k F) (β a (fun l => if l = j then 1 else 0)) * y j := by
  unfold pairingOnAdeles
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have ha : (∑ i : Fin m, a i • (fun l : Fin m => if l = i then (1 : F) else 0)) = a := by
    funext l
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,mul_ite]
  have hb : β a (fun l => if l = j then 1 else 0) =
      ∑ i : Fin m, a i * β (fun l => if l = i then 1 else 0) (fun l => if l = j then 1 else 0) := by
    conv_lhs => rw [← ha]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [hb,map_sum]
  simp only [map_mul]

variable {G N K LX LY : _root_.CommHopfAlgCat.{0} F}
  [Algebra.FiniteType F G] [Algebra.FiniteType F N] [Algebra.FiniteType F K]
  [Algebra.FiniteType F LX] [Algebra.FiniteType F LY]
variable {p : vectorProduct F (MX := MX) (MY := MY) ⟶ N} {i : N ⟶ K}
variable {pX : _root_.CommHopfAlgCat.of F (SymmetricAlgebra F MX) ⟶ LX} {iX : LX ⟶ K}
variable {pY : _root_.CommHopfAlgCat.of F (SymmetricAlgebra F MY) ⟶ LY} {iY : LY ⟶ K}

include bX bY in
/-- The commutator of points of N belongs to the actual kernel N'
because its quotient is the product of the two vector groups. -/
theorem vectorQuotient_commutator_lifts
    (hN : IsShortExact p i) (x y : AdelicSchemePoints k F N) :
    ∃ n : AdelicSchemePoints k F K,
      x*y*x⁻¹*y⁻¹ = BialgHom.mapDomain i.hom n := by
  have hh : x*y*x⁻¹*y⁻¹ ∈ (BialgHom.mapDomain (A := Adele k F) p.hom).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_mul,map_inv,map_inv]
    rw [vectorProduct_points_comm k F bX bY (BialgHom.mapDomain p.hom x) (BialgHom.mapDomain p.hom y)]
    exact (congrArg (fun t => t * (BialgHom.mapDomain p.hom y)⁻¹)
      (mul_inv_cancel_right (BialgHom.mapDomain p.hom y) (BialgHom.mapDomain p.hom x))).trans (mul_inv_cancel (BialgHom.mapDomain p.hom y))
  obtain ⟨n,hn⟩ := (hN.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of F (Adele k F))).le hh
  exact ⟨n,hn.symm⟩

/-- Root exchange for a fixed function and actual algebraic-group diagrams.
The product quotient, commutator pairing, rational-periodic smoothness
and one-sided surjectivity are all represented explicitly. The exact
preimage diagrams specify the two subgroups (see
schemeExactDiagram_preimage_points). -/
theorem actualRootExchange_fixed_function
    (hN : IsShortExact p i) (hK : SplitGaFiltered K)
    (hX : IsShortExact pX iX) (hY : IsShortExact pY iY)
    (j : G ⟶ N) (jX : N ⟶ LX) (jY : N ⟶ LY)
    (hXker : jX ≫ iX = i) (hYker : jY ≫ iY = i)
    (_hXsq : p ≫ jX = vectorProductLeft F ≫ pX)
    (_hYsq : p ≫ jY = vectorProductRight F ≫ pY)
    (χX : AdelicSchemePoints k F LX →* ℂˣ) (χY : AdelicSchemePoints k F LY →* ℂˣ)
    (hrestr : χX.comp (BialgHom.mapDomain iX.hom) = χY.comp (BialgHom.mapDomain iY.hom))
    (hχXc : Continuous fun y : AdelicSchemePoints k F LX => (↑(χX y) : ℂ))
    (hχYc : Continuous fun y : AdelicSchemePoints k F LY => (↑(χY y) : ℂ))
    (hχX : RationalSubgroup k F LX ≤ χX.ker)
    (hχY : RationalSubgroup k F LY ≤ χY.ker)
    (ψ : AddChar (Adele k F) ℂ)
    (hp : ∀ c : F, ψ (algebraMap F (Adele k F) c) = 1)
    (hψc : Continuous ψ) (hψ : ψ ≠ 1)
    (β : (Fin m → F) →ₗ[F] (Fin r → F) →ₗ[F] F)
    (hβ : Function.Surjective β)
    (hcomm : ∀ x : AdelicSchemePoints k F LX, ∀ y : AdelicSchemePoints k F LY,
      ∀ n : AdelicSchemePoints k F K,
        BialgHom.mapDomain jX.hom x * BialgHom.mapDomain jY.hom y *
          (BialgHom.mapDomain jX.hom x)⁻¹ * (BialgHom.mapDomain jY.hom y)⁻¹ =
          BialgHom.mapDomain i.hom n →
        (↑(χY (BialgHom.mapDomain iY.hom n)) : ℂ) =
          ψ (pairingOnAdeles k F β
            (vectorSchemePointsMulEquiv bX (Adele k F) (BialgHom.mapDomain pX.hom x)).toAdd
            (vectorSchemePointsMulEquiv bY (Adele k F) (BialgHom.mapDomain pY.hom y)).toAdd))
    (f : AdelicSchemePoints k F G → ℂ)
    (hper : ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (U : CompactOpenSubgroup (AdelicSchemePoints k F G))
    (hU : ∀ u ∈ U.toSubgroup, ∀ x, f (x*u) = f x)
    (hnz : ∃ g, weightedMean (BialgHom.mapDomain (j ≫ jX).hom) χX f g ≠ 0) :
    ∃ g, weightedMean (BialgHom.mapDomain (j ≫ jY).hom) χY f g ≠ 0 := by
  have hj : (j ≫ jX) ≫ iX = (j ≫ jY) ≫ iY := by simp [Category.assoc,hXker,hYker]
  apply rootExchange_on_exact_diagrams k F bX bY hX hY hK (j ≫ jX) (j ≫ jY) hj
    χX χY hrestr hχXc hχYc hχY hχX ψ hp hψc hψ β hβ _ f hper U hU hnz
  intro a y
  let x := schemeRational k F LX a
  obtain ⟨n,hn⟩ := vectorQuotient_commutator_lifts k F bX bY hN
    (BialgHom.mapDomain jX.hom x) (BialgHom.mapDomain jY.hom y)
  refine ⟨n,?_,?_⟩
  · have hc := congrArg (BialgHom.mapDomain (A := Adele k F) j.hom) hn
    simp only [map_mul,map_inv,← MonoidHom.comp_apply,← BialgHom.mapDomain_comp,
      ← _root_.CommHopfAlgCat.hom_comp] at hc
    simpa only [Category.assoc,hYker,x] using hc
  · rw [hcomm x y n hn]
    have hx : (vectorSchemePointsMulEquiv bX (Adele k F)
        (BialgHom.mapDomain pX.hom x)).toAdd =
        fun j => algebraMap F (Adele k F)
          ((vectorSchemePointsMulEquiv bX F (BialgHom.mapDomain pX.hom a)).toAdd j) := by
      funext j
      dsimp [x]
      rw [schemeRational_mapDomain]
      exact vectorSchemePointsMulEquiv_mapValue bX F (Algebra.ofId F (Adele k F)) _ j
    rw [hx,pairingOnAdeles_rational_left]

/-- The existential nonvanishing statement on a space of automorphic
functions, in a scheme-theoretic preimage diagram presentation. The
closed embeddings and the splitness of N record the geometric setting;
the proof uses splitness of the common kernel. No translation closure
of V is required. -/
theorem lemma8_1_preimage_diagram
    (hN : IsShortExact p i) (_hNsplit : SplitGaFiltered N) (hK : SplitGaFiltered K)
    (hX : IsShortExact pX iX) (hY : IsShortExact pY iY)
    (j : G ⟶ N) (jX : N ⟶ LX) (jY : N ⟶ LY)
    (_hjclosed : Function.Surjective j.hom)
    (_hjXclosed : Function.Surjective jX.hom)
    (_hjYclosed : Function.Surjective jY.hom)
    (hXker : jX ≫ iX = i) (hYker : jY ≫ iY = i)
    (hXsq : p ≫ jX = vectorProductLeft F ≫ pX)
    (hYsq : p ≫ jY = vectorProductRight F ≫ pY)
    (χX : AdelicSchemePoints k F LX →* ℂˣ) (χY : AdelicSchemePoints k F LY →* ℂˣ)
    (hrestr : χX.comp (BialgHom.mapDomain iX.hom) = χY.comp (BialgHom.mapDomain iY.hom))
    (hχXc : Continuous fun y : AdelicSchemePoints k F LX => (↑(χX y) : ℂ))
    (hχYc : Continuous fun y : AdelicSchemePoints k F LY => (↑(χY y) : ℂ))
    (hχX : RationalSubgroup k F LX ≤ χX.ker)
    (hχY : RationalSubgroup k F LY ≤ χY.ker)
    (ψ : AddChar (Adele k F) ℂ)
    (hp : ∀ c : F, ψ (algebraMap F (Adele k F) c) = 1)
    (hψc : Continuous ψ) (hψ : ψ ≠ 1)
    (β : (Fin m → F) →ₗ[F] (Fin r → F) →ₗ[F] F)
    (hβ : Function.Surjective β)
    (hcomm : ∀ x : AdelicSchemePoints k F LX, ∀ y : AdelicSchemePoints k F LY,
      ∀ n : AdelicSchemePoints k F K,
        BialgHom.mapDomain jX.hom x * BialgHom.mapDomain jY.hom y *
          (BialgHom.mapDomain jX.hom x)⁻¹ * (BialgHom.mapDomain jY.hom y)⁻¹ =
          BialgHom.mapDomain i.hom n →
        (↑(χY (BialgHom.mapDomain iY.hom n)) : ℂ) =
          ψ (pairingOnAdeles k F β
            (vectorSchemePointsMulEquiv bX (Adele k F) (BialgHom.mapDomain pX.hom x)).toAdd
            (vectorSchemePointsMulEquiv bY (Adele k F) (BialgHom.mapDomain pY.hom y)).toAdd))
    (V : Submodule ℂ (AdelicSchemePoints k F G → ℂ))
    (hVper : ∀ f ∈ V, ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (hVsmooth : ∀ f ∈ V, ∃ U : CompactOpenSubgroup (AdelicSchemePoints k F G),
      ∀ u ∈ U.toSubgroup, ∀ x, f (x*u) = f x)
    (hnz : ∃ f ∈ V, ∃ g, weightedMean (BialgHom.mapDomain (j ≫ jX).hom) χX f g ≠ 0) :
    ∃ f ∈ V, ∃ g, weightedMean (BialgHom.mapDomain (j ≫ jY).hom) χY f g ≠ 0 := by
  obtain ⟨f,hf,g,hg⟩ := hnz
  obtain ⟨U,hU⟩ := hVsmooth f hf
  exact ⟨f,hf,actualRootExchange_fixed_function k F bX bY hN hK hX hY j jX jY
    hXker hYker hXsq hYsq χX χY hrestr hχXc hχYc hχX hχY ψ hp hψc hψ β hβ
    hcomm f (hVper f hf) U hU ⟨g,hg⟩⟩

/-- The same nonvanishing statement stated directly as integrals on the
actual rational quotients. The chosen measures are not independent
mathematical assumptions: their existence and uniqueness is proved in
existsUnique_vectorExtension_adelicQuotientProbability. -/
theorem lemma8_1_quotient_integrals
    (hN : IsShortExact p i) (_hNsplit : SplitGaFiltered N) (hK : SplitGaFiltered K)
    (hX : IsShortExact pX iX) (hY : IsShortExact pY iY)
    (j : G ⟶ N) (jX : N ⟶ LX) (jY : N ⟶ LY)
    (_hjclosed : Function.Surjective j.hom)
    (_hjXclosed : Function.Surjective jX.hom)
    (_hjYclosed : Function.Surjective jY.hom)
    (hXker : jX ≫ iX = i) (hYker : jY ≫ iY = i)
    (_hXsq : p ≫ jX = vectorProductLeft F ≫ pX)
    (_hYsq : p ≫ jY = vectorProductRight F ≫ pY)
    (χX : AdelicSchemePoints k F LX →* ℂˣ) (χY : AdelicSchemePoints k F LY →* ℂˣ)
    (hrestr : χX.comp (BialgHom.mapDomain iX.hom) = χY.comp (BialgHom.mapDomain iY.hom))
    (hχXc : Continuous fun y : AdelicSchemePoints k F LX => (↑(χX y) : ℂ))
    (hχYc : Continuous fun y : AdelicSchemePoints k F LY => (↑(χY y) : ℂ))
    (hχX : RationalSubgroup k F LX ≤ χX.ker)
    (hχY : RationalSubgroup k F LY ≤ χY.ker)
    (ψ : AddChar (Adele k F) ℂ)
    (hp : ∀ c : F, ψ (algebraMap F (Adele k F) c) = 1)
    (hψc : Continuous ψ) (hψ : ψ ≠ 1)
    (β : (Fin m → F) →ₗ[F] (Fin r → F) →ₗ[F] F)
    (hβ : Function.Surjective β)
    (hcomm : ∀ x : AdelicSchemePoints k F LX, ∀ y : AdelicSchemePoints k F LY,
      ∀ n : AdelicSchemePoints k F K,
        BialgHom.mapDomain jX.hom x * BialgHom.mapDomain jY.hom y *
          (BialgHom.mapDomain jX.hom x)⁻¹ * (BialgHom.mapDomain jY.hom y)⁻¹ =
          BialgHom.mapDomain i.hom n →
        (↑(χY (BialgHom.mapDomain iY.hom n)) : ℂ) =
          ψ (pairingOnAdeles k F β
            (vectorSchemePointsMulEquiv bX (Adele k F) (BialgHom.mapDomain pX.hom x)).toAdd
            (vectorSchemePointsMulEquiv bY (Adele k F) (BialgHom.mapDomain pY.hom y)).toAdd))
    (V : Submodule ℂ (AdelicSchemePoints k F G → ℂ))
    (hVper : ∀ f ∈ V, ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (hVsmooth : ∀ f ∈ V, ∃ U : CompactOpenSubgroup (AdelicSchemePoints k F G),
      ∀ u ∈ U.toSubgroup, ∀ x, f (x*u) = f x)
    [MeasurableSpace (AdelicSchemePoints k F LX ⧸ RationalSubgroup k F LX)]
    [BorelSpace (AdelicSchemePoints k F LX ⧸ RationalSubgroup k F LX)]
    [MeasurableSpace (AdelicSchemePoints k F LY ⧸ RationalSubgroup k F LY)]
    [BorelSpace (AdelicSchemePoints k F LY ⧸ RationalSubgroup k F LY)]
    (νX : Measure (AdelicSchemePoints k F LX ⧸ RationalSubgroup k F LX))
    [IsProbabilityMeasure νX] [SMulInvariantMeasure (AdelicSchemePoints k F LX) _ νX]
    (νY : Measure (AdelicSchemePoints k F LY ⧸ RationalSubgroup k F LY))
    [IsProbabilityMeasure νY] [SMulInvariantMeasure (AdelicSchemePoints k F LY) _ νY]
    (hnz : ∃ f ∈ V, ∃ g, (∫ x,
      f (BialgHom.mapDomain (j ≫ jX).hom x.out⁻¹*g) * (↑(χX x.out) : ℂ) ∂νX) ≠ 0) :
    ∃ f ∈ V, ∃ g, (∫ y,
      f (BialgHom.mapDomain (j ≫ jY).hom y.out⁻¹*g) * (↑(χY y.out) : ℂ) ∂νY) ≠ 0 := by
  obtain ⟨f,hf,g,hg⟩ := hnz
  obtain ⟨U,hU⟩ := hVsmooth f hf
  have hcont : Continuous f := (isLocallyConstant_of_le_rightTranslationStabilizer U.isOpen
    (fun u hu => mem_rightTranslationStabilizer.2 (hU u hu))).continuous
  have hx : weightedMean (BialgHom.mapDomain (j ≫ jX).hom) χX f g ≠ 0 := by
    rw [weightedMean_eq_vectorExtension_quotientIntegral k F bX hX hK νX (j ≫ jX)
      χX hχXc hχX f hcont (hVper f hf)]
    exact hg
  obtain ⟨g',hg'⟩ := actualRootExchange_fixed_function k F bX bY hN hK hX hY j jX jY
    hXker hYker _hXsq _hYsq χX χY hrestr hχXc hχYc hχX hχY ψ hp hψc hψ β hβ
    hcomm f (hVper f hf) U hU ⟨g,hx⟩
  refine ⟨f,hf,g',?_⟩
  rwa [weightedMean_eq_vectorExtension_quotientIntegral k F bY hY hK νY (j ≫ jY)
    χY hχYc hχY f hcont (hVper f hf)] at hg'

end LiuV3

#print axioms LiuV3.vectorProduct_points_comm
#print axioms LiuV3.pairingOnAdeles_rational_left
#print axioms LiuV3.vectorQuotient_commutator_lifts
#print axioms LiuV3.actualRootExchange_fixed_function

#print axioms LiuV3.lemma8_1_preimage_diagram

#print axioms LiuV3.lemma8_1_quotient_integrals
