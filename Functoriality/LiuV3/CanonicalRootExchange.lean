/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.ActualRootExchange
import Functoriality.LiuV3.CanonicalPreimage
set_option maxHeartbeats 1500000

/-! Liu v3 Lemma 8.1: the preimages are constructed from the original
single quotient morphism, not independently supplied as exact diagrams. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality Topology MeasureTheory
open scoped TauCeti.PointTopology RestrictedProduct PlaceCompletionExtension TensorProduct
variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {MX MY : Type} [AddCommGroup MX] [Module F MX] [AddCommGroup MY] [Module F MY]
  {m r : ℕ} (bX : Module.Basis (Fin m) F MX) (bY : Module.Basis (Fin r) F MY)

theorem vectorProductLeft_surjective :
    Function.Surjective (vectorProductLeft F (MX := MX) (MY := MY)).hom := by
  intro x
  refine ⟨x ⊗ₜ[F] (1 : SymmetricAlgebra F MY), ?_⟩
  change Bialgebra.TensorProduct.projectLeft (R := F) (x ⊗ₜ[F] (1 : SymmetricAlgebra F MY)) = x
  simp

theorem vectorProductRight_surjective :
    Function.Surjective (vectorProductRight F (MX := MX) (MY := MY)).hom := by
  intro y
  refine ⟨(1 : SymmetricAlgebra F MX) ⊗ₜ[F] y, ?_⟩
  change Bialgebra.TensorProduct.projectRight (R := F) ((1 : SymmetricAlgebra F MX) ⊗ₜ[F] y) = y
  simp

variable {G N K : _root_.CommHopfAlgCat.{0} F}
  [Algebra.FiniteType F G] [Algebra.FiniteType F N] [Algebra.FiniteType F K]
variable {p : vectorProduct F (MX := MX) (MY := MY) ⟶ N} {i : N ⟶ K}

local notation "LX" => preimageAlgebra p (vectorProductLeft F) (vectorProductLeft_surjective F)
local notation "LY" => preimageAlgebra p (vectorProductRight F) (vectorProductRight_surjective F)
local notation "jX" => preimageInclusion p (vectorProductLeft F) (vectorProductLeft_surjective F)
local notation "jY" => preimageInclusion p (vectorProductRight F) (vectorProductRight_surjective F)
local notation "pX" => preimageProjection p (vectorProductLeft F) (vectorProductLeft_surjective F)
local notation "pY" => preimageProjection p (vectorProductRight F) (vectorProductRight_surjective F)

-- The coordinate algebras are finite type because they are quotients of N.
local instance : Algebra.FiniteType F LX := preimage_finiteType (p := p) _ _
local instance : Algebra.FiniteType F LY := preimage_finiteType (p := p) _ _

theorem lemma8_1_canonical_preimages
    (hN : IsShortExact p i) (hNsplit : SplitGaFiltered N) (hK : SplitGaFiltered K)
    (j : G ⟶ N) (hjclosed : Function.Surjective j.hom)
    (χX : AdelicSchemePoints k F LX →* ℂˣ) (χY : AdelicSchemePoints k F LY →* ℂˣ)
    (hrestr : χX.comp (BialgHom.mapDomain (preimageKernel (vectorProductLeft F) (vectorProductLeft_surjective F) hN).hom) = χY.comp (BialgHom.mapDomain (preimageKernel (vectorProductRight F) (vectorProductRight_surjective F) hN).hom))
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
        BialgHom.mapDomain (jX).hom x * BialgHom.mapDomain (jY).hom y *
          (BialgHom.mapDomain (jX).hom x)⁻¹ * (BialgHom.mapDomain (jY).hom y)⁻¹ =
          BialgHom.mapDomain i.hom n →
        (↑(χY (BialgHom.mapDomain (preimageKernel (vectorProductRight F) (vectorProductRight_surjective F) hN).hom n)) : ℂ) =
          ψ (pairingOnAdeles k F β
            (vectorSchemePointsMulEquiv bX (Adele k F) (BialgHom.mapDomain (pX).hom x)).toAdd
            (vectorSchemePointsMulEquiv bY (Adele k F) (BialgHom.mapDomain (pY).hom y)).toAdd))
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
  exact lemma8_1_quotient_integrals k F bX bY hN hNsplit hK
    (preimage_exact (vectorProductLeft F) (vectorProductLeft_surjective F) hN)
    (preimage_exact (vectorProductRight F) (vectorProductRight_surjective F) hN)
    j jX jY hjclosed
    (preimageInclusion_surjective p (vectorProductLeft F) (vectorProductLeft_surjective F))
    (preimageInclusion_surjective p (vectorProductRight F) (vectorProductRight_surjective F))
    (preimageKernel_square (vectorProductLeft F) (vectorProductLeft_surjective F) hN)
    (preimageKernel_square (vectorProductRight F) (vectorProductRight_surjective F) hN)
    (preimageProjection_square p (vectorProductLeft F) (vectorProductLeft_surjective F))
    (preimageProjection_square p (vectorProductRight F) (vectorProductRight_surjective F))
    χX χY hrestr hχXc hχYc hχX hχY ψ hp hψc hψ β hβ hcomm V hVper hVsmooth νX νY hnz

end LiuV3

#print axioms LiuV3.vectorProductLeft_surjective
#print axioms LiuV3.vectorProductRight_surjective
#print axioms LiuV3.lemma8_1_canonical_preimages
