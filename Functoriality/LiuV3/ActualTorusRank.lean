/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1GeometryMaximal
import Functoriality.LiuV3.ActualTorusCharacters
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
import TauCeti.Algebra.MonoidAlgebra.KrullDimension

/-! The rank of the actual maximal torus of the central enlargement
is r+m, including in characteristics in which the central graph is
nonreduced. The restricted graph is finite, so the quotient of the
product torus is an isogeny and preserves Krull dimension. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
open scoped TensorProduct
universe u
noncomputable section
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k]
local notation "D" n => maximalTorusCoordinate (k := k) (r := n)

/-- The coordinate Krull dimension of a split torus equals its rank. -/
theorem splitTorusCoordinate_krullDim (n : ℕ) : ringKrullDim (D n) = n := by
  change ringKrullDim (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))) = _
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv k k (ULift.{u} (Fin n) →₀ ℤ)
  rw [← ringKrullDim_eq_of_ringEquiv e.toAlgEquiv.toRingEquiv,
    TauCeti.AddMonoidAlgebra.ringKrullDim_eq_finrank]
  simp [Module.finrank_finsupp_self]

variable (G : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k G]
variable {r m : ℕ} (U : SplitMaximalTorus k G r)
variable (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
variable (W : Multiplicative (ULift.{u} (Fin m) →₀ ℤ) →*
  Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
local notation "T" => D m
local notation "χ" => actualWeightGraph U hG.reductive W
local notation "J" => centralEnlargementAlgebra G T χ
local notation "S" => centralEnlargementTorusAlgebra G T χ U
local notation "pS" => centralEnlargementTorusProjection G T χ U
local notation "iS" => centralEnlargementTorusInclusion G T χ U

/-- The actual graph quotient of the original product torus has dimension r+m. -/
theorem actualEnlargementTorus_krullDim : ringKrullDim S = (r + m : ℕ) := by
  have hex := centralEnlargementTorus_exact G T χ U
    (actualCenterTorusRestriction U hG.reductive) (actualCenterTorusRestriction_comp U hG.reductive)
  have hisog := hex.isIsogeny_iff_moduleFinite.mpr hG.moduleFinite_centerCoordinate
  have : IsNoetherianRing (D r) := Algebra.FiniteType.isNoetherianRing k _
  calc
    ringKrullDim S = ringKrullDim (productAlgebra (D r) T) := hisog.ringKrullDim_eq.symm
    _ = ringKrullDim (D r) + ringKrullDim T :=
      TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType
        (k := k) (D r) T
    _ = (r + m : ℕ) := by rw [splitTorusCoordinate_krullDim r,splitTorusCoordinate_krullDim m]; norm_cast

/-- Any parametrization of the actual torus image as a split maximal
torus has the specified rank. -/
theorem actualEnlargementTorus_rank {n : ℕ} :
    letI : Algebra.FiniteType k J := centralEnlargement_finiteType G T χ
    ∀ (V : SplitMaximalTorus k J n),
      V.definingIdeal = centralEnlargementTorusIdeal G T χ U → n = r + m := by
  letI : Algebra.FiniteType k J := centralEnlargement_finiteType G T χ
  intro V hV
  let eS := CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso (iS)
    (centralEnlargementTorusInclusion_surjective G T χ U)
  let eV := CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso V.coordinateMap V.surjective
  have hS : ringKrullDim (_root_.CommHopfAlgCat.quotient J
      (centralEnlargementTorusIdeal G T χ U)) = (r + m : ℕ) :=
    (ringKrullDim_eq_of_ringEquiv (_root_.CommHopfAlgCat.ofIso eS).toAlgEquiv.toRingEquiv).trans
      (actualEnlargementTorus_krullDim G U hG W)
  have hN : ringKrullDim (_root_.CommHopfAlgCat.quotient J V.definingIdeal) = n :=
    (ringKrullDim_eq_of_ringEquiv (_root_.CommHopfAlgCat.ofIso eV).toAlgEquiv.toRingEquiv).trans
      (splitTorusCoordinate_krullDim n)
  rw [hV] at hN
  exact_mod_cast hN.symm.trans hS

/-- The selected-weight construction has its actual split maximal
torus of rank r+m, with the original defining ideal. -/
theorem actualEnlargement_splitMaximalTorus_rank
    (hgen : Function.Surjective ((QuotientGroup.mk' (actualRootLattice U)).comp W)) :
    letI : Algebra.FiniteType k J := centralEnlargement_finiteType G T χ
    ∃ V : SplitMaximalTorus k J (r + m),
      V.definingIdeal = centralEnlargementTorusIdeal G T χ U := by
  letI : Algebra.FiniteType k J := centralEnlargement_finiteType G T χ
  have hχ : Function.Surjective (χ).hom :=
    selectedWeightGraph_surjective _ _ _ hgen
  have hT : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k T) :=
    (splitTorusCommHopfAlgProperty_iff k _).mpr ⟨m,⟨Iso.refl _⟩⟩
  obtain ⟨n,V,hV⟩ := centralEnlargementTorus_splitMaximal G T χ U hχ hG.reductive hT
  have hn := actualEnlargementTorus_rank G U hG W V hV
  subst n
  exact ⟨V,hV⟩

end
end LiuV3

#print axioms LiuV3.splitTorusCoordinate_krullDim
#print axioms LiuV3.actualEnlargementTorus_krullDim
#print axioms LiuV3.actualEnlargementTorus_rank
#print axioms LiuV3.actualEnlargement_splitMaximalTorus_rank
