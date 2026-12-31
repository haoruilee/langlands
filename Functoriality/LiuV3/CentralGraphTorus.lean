/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphQuotient
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Torus.Product
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Basic

/-! The image of the product of the chosen maximal torus of G with the
supplementary split torus is an actual closed split torus of J, the torus T_J of
Liu v3 Lemma 11.1. Its maximality (of rank r + m) is `Lemma11_1Part1.split`
(`Lemma11_1Geometry.lean`, `Lemma11_1Rank.lean`) and its character lattice is
`actualEnlargementTorusCharacterIso` (`ActualTorusCharacters.lean`). -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k]
variable (G T : _root_.CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k G] [Algebra.FiniteType k T] [Coalgebra.IsCocomm k T]
variable (χ : T ⟶ centerAlgebra G)
variable {r : ℕ} (U : SplitMaximalTorus k G r)
local notation "J" => centralEnlargementAlgebra G T χ

/-- Coordinate algebra of the actual split torus of G, in the chosen
coordinates. -/
abbrev maximalTorusCoordinate :=
  (DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj

/-- Coordinate map induced by T_G × T → G × T → J. -/
def centralEnlargementTorusRestriction :
    J ⟶ productAlgebra (maximalTorusCoordinate (k := k) (r := r)) T :=
  centralEnlargementProjection G T χ ≫
    _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map U.coordinateMap.hom (BialgHom.id k T))

/-- The scheme-theoretic image in J of the actual product of tori. -/
def centralEnlargementTorusAlgebra : _root_.CommHopfAlgCat.{u} k :=
  image (centralEnlargementTorusRestriction G T χ U)

def centralEnlargementTorusInclusion : J ⟶ centralEnlargementTorusAlgebra G T χ U :=
  mkImage (centralEnlargementTorusRestriction G T χ U)

def centralEnlargementTorusProjection : centralEnlargementTorusAlgebra G T χ U ⟶
    productAlgebra (maximalTorusCoordinate (k := k) (r := r)) T :=
  imageι (centralEnlargementTorusRestriction G T χ U)

theorem centralEnlargementTorusInclusion_surjective :
    Function.Surjective (centralEnlargementTorusInclusion G T χ U).hom :=
  mkImage_surjective _

theorem centralEnlargementTorusProjection_faithfullyFlat :
    (centralEnlargementTorusProjection G T χ U).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  (centralEnlargementTorusProjection G T χ U).faithfullyFlat_of_injective (imageι_injective _)

theorem centralEnlargementTorus_factor :
    centralEnlargementTorusInclusion G T χ U ≫ centralEnlargementTorusProjection G T χ U =
      centralEnlargementTorusRestriction G T χ U :=
  mkImage_comp_imageι _

theorem centralEnlargementTorus_finiteType :
    Algebra.FiniteType k (centralEnlargementTorusAlgebra G T χ U) := by
  letI : Algebra.FiniteType k J := centralEnlargement_finiteType G T χ
  exact Algebra.FiniteType.of_surjective (centralEnlargementTorusInclusion G T χ U).hom.toAlgHom
    (centralEnlargementTorusInclusion_surjective G T χ U)

/-- The quotient of the actual product of split tori is again split.
The image is a torus and its coordinate algebra is spanned by group-like
elements, by its actual injective map to the split product torus. -/
theorem centralEnlargementTorus_split
    (hT : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k T)) :
    letI := centralEnlargementTorus_finiteType G T χ U
    splitTorusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.of k (centralEnlargementTorusAlgebra G T χ U)) := by
  letI := centralEnlargementTorus_finiteType G T χ U
  let Q := FiniteTypeCommHopfAlgCat.of k (centralEnlargementTorusAlgebra G T χ U)
  let D := DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin r)))
  let P := FiniteTypeCommHopfAlgCat.tensorProduct D (FiniteTypeCommHopfAlgCat.of k T)
  have hD : splitTorusCommHopfAlgProperty k D := by
    rw [splitTorusCommHopfAlgProperty_iff]
    exact ⟨r,⟨Iso.refl _⟩⟩
  have hP : splitTorusCommHopfAlgProperty k P :=
    splitTorusCommHopfAlgProperty.tensorProduct k D _ hD hT
  let f : Q ⟶ P := ObjectProperty.homMk (centralEnlargementTorusProjection G T χ U)
  have hf : Function.Injective (FiniteTypeCommHopfAlgCat.toBialgHom f) :=
    (centralEnlargementTorusProjection_faithfullyFlat G T χ U).injective
  have hQ : torusCommHopfAlgProperty k Q := (hP.torus k P).of_injective f hf
  have hspan := DiagonalizableGroup.groupLikeSpannedProperty.of_injective k Q P f hf
    (hP.groupLikeSpanned k P)
  letI : IsReduced Q := (hQ.geometricallyReduced k Q).isReduced
  letI : ConnectedSpace (PrimeSpectrum Q) := (hQ.geometricallyConnected k Q).connectedSpace
  exact splitTorusCommHopfAlgProperty.of_groupLikeSetSpan_eq_top Q
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff k Q).mp hspan)

end
end LiuV3

#print axioms LiuV3.centralEnlargementTorusInclusion_surjective
#print axioms LiuV3.centralEnlargementTorusProjection_faithfullyFlat
#print axioms LiuV3.centralEnlargementTorus_factor
#print axioms LiuV3.centralEnlargementTorus_finiteType
#print axioms LiuV3.centralEnlargementTorus_split
