/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.Algebra.AlgebraicGroup.Center.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Product
import TauCeti.Algebra.AlgebraicGroup.Product.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product

/-!
# The actual affine-group quotient underlying Liu v3, equation (11.1)

We construct the graph of a homomorphism from the scheme-theoretic
center of G into a commutative affine group T, rather than a graph of
abstract groups of field-valued points. Take that homomorphism to be the
inverse of the selected fundamental-weight restrictions in (11.1).
The quotient is represented by the normal coinvariant Hopf algebra.
The result includes nonreduced centers in positive characteristic.

This isolates the quotient-construction step. Connecting the particular
fundamental weights to this map, and proving the derived group, center,
pinning, cocharacter and dual-group conclusions, remain separate tasks.
-/

namespace LiuV3

open CategoryTheory TauCeti TensorProduct WithConv
open scoped TensorProduct

universe u

noncomputable section

variable {k : Type u} [Field k]
variable (G T : _root_.CommHopfAlgCat.{u} k)

abbrev centerAlgebra := TauCeti.CommHopfAlgCat.centerCoordinateHopfAlgebra G

/-- Coordinate ring of the product G × T. -/
abbrev productAlgebra := _root_.CommHopfAlgCat.of k (G ⊗[k] T)

variable (χ : T ⟶ centerAlgebra G)

/-- Pullback along the graph z ↦ (z, χ(z)), where χ is written
contravariantly as a map of coordinate Hopf algebras. -/
def centralGraphMap : productAlgebra G T ⟶ centerAlgebra G :=
  _root_.CommHopfAlgCat.tensorProductDesc
    (_root_.CommHopfAlgCat.mkQuotient G (TauCeti.CommHopfAlgCat.centerDefiningIdeal G)) χ

theorem centralGraphMap_surjective :
    Function.Surjective (centralGraphMap G T χ).hom := by
  intro z
  obtain ⟨x, hx⟩ := _root_.CommHopfAlgCat.mkQuotient_surjective G
    (TauCeti.CommHopfAlgCat.centerDefiningIdeal G) z
  refine ⟨x ⊗ₜ[k] (1 : T), ?_⟩
  unfold centralGraphMap
  rw [_root_.CommHopfAlgCat.tensorProductDesc_apply_tmul, map_one, mul_one, hx]

/-- The graph is a *closed subgroup scheme*, not merely a point subgroup. -/
def centralGraphIdeal : HopfIdeal k (productAlgebra G T) :=
  HopfIdeal.kerOfSurjective (centralGraphMap G T χ).hom
    (centralGraphMap_surjective G T χ)

variable [Coalgebra.IsCocomm k T]

/-- The graph is central as a group scheme: universal centrality holds
over every commutative value algebra. -/
theorem centralGraphIdeal_isCentral :
    (centralGraphIdeal G T χ).IsCentral := by
  rw [TauCeti.CommHopfAlgCat.isCentral_iff_forall_isCentralPoint]
  intro A g hg
  apply TauCeti.HopfAlgebra.isCentralPoint_tensorProduct_iff.mpr
  constructor
  · apply (TauCeti.CommHopfAlgCat.mem_centerPointsSubgroup_iff G A _).mp
    apply (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff G
      (TauCeti.CommHopfAlgCat.centerDefiningIdeal G) A _).mpr
    intro x hx
    have hzero : (_root_.CommHopfAlgCat.mkQuotient G
      (TauCeti.CommHopfAlgCat.centerDefiningIdeal G)).hom x = 0 :=
      (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff G _ x).mpr hx
    have hmem : x ⊗ₜ[k] (1 : T) ∈ centralGraphIdeal G T χ := by
      apply (HopfIdeal.mem_kerOfSurjective _ _).mpr
      unfold centralGraphMap
      rw [_root_.CommHopfAlgCat.tensorProductDesc_apply_tmul, hzero, zero_mul]
    have hgzero := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff
      (productAlgebra G T) (centralGraphIdeal G T χ) A g).mp hg _ hmem
    simpa [BialgHom.mapDomain_apply, TauCeti.Bialgebra.TensorProduct.includeLeft_apply] using hgzero
  · exact TauCeti.HopfAlgebra.isCentralPoint_of_isCocomm _

/-- The coordinate algebra of (G × T)/graph, using normal coinvariants. -/
def centralEnlargementAlgebra : _root_.CommHopfAlgCat.{u} k :=
  TauCeti.CommHopfAlgCat.coinvariants (centralGraphIdeal_isCentral G T χ).isNormal

/-- The actual quotient projection, contravariantly. -/
def centralEnlargementProjection : centralEnlargementAlgebra G T χ ⟶ productAlgebra G T :=
  TauCeti.CommHopfAlgCat.coinvariantsι (centralGraphIdeal_isCentral G T χ).isNormal

/-- The graph is exactly the scheme-theoretic kernel of the faithfully
flat quotient map. This is an exact sequence of affine group schemes. -/
theorem centralEnlargement_exact :
    TauCeti.CommHopfAlgCat.IsShortExact
      (centralEnlargementProjection G T χ) (centralGraphMap G T χ) := by
  let h := (centralGraphIdeal_isCentral G T χ).isNormal
  refine ⟨TauCeti.CommHopfAlgCat.faithfullyFlat_coinvariantsι h,
    centralGraphMap_surjective G T χ, ?_⟩
  calc
    _ = (centralGraphIdeal G T χ).toIdeal := (HopfIdeal.kerOfSurjective_toIdeal _ _).symm
    _ = (TauCeti.CommHopfAlgCat.kernelHopfIdeal (TauCeti.CommHopfAlgCat.coinvariantsι h)).toIdeal :=
      congrArg HopfIdeal.toIdeal (TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι h).symm

/-- The quotient is finite type when the two original factors are. -/
theorem centralEnlargement_finiteType [Algebra.FiniteType k G] [Algebra.FiniteType k T] :
    Algebra.FiniteType k (centralEnlargementAlgebra G T χ) := by
  letI : Algebra.FiniteType k (productAlgebra G T) :=
    TauCeti.FiniteTypeCommHopfAlgCat.tensorProduct_finiteType G T
  exact (centralGraphIdeal_isCentral G T χ).isNormal.finiteType_coinvariants

end
end LiuV3

#print axioms LiuV3.centralGraphMap_surjective
#print axioms LiuV3.centralGraphIdeal_isCentral
#print axioms LiuV3.centralEnlargement_exact
#print axioms LiuV3.centralEnlargement_finiteType
