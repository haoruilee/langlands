/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphTorus
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! The actual quotient of the product of the chosen tori by the
scheme-theoretic graph. The exact sequence is obtained by restriction
of the original graph quotient, not assumed as a separate hypothesis. -/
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
local notation "D" => maximalTorusCoordinate (k := k) (r := r)
local notation "J" => centralEnlargementAlgebra G T χ
local notation "π" => centralEnlargementProjection G T χ

/-- The coordinate map of the closed product torus in G × T. -/
def productTorusCoordinateMap : productAlgebra G T ⟶ productAlgebra D T :=
  _root_.CommHopfAlgCat.ofHom
    (Bialgebra.TensorProduct.map U.coordinateMap.hom (BialgHom.id k T))

theorem productTorusCoordinateMap_surjective :
    Function.Surjective (productTorusCoordinateMap G T U).hom := by
  change Function.Surjective (Bialgebra.TensorProduct.map U.coordinateMap.hom (BialgHom.id k T))
  rw [← BialgHom.coe_toAlgHom,Bialgebra.TensorProduct.map_toAlgHom,BialgHom.id_toAlgHom]
  exact Algebra.TensorProduct.map_surjective _ _ U.surjective Function.surjective_id


/-- The same graph, as a closed subgroup of the product of tori.
The first arrow is restriction from the chosen maximal torus to the
scheme center (constructed canonically below). -/
def restrictedCentralGraphMap (zD : D ⟶ centerAlgebra G) : productAlgebra D T ⟶ centerAlgebra G :=
  _root_.CommHopfAlgCat.tensorProductDesc zD χ

/-- Restricting to the product torus and then to the graph agrees
with restriction to the original graph. -/
theorem restrictedCentralGraphMap_comp (zD : D ⟶ centerAlgebra G)
    (hzD : U.coordinateMap ≫ zD = _root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)) :
    productTorusCoordinateMap G T U ≫ restrictedCentralGraphMap G T χ zD =
      centralGraphMap G T χ := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro x y
  change (restrictedCentralGraphMap G T χ zD).hom
    (U.coordinateMap.hom x ⊗ₜ[k] y) = (centralGraphMap G T χ).hom (x ⊗ₜ[k] y)
  rw [restrictedCentralGraphMap,centralGraphMap,
    _root_.CommHopfAlgCat.tensorProductDesc_apply_tmul,
    _root_.CommHopfAlgCat.tensorProductDesc_apply_tmul]
  have h := congrArg (fun f : G ⟶ centerAlgebra G => f.hom x) hzD
  exact congrArg (fun a => a * χ.hom y) h

theorem restrictedCentralGraphMap_surjective (zD : D ⟶ centerAlgebra G)
    (hzD : U.coordinateMap ≫ zD = _root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)) :
    Function.Surjective (restrictedCentralGraphMap G T χ zD).hom := by
  intro x
  obtain ⟨y,hy⟩ := centralGraphMap_surjective G T χ x
  exact ⟨(productTorusCoordinateMap G T U).hom y,
    (congrArg (fun f : productAlgebra G T ⟶ centerAlgebra G => f.hom y)
      (restrictedCentralGraphMap_comp G T χ U zD hzD)).trans hy⟩

/-- Under the closed torus inclusion, the original graph ideal
restricts to the graph ideal of the torus. -/
theorem restrictedCentralGraphIdeal (zD : D ⟶ centerAlgebra G)
    (hzD : U.coordinateMap ≫ zD = _root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)) :
    (centralGraphIdeal G T χ).map (productTorusCoordinateMap G T U).hom =
      HopfIdeal.kerOfSurjective (restrictedCentralGraphMap G T χ zD).hom
        (restrictedCentralGraphMap_surjective G T χ U zD hzD) := by
  have h (a : productAlgebra G T) :
      (restrictedCentralGraphMap G T χ zD).hom ((productTorusCoordinateMap G T U).hom a) =
        (centralGraphMap G T χ).hom a :=
    congrArg (fun f : productAlgebra G T ⟶ centerAlgebra G => f.hom a)
      (restrictedCentralGraphMap_comp G T χ U zD hzD)
  apply le_antisymm
  · apply HopfIdeal.map_le_iff.mpr
    intro a ha
    apply (HopfIdeal.mem_kerOfSurjective _ _).mpr
    rw [h]
    exact (HopfIdeal.mem_kerOfSurjective _ _).mp ha
  · intro b hb
    obtain ⟨a,rfl⟩ := productTorusCoordinateMap_surjective G T U b
    apply HopfIdeal.mem_map_of_mem
    apply (HopfIdeal.mem_kerOfSurjective _ _).mpr
    rw [← h]
    exact (HopfIdeal.mem_kerOfSurjective _ _).mp hb

/-- The actual closed split torus image is the quotient of the
product of tori by the restricted graph, in the exact sequence of
affine group schemes. -/
theorem centralEnlargementTorus_exact (zD : D ⟶ centerAlgebra G)
    (hzD : U.coordinateMap ≫ zD = _root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)) :
    IsShortExact (centralEnlargementTorusProjection G T χ U)
      (restrictedCentralGraphMap G T χ zD) := by
  have h := centralEnlargement_exact G T χ
  have hp : kernelHopfIdeal (centralEnlargementTorusProjection G T χ U) =
      (centralGraphIdeal G T χ).map (productTorusCoordinateMap G T U).hom := by
    rw [← kernelHopfIdeal_comp_of_surjective (centralEnlargementTorusInclusion G T χ U)
      (centralEnlargementTorusInclusion_surjective G T χ U),
      centralEnlargementTorus_factor]
    change kernelHopfIdeal (π ≫ productTorusCoordinateMap G T U) = _
    rw [kernelHopfIdeal_comp,← h.kerOfSurjective_eq_kernelHopfIdeal] <;> rfl
  refine ⟨centralEnlargementTorusProjection_faithfullyFlat G T χ U,
    restrictedCentralGraphMap_surjective G T χ U zD hzD,?_⟩
  rw [hp,restrictedCentralGraphIdeal G T χ U zD hzD,HopfIdeal.kerOfSurjective_toIdeal] <;> rfl

end
end LiuV3

#print axioms LiuV3.productTorusCoordinateMap_surjective
#print axioms LiuV3.restrictedCentralGraphMap_comp
#print axioms LiuV3.restrictedCentralGraphMap_surjective
#print axioms LiuV3.restrictedCentralGraphIdeal
#print axioms LiuV3.centralEnlargementTorus_exact
