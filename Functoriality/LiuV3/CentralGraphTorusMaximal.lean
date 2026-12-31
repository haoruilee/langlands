/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphTorusExact
import Functoriality.LiuV3.CentralGraphCenter
import Functoriality.Ported.TauCeti.ReductiveTorusCentralizer
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality

/-! The actual split torus image in the central enlargement is
self-centralizing. The proof uses universally centralizing points,
the closed embedding of G, and the arbitrary-characteristic
centralizer theorem for its original split maximal torus. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat TauCeti.AffineGroup.Product WithConv
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k]
variable (G T : _root_.CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k G] [Algebra.FiniteType k T] [Coalgebra.IsCocomm k T]
variable (χ : T ⟶ centerAlgebra G)
variable {r : ℕ} (U : SplitMaximalTorus k G r)
local notation "J" => centralEnlargementAlgebra G T χ
local notation "π" => centralEnlargementProjection G T χ
local notation "jG" => centralEnlargementLeft G T χ
local notation "jT" => centralEnlargementRight G T χ
local notation "D" => maximalTorusCoordinate (k := k) (r := r)
local notation "P" => productAlgebra D T
local notation "S" => centralEnlargementTorusAlgebra G T χ U
local notation "iS" => centralEnlargementTorusInclusion G T χ U
local notation "pS" => centralEnlargementTorusProjection G T χ U
local notation "uP" => productTorusCoordinateMap G T U
variable {A : Type u} [CommRing A] [Algebra k A]

/-- Product torus points map into the product group componentwise. -/
theorem productTorusCoordinateMap_points (y : WithConv (P →ₐ[k] A)) :
    pointsMulEquiv (BialgHom.mapDomain (uP).hom y) =
      (BialgHom.mapDomain U.coordinateMap.hom (pointsMulEquiv y).1,(pointsMulEquiv y).2) := by
  rw [pointsMulEquiv_apply,pointsMulEquiv_apply]
  apply Prod.ext
  · simp only [Prod.fst,productTorusCoordinateMap,_root_.CommHopfAlgCat.hom_ofHom,
      ← MonoidHom.comp_apply,← BialgHom.mapDomain_comp,TauCeti.Bialgebra.TensorProduct.map_comp_includeLeft]
  · simp only [Prod.snd,productTorusCoordinateMap,_root_.CommHopfAlgCat.hom_ofHom,
      ← MonoidHom.comp_apply,← BialgHom.mapDomain_comp,TauCeti.Bialgebra.TensorProduct.map_comp_includeRight,
      BialgHom.comp_id]

/-- The images of a point of the original maximal torus via G and
via the image torus of J coincide. -/
theorem originalTorusPoint_image (v : WithConv (D →ₐ[k] A)) :
    ∃ s : WithConv (S →ₐ[k] A), BialgHom.mapDomain (iS).hom s =
      BialgHom.mapDomain (jG).hom (BialgHom.mapDomain U.coordinateMap.hom v) := by
  let e := pointsMulEquiv (R := k) (H₁ := D) (H₂ := T) (A := A)
  let y := e.symm (v,1)
  refine ⟨BialgHom.mapDomain (pS).hom y,?_⟩
  have hcomp : iS ≫ pS = π ≫ uP := centralEnlargementTorus_factor G T χ U
  rw [← MonoidHom.comp_apply,← BialgHom.mapDomain_comp,← _root_.CommHopfAlgCat.hom_comp,hcomp,
    _root_.CommHopfAlgCat.hom_comp,BialgHom.mapDomain_comp,MonoidHom.comp_apply]
  rw [centralEnlargement_point_decomposition G T χ,productTorusCoordinateMap_points G T U]
  change BialgHom.mapDomain (jG).hom (BialgHom.mapDomain U.coordinateMap.hom (e y).1) *
    BialgHom.mapDomain (jT).hom (e y).2 = _
  rw [show e y = (v,1) from e.apply_symm_apply _,map_one,mul_one]

/-- The inverse image in G × T of the centralizer of the image
torus lies in the product torus: commute with the original torus,
cancel the central factor, then use the centralizer theorem in G. -/
theorem centralizerImage_point_in_productTorus
    (hG : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (hχ : Function.Surjective χ.hom)
    (x : WithConv (productAlgebra G T →ₐ[k] A))
    (hx : BialgHom.mapDomain (π).hom x ∈
      BialgHom.centralizerPointsSubgroup (iS).hom (CommAlgCat.of k A)) :
    ∃ y : WithConv (P →ₐ[k] A), BialgHom.mapDomain (uP).hom y = x := by
  let g := (pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) x).1
  let t := (pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) x).2
  have hg : g ∈ BialgHom.centralizerPointsSubgroup U.coordinateMap.hom (CommAlgCat.of k A) := by
    apply (BialgHom.mem_centralizerPointsSubgroup_iff _ _ _).mpr
    intro B _ _ φ v
    have h := (BialgHom.mem_centralizerPointsSubgroup_iff _ _ _).mp hx
    obtain ⟨s,hs⟩ := originalTorusPoint_image G T χ U v
    have hc := h φ s
    rw [hs,centralEnlargement_point_decomposition G T χ,map_mul,
      ← BialgHom.mapDomain_mapValue_apply,← BialgHom.mapDomain_mapValue_apply] at hc
    let L := BialgHom.mapDomain (A := B) (jG).hom
    let R := BialgHom.mapDomain (A := B) (jT).hom
    let a := L (AlgHom.mapValue φ g)
    let b := L (BialgHom.mapDomain U.coordinateMap.hom v)
    let c := R (AlgHom.mapValue φ t)
    change Commute (a*c) b at hc
    have ht : Commute c b :=
      (centralEnlargementRight_central G T χ (AlgHom.mapValue φ t)).commute _
    apply Commute.of_map (BialgHom.mapDomain_injective_of_surjective (jG).hom
      (centralEnlargementLeft_surjective G T χ hχ))
    change a*b = b*a
    apply mul_right_cancel (b := c)
    calc
      a*b*c = a*(b*c) := mul_assoc _ _ _
      _ = a*(c*b) := congrArg (a * ·) ht.eq.symm
      _ = (a*c)*b := (mul_assoc _ _ _).symm
      _ = b*(a*c) := hc.eq
      _ = b*a*c := (mul_assoc _ _ _).symm
  rw [BialgHom.centralizerPointsSubgroup,
    Functoriality.centralizerHopfIdeal_coordinateMap_eq_definingIdeal U hG,
    U.definingIdeal_eq_kerOfSurjective,
    HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range] at hg
  obtain ⟨v,hv⟩ := hg
  let e := pointsMulEquiv (R := k) (H₁ := D) (H₂ := T) (A := A)
  let e' := pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) (A := A)
  let y := e.symm (v,t)
  refine ⟨y,e'.injective ?_⟩
  rw [productTorusCoordinateMap_points G T U]
  change (BialgHom.mapDomain U.coordinateMap.hom (e y).1,(e y).2) = e' x
  rw [show e y = (v,t) from e.apply_symm_apply _,Prod.fst,Prod.snd,hv]

/-- Scheme-theoretic self-centralizing property of the actual split
torus image. Faithfully flat contraction makes the equality an
identity of Hopf ideals on J, including infinitesimal structure. -/
theorem centralEnlargementTorus_selfCentralizing
    (hG : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (hχ : Function.Surjective χ.hom)
    (hT : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k T)) :
    BialgHom.centralizerHopfIdeal (iS).hom =
      HopfIdeal.kerOfSurjective (iS).hom (centralEnlargementTorusInclusion_surjective G T χ U) := by
  let I := HopfIdeal.kerOfSurjective (iS).hom (centralEnlargementTorusInclusion_surjective G T χ U)
  let C := BialgHom.centralizerHopfIdeal (iS).hom
  change C = I
  letI := centralEnlargementTorus_finiteType G T χ U
  letI : Coalgebra.IsCocomm k S :=
    ((centralEnlargementTorus_split G T χ U hT).torus k _).isCocomm k _
  apply le_antisymm
  · exact BialgHom.centralizerHopfIdeal_le_kerOfSurjective (iS).hom
      (centralEnlargementTorusInclusion_surjective G T χ U)
  · apply (HopfIdeal.map_le_map_iff_of_faithfullyFlat (π).hom
      (centralEnlargement_exact G T χ).faithfullyFlat).mp
    apply (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le _ _).mpr
    intro B x hx
    have hx' := (mem_quotientPointsSubgroup_map_iff π C B x).mp hx
    change BialgHom.mapDomain (π).hom x ∈ BialgHom.centralizerPointsSubgroup (iS).hom B at hx'
    obtain ⟨y,hy⟩ := centralizerImage_point_in_productTorus G T χ U hG hχ x hx'
    apply (mem_quotientPointsSubgroup_map_iff π I B x).mpr
    change BialgHom.mapDomain (π).hom x ∈ quotientPointsSubgroup J I B
    rw [show I = HopfIdeal.kerOfSurjective (iS).hom
      (centralEnlargementTorusInclusion_surjective G T χ U) from rfl,
      HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range]
    refine ⟨BialgHom.mapDomain (pS).hom y,?_⟩
    have hcomp : iS ≫ pS = π ≫ uP := centralEnlargementTorus_factor G T χ U
    rw [← MonoidHom.comp_apply,← BialgHom.mapDomain_comp,← _root_.CommHopfAlgCat.hom_comp,hcomp,
      _root_.CommHopfAlgCat.hom_comp,BialgHom.mapDomain_comp,MonoidHom.comp_apply,hy]

end
end LiuV3

#print axioms LiuV3.productTorusCoordinateMap_points
#print axioms LiuV3.originalTorusPoint_image
#print axioms LiuV3.centralizerImage_point_in_productTorus
#print axioms LiuV3.centralEnlargementTorus_selfCentralizing
