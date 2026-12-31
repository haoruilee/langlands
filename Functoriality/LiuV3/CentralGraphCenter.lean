/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphEmbeddings
import TauCeti.Algebra.AlgebraicGroup.Center.Functoriality
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Map

/-! The center of the enlargement of Liu v3 Lemma 11.1(1) is the actual
supplementary torus, as a group scheme. The calculation uses all
algebra-valued points. Faithfully flat contraction of Hopf ideals
descends the calculation through the graph quotient. -/

namespace LiuV3
open CategoryTheory TauCeti WithConv
open TauCeti.CommHopfAlgCat TauCeti.AffineGroup.Product
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k]
variable (G T : _root_.CommHopfAlgCat.{u} k) [Coalgebra.IsCocomm k T]
variable (χ : T ⟶ centerAlgebra G)
local notation "J" => centralEnlargementAlgebra G T χ
local notation "π" => centralEnlargementProjection G T χ
local notation "jG" => centralEnlargementLeft G T χ
local notation "jT" => centralEnlargementRight G T χ
variable {A : Type u} [CommRing A] [Algebra k A]

/-- A point of the direct product, followed by its graph quotient,
is the product of the two indicated image points. -/
theorem centralEnlargement_point_decomposition
    (x : WithConv (productAlgebra G T →ₐ[k] A)) :
    BialgHom.mapDomain (π).hom x =
      BialgHom.mapDomain (jG).hom (pointsMulEquiv x).1 *
        BialgHom.mapDomain (jT).hom (pointsMulEquiv x).2 := by
  exact (mapDomain_projectLeft_mul_projectRight (π).hom x).symm

/-- The supplementary factor maps into the universal center of J. -/
theorem centralEnlargementRight_central (t : WithConv (T →ₐ[k] A)) :
    HopfAlgebra.IsCentralPoint (BialgHom.mapDomain (jT).hom t) := by
  let e := pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) (A := A)
  let x := e.symm (1,t)
  have hx : HopfAlgebra.IsCentralPoint x := by
    apply HopfAlgebra.isCentralPoint_tensorProduct_iff.mpr
    change HopfAlgebra.IsCentralPoint (e x).1 ∧ HopfAlgebra.IsCentralPoint (e x).2
    rw [show e x = (1,t) from e.apply_symm_apply _]
    exact ⟨HopfAlgebra.isCentralPoint_one,HopfAlgebra.isCentralPoint_of_isCocomm t⟩
  have hc := hx.mapDomain_of_injective (centralEnlargement_exact G T χ).faithfullyFlat.injective
  change HopfAlgebra.IsCentralPoint (BialgHom.mapDomain (π).hom x) at hc
  rw [centralEnlargement_point_decomposition G T χ] at hc
  change HopfAlgebra.IsCentralPoint (BialgHom.mapDomain (jG).hom (e x).1 *
    BialgHom.mapDomain (jT).hom (e x).2) at hc
  rw [show e x = (1,t) from e.apply_symm_apply _,map_one,one_mul] at hc
  exact hc

/-- If the image of a product point is central, its first projection is
central in G: commute with the image of all points of G, cancel the
central second factor, and use the proved closed embedding of G. -/
theorem centralEnlargement_left_central_of_image
    (hχ : Function.Surjective χ.hom)
    (x : WithConv (productAlgebra G T →ₐ[k] A))
    (hx : HopfAlgebra.IsCentralPoint (BialgHom.mapDomain (π).hom x)) :
    HopfAlgebra.IsCentralPoint (pointsMulEquiv x).1 := by
  let g := (pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) x).1
  let t := (pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) x).2
  have he := centralEnlargement_point_decomposition G T χ x
  change BialgHom.mapDomain (π).hom x =
    BialgHom.mapDomain (jG).hom g * BialgHom.mapDomain (jT).hom t at he
  rw [he] at hx
  change HopfAlgebra.IsCentralPoint g
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  let L := BialgHom.mapDomain (A := B) (jG).hom
  let R := BialgHom.mapDomain (A := B) (jT).hom
  have hc := hx.commute_mapValue φ (L h)
  rw [map_mul,← BialgHom.mapDomain_mapValue_apply,← BialgHom.mapDomain_mapValue_apply] at hc
  change Commute (L (AlgHom.mapValue φ g) * R (AlgHom.mapValue φ t)) (L h) at hc
  have ht : Commute (R (AlgHom.mapValue φ t)) (L h) :=
    (centralEnlargementRight_central G T χ (AlgHom.mapValue φ t)).commute _
  refine Commute.of_map (BialgHom.mapDomain_injective_of_surjective (jG).hom
    (centralEnlargementLeft_surjective G T χ hχ)) ?_
  change Commute (L (AlgHom.mapValue φ g)) (L h)
  let a := L (AlgHom.mapValue φ g)
  let b := L h
  let c := R (AlgHom.mapValue φ t)
  change Commute (a*c) b at hc
  change Commute c b at ht
  change Commute a b
  change a*b = b*a
  apply mul_right_cancel (b := c)
  calc
    a*b*c = a*(b*c) := mul_assoc _ _ _
    _ = a*(c*b) := congrArg (a * ·) ht.eq.symm
    _ = (a*c)*b := (mul_assoc _ _ _).symm
    _ = b*(a*c) := hc.eq
    _ = b*a*c := (mul_assoc _ _ _).symm

/-- The graph maps a central point z to its two specified factors. -/
theorem centralGraph_point_coordinates
    (z : WithConv (centerAlgebra G →ₐ[k] A)) :
    pointsMulEquiv (BialgHom.mapDomain (centralGraphMap G T χ).hom z) =
      (BialgHom.mapDomain (_root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)).hom z,
       BialgHom.mapDomain χ.hom z) := by
  rw [centralGraphMap,_root_.CommHopfAlgCat.tensorProductDesc_hom,
    pointsMulEquiv_mapDomain_mulBialgHom_comp_map]
  rfl

/-- The original center embeds in the supplementary torus with the
inverse of the graph character: for the antidiagonal in the paper
this is precisely the selected fundamental-weight character map. -/
theorem centralEnlargement_graph_relation
    (z : WithConv (centerAlgebra G →ₐ[k] A)) :
    BialgHom.mapDomain (jG).hom
      (BialgHom.mapDomain (_root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)).hom z) =
      (BialgHom.mapDomain (jT).hom (BialgHom.mapDomain χ.hom z))⁻¹ := by
  have h := (centralEnlargement_exact G T χ).mapDomain_hom_mapDomain_hom_eq_one z
  rw [centralEnlargement_point_decomposition G T χ,centralGraph_point_coordinates G T χ] at h
  exact eq_inv_of_mul_eq_one_left h

/-- Every central point of J represented by a point of G × T is in
the image of T, by killing the actual graph of Z(G). -/
theorem centralEnlargement_center_image_of_product
    (hχ : Function.Surjective χ.hom)
    (x : WithConv (productAlgebra G T →ₐ[k] A))
    (hx : HopfAlgebra.IsCentralPoint (BialgHom.mapDomain (π).hom x)) :
    ∃ t : WithConv (T →ₐ[k] A),
      BialgHom.mapDomain (jT).hom t = BialgHom.mapDomain (π).hom x := by
  let g := (pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) x).1
  let t := (pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) x).2
  have hg := centralEnlargement_left_central_of_image G T χ hχ x hx
  change HopfAlgebra.IsCentralPoint g at hg
  have hg' := (mem_centerPointsSubgroup_iff G (CommAlgCat.of k A) g).mpr hg
  have hz' : g ∈ Set.range (BialgHom.mapDomain (A := A)
      (_root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)).hom) := by
    rw [_root_.CommHopfAlgCat.range_mapDomain_mkQuotient]
    exact hg'
  obtain ⟨z,hz⟩ := hz'
  have hgraph := centralEnlargement_graph_relation G T χ z
  rw [hz] at hgraph
  let c := BialgHom.mapDomain (A := A) χ.hom z
  let L := BialgHom.mapDomain (A := A) (jG).hom
  let R := BialgHom.mapDomain (A := A) (jT).hom
  have hh : L g = (R c)⁻¹ := hgraph
  refine ⟨c⁻¹*t,?_⟩
  rw [centralEnlargement_point_decomposition G T χ]
  change R (c⁻¹*t) = L g * R t
  rw [hh,map_mul,map_inv]

/-- The center ideal is exactly the kernel of restriction to the
supplementary torus. No abstract or geometric-points-only identification
is used: the reverse inclusion is checked after faithfully flat
extension of Hopf ideals to G × T. -/
theorem centralEnlargement_centerDefiningIdeal
    (hχ : Function.Surjective χ.hom) :
    centerDefiningIdeal J =
      HopfIdeal.kerOfSurjective (jT).hom (centralEnlargementRight_surjective G T χ) := by
  let I := HopfIdeal.kerOfSurjective (jT).hom (centralEnlargementRight_surjective G T χ)
  change centerDefiningIdeal J = I
  apply le_antisymm
  · apply (centerDefiningIdeal_le_iff J I).mpr
    rw [isCentral_iff_forall_isCentralPoint]
    intro B x hx
    change x ∈ quotientPointsSubgroup J I B at hx
    rw [show I = HopfIdeal.kerOfSurjective (jT).hom
      (centralEnlargementRight_surjective G T χ) from rfl,
      HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range] at hx
    obtain ⟨t,rfl⟩ := hx
    exact centralEnlargementRight_central G T χ t
  · apply (HopfIdeal.map_le_map_iff_of_faithfullyFlat (π).hom
      (centralEnlargement_exact G T χ).faithfullyFlat).mp
    apply (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le _ _).mpr
    intro B x hx
    have hx' := (mem_quotientPointsSubgroup_map_iff π (centerDefiningIdeal J) B x).mp hx
    have hc := (mem_centerPointsSubgroup_iff J B _).mp hx'
    obtain ⟨t,ht⟩ := centralEnlargement_center_image_of_product G T χ hχ x hc
    apply (mem_quotientPointsSubgroup_map_iff π I B x).mpr
    change BialgHom.mapDomain (π).hom x ∈ quotientPointsSubgroup J I B
    rw [show I = HopfIdeal.kerOfSurjective (jT).hom
      (centralEnlargementRight_surjective G T χ) from rfl,
      HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range]
    exact ⟨t,ht⟩

/-- The actual scheme-theoretic center of J is isomorphic to T. -/
def centralEnlargement_centerIso (hχ : Function.Surjective χ.hom) :
    centerCoordinateHopfAlgebra J ≅ T :=
  (jT).quotientIsoOfKerOfSurjectiveEq
    (centralEnlargementRight_surjective G T χ)
    (centralEnlargement_centerDefiningIdeal G T χ hχ).symm

/-- This is the isomorphism induced by the original torus embedding. -/
theorem centralEnlargement_centerIso_comp (hχ : Function.Surjective χ.hom) :
    _root_.CommHopfAlgCat.mkQuotient J (centerDefiningIdeal J) ≫
      (centralEnlargement_centerIso G T χ hχ).hom = jT :=
  _root_.CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom _ _ _

end
end LiuV3

#print axioms LiuV3.centralEnlargement_point_decomposition
#print axioms LiuV3.centralEnlargementRight_central
#print axioms LiuV3.centralEnlargement_left_central_of_image
#print axioms LiuV3.centralGraph_point_coordinates
#print axioms LiuV3.centralEnlargement_graph_relation
#print axioms LiuV3.centralEnlargement_center_image_of_product
#print axioms LiuV3.centralEnlargement_centerDefiningIdeal
#print axioms LiuV3.centralEnlargement_centerIso
#print axioms LiuV3.centralEnlargement_centerIso_comp
