/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphEmbeddings
import Functoriality.LiuV3.CentralGraphTorus

/-! # Endomorphisms of `G × T` descend to `J = (G × T)/Z(G)`

Liu v3, Lemma 11.1, p. 146 lets `Δ` act on `G × 𝔾ₘ^m` and hence on `J = (G × 𝔾ₘ^m)/Z(G)`. This
file does the descent for any central graph, on coordinate Hopf algebras (arrows reversed).

For endomorphisms `φ` of `O(G)` and `θ` of `O(T)`, let `φ ⊗ θ` act on `O(G × T)`
(`productMap`). If `φ ⊗ θ` sends the ideal of the graph of `χ : Z(G) → T` into itself
(`map_centralGraphIdeal_le`, which holds when `φ` and `θ` are compatible with one endomorphism `ψ`
of `O(Z(G))`), then it descends to an endomorphism `centralEnlargementMap` of
`O(J) = O(G × T)^{Z(G)}`:
* `centralEnlargementMap_comp_projection`: it is the restriction of `φ ⊗ θ` along `G × T → J`;
* `centralEnlargementMap_comp` and `centralEnlargementMap_id`: the descent is functorial, so
  automorphisms of `G × T` give automorphisms of `J` (`centralEnlargementMapIso`);
* `centralEnlargementMap_comp_left` and `centralEnlargementMap_comp_right`: `G ⊂ J` and `T ⊂ J`
  are equivariant;
* `centralEnlargementMap_comp_torusRestriction`: if `φ` preserves the torus `T_G`, acting there by
  `φT`, then `T_G × T → J` is equivariant. -/
namespace LiuV3
open CategoryTheory TauCeti
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k] {G T : _root_.CommHopfAlgCat.{u} k}

variable (G T) in
/-- `φ × θ` on `G × T`, i.e. `φ ⊗ θ` on `O(G) ⊗ O(T)`. -/
def productMap {G' T' : _root_.CommHopfAlgCat.{u} k} (φ : G ⟶ G') (θ : T ⟶ T') :
    productAlgebra G T ⟶ productAlgebra G' T' :=
  _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.map φ.hom θ.hom)

@[simp] theorem productMap_tmul {G' T' : _root_.CommHopfAlgCat.{u} k} (φ : G ⟶ G') (θ : T ⟶ T')
    (x : G) (y : T) : (productMap G T φ θ).hom (x ⊗ₜ[k] y) = φ.hom x ⊗ₜ[k] θ.hom y := rfl

theorem productMap_comp {G' T' G'' T'' : _root_.CommHopfAlgCat.{u} k} (φ : G ⟶ G') (θ : T ⟶ T')
    (φ' : G' ⟶ G'') (θ' : T' ⟶ T'') :
    productMap G T φ θ ≫ productMap G' T' φ' θ' = productMap G T (φ ≫ φ') (θ ≫ θ') := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  exact Algebra.TensorProduct.ext' fun x y ↦ rfl

theorem productMap_id : productMap G T (𝟙 G) (𝟙 T) = 𝟙 _ := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  exact Algebra.TensorProduct.ext' fun x y ↦ rfl

variable (χ : T ⟶ centerAlgebra G)

/-- If `φ` and `θ` are compatible with `ψ` on `O(Z(G))` (`φ` restricts to `ψ` on `Z(G)`, and
`θ ∘ χ = χ ∘ ψ`), then the graph map intertwines `φ ⊗ θ` with `ψ`. -/
theorem productMap_comp_centralGraphMap (φ : G ⟶ G) (θ : T ⟶ T) (ψ : centerAlgebra G ⟶ centerAlgebra G)
    (hφ : φ ≫ _root_.CommHopfAlgCat.mkQuotient G (TauCeti.CommHopfAlgCat.centerDefiningIdeal G) =
      _root_.CommHopfAlgCat.mkQuotient G (TauCeti.CommHopfAlgCat.centerDefiningIdeal G) ≫ ψ)
    (hθ : θ ≫ χ = χ ≫ ψ) :
    productMap G T φ θ ≫ centralGraphMap G T χ = centralGraphMap G T χ ≫ ψ := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext' fun x y ↦ ?_
  have h1 := congrArg (fun f ↦ _root_.CommHopfAlgCat.Hom.hom f x) hφ
  have h2 := congrArg (fun f ↦ _root_.CommHopfAlgCat.Hom.hom f y) hθ
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at h1 h2
  change (centralGraphMap G T χ).hom ((productMap G T φ θ).hom (x ⊗ₜ y)) =
    ψ.hom ((centralGraphMap G T χ).hom (x ⊗ₜ y))
  rw [productMap_tmul, centralGraphMap, _root_.CommHopfAlgCat.tensorProductDesc_apply_tmul,
    _root_.CommHopfAlgCat.tensorProductDesc_apply_tmul, h1, h2, map_mul]

/-- **`φ × θ` preserves the graph of `χ`.** -/
theorem map_centralGraphIdeal_le {φ : G ⟶ G} {θ : T ⟶ T} {ψ : centerAlgebra G ⟶ centerAlgebra G}
    (h : productMap G T φ θ ≫ centralGraphMap G T χ = centralGraphMap G T χ ≫ ψ) :
    (centralGraphIdeal G T χ).map (productMap G T φ θ).hom ≤ centralGraphIdeal G T χ := by
  rw [HopfIdeal.map_le_iff]
  intro x hx
  rw [centralGraphIdeal, HopfIdeal.mem_kerOfSurjective] at hx ⊢
  have h1 := congrArg (fun f ↦ _root_.CommHopfAlgCat.Hom.hom f x) h
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at h1
  rw [h1, hx, map_zero]

variable [Coalgebra.IsCocomm k T]

local notation "J" => centralEnlargementAlgebra G T χ
local notation "π" => centralEnlargementProjection G T χ

theorem kernelHopfIdeal_projection_comp_productMap (φ : G ⟶ G) (θ : T ⟶ T) :
    TauCeti.CommHopfAlgCat.kernelHopfIdeal (π ≫ productMap G T φ θ) =
      (centralGraphIdeal G T χ).map (productMap G T φ θ).hom := by
  rw [TauCeti.CommHopfAlgCat.kernelHopfIdeal_comp]
  exact congrArg (fun I ↦ HopfIdeal.map I _)
    (TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι (centralGraphIdeal_isCentral G T χ).isNormal)

/-- **The endomorphism of `J` induced by `φ × θ`**, when `φ × θ` preserves the graph of `χ`. -/
def centralEnlargementMap (φ : G ⟶ G) (θ : T ⟶ T)
    (h : (centralGraphIdeal G T χ).map (productMap G T φ θ).hom ≤ centralGraphIdeal G T χ) : J ⟶ J :=
  TauCeti.CommHopfAlgCat.liftCoinvariants (centralGraphIdeal_isCentral G T χ).isNormal
    (π ≫ productMap G T φ θ) ((kernelHopfIdeal_projection_comp_productMap χ φ θ).trans_le h)

variable {χ} {φ : G ⟶ G} {θ : T ⟶ T}
  (h : (centralGraphIdeal G T χ).map (productMap G T φ θ).hom ≤ centralGraphIdeal G T χ)

/-- `G × T → J` is equivariant. -/
@[reassoc]
theorem centralEnlargementMap_comp_projection :
    centralEnlargementMap χ φ θ h ≫ π = π ≫ productMap G T φ θ :=
  TauCeti.CommHopfAlgCat.liftCoinvariants_comp_coinvariantsι _ _ _

/-- The induced endomorphism is characterized by `centralEnlargementMap_comp_projection`. -/
theorem centralEnlargementMap_unique (g : J ⟶ J) (hg : g ≫ π = π ≫ productMap G T φ θ) :
    g = centralEnlargementMap χ φ θ h :=
  TauCeti.CommHopfAlgCat.liftCoinvariants_unique _ _ _ g hg

/-- The descent is functorial. -/
theorem centralEnlargementMap_comp {φ' : G ⟶ G} {θ' : T ⟶ T}
    (h' : (centralGraphIdeal G T χ).map (productMap G T φ' θ').hom ≤ centralGraphIdeal G T χ)
    (h'' : (centralGraphIdeal G T χ).map (productMap G T (φ ≫ φ') (θ ≫ θ')).hom ≤
      centralGraphIdeal G T χ) :
    centralEnlargementMap χ φ θ h ≫ centralEnlargementMap χ φ' θ' h' =
      centralEnlargementMap χ (φ ≫ φ') (θ ≫ θ') h'' := by
  apply centralEnlargementMap_unique
  rw [Category.assoc, centralEnlargementMap_comp_projection,
    centralEnlargementMap_comp_projection_assoc, productMap_comp]

theorem centralEnlargementMap_id
    (h : (centralGraphIdeal G T χ).map (productMap G T (𝟙 G) (𝟙 T)).hom ≤ centralGraphIdeal G T χ) :
    centralEnlargementMap χ (𝟙 G) (𝟙 T) h = 𝟙 J :=
  (centralEnlargementMap_unique h _ (by rw [productMap_id, Category.id_comp, Category.comp_id])).symm

omit [Coalgebra.IsCocomm k T] in
theorem map_centralGraphIdeal_le_id :
    (centralGraphIdeal G T χ).map (productMap G T (𝟙 G) (𝟙 T)).hom ≤ centralGraphIdeal G T χ :=
  map_centralGraphIdeal_le χ (ψ := 𝟙 _) (by rw [productMap_id, Category.id_comp, Category.comp_id])

theorem centralEnlargementMap_eq_id (g : J ⟶ J) (hg : g ≫ π = π) : g = 𝟙 J := by
  rw [centralEnlargementMap_unique map_centralGraphIdeal_le_id g
      (by rw [productMap_id, Category.comp_id, hg]),
    centralEnlargementMap_id]

/-- **Automorphisms of `G × T` preserving the graph give automorphisms of `J`.** -/
def centralEnlargementMapIso (φ : G ≅ G) (θ : T ≅ T)
    (h : (centralGraphIdeal G T χ).map (productMap G T φ.hom θ.hom).hom ≤ centralGraphIdeal G T χ)
    (h' : (centralGraphIdeal G T χ).map (productMap G T φ.inv θ.inv).hom ≤
      centralGraphIdeal G T χ) : J ≅ J where
  hom := centralEnlargementMap χ φ.hom θ.hom h
  inv := centralEnlargementMap χ φ.inv θ.inv h'
  hom_inv_id := centralEnlargementMap_eq_id _ (by
    rw [Category.assoc, centralEnlargementMap_comp_projection,
      centralEnlargementMap_comp_projection_assoc, productMap_comp, φ.hom_inv_id, θ.hom_inv_id,
      productMap_id, Category.comp_id])
  inv_hom_id := centralEnlargementMap_eq_id _ (by
    rw [Category.assoc, centralEnlargementMap_comp_projection,
      centralEnlargementMap_comp_projection_assoc, productMap_comp, φ.inv_hom_id, θ.inv_hom_id,
      productMap_id, Category.comp_id])

/-- **`G ⊂ J` is equivariant.** -/
theorem centralEnlargementMap_comp_left :
    centralEnlargementMap χ φ θ h ≫ centralEnlargementLeft G T χ =
      centralEnlargementLeft G T χ ≫ φ := by
  rw [centralEnlargementLeft, centralEnlargementMap_comp_projection_assoc, Category.assoc]
  congr 1
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext' fun x y ↦ ?_
  simp [productMap]

/-- **`T ⊂ J` is equivariant.** -/
theorem centralEnlargementMap_comp_right :
    centralEnlargementMap χ φ θ h ≫ centralEnlargementRight G T χ =
      centralEnlargementRight G T χ ≫ θ := by
  rw [centralEnlargementRight, centralEnlargementMap_comp_projection_assoc, Category.assoc]
  congr 1
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext' fun x y ↦ ?_
  simp [productMap]

/-- **`T_G × T → J` is equivariant**, when `φ` preserves `T_G` and acts there by `φT`. -/
theorem centralEnlargementMap_comp_torusRestriction [Algebra.FiniteType k G] {r : ℕ}
    (U : SplitMaximalTorus k G r) {φT : maximalTorusCoordinate (k := k) (r := r) ⟶
      maximalTorusCoordinate (k := k) (r := r)}
    (hT : φ ≫ U.coordinateMap = U.coordinateMap ≫ φT) :
    centralEnlargementMap χ φ θ h ≫ centralEnlargementTorusRestriction G T χ U =
      centralEnlargementTorusRestriction G T χ U ≫ productMap _ _ φT θ := by
  rw [centralEnlargementTorusRestriction, centralEnlargementMap_comp_projection_assoc,
    Category.assoc]
  congr 1
  change productMap G T φ θ ≫ productMap G T U.coordinateMap (𝟙 T) =
    productMap G T U.coordinateMap (𝟙 T) ≫ productMap _ _ φT θ
  rw [productMap_comp, productMap_comp, hT, Category.comp_id, Category.id_comp]

end
end LiuV3

#print axioms LiuV3.productMap_comp_centralGraphMap
#print axioms LiuV3.map_centralGraphIdeal_le
#print axioms LiuV3.centralEnlargementMap
#print axioms LiuV3.centralEnlargementMap_comp_projection
#print axioms LiuV3.centralEnlargementMap_comp
#print axioms LiuV3.centralEnlargementMapIso
#print axioms LiuV3.centralEnlargementMap_comp_left
#print axioms LiuV3.centralEnlargementMap_comp_right
#print axioms LiuV3.centralEnlargementMap_comp_torusRestriction
