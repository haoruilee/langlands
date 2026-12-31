/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphTorusExact
import Functoriality.LiuV3.CanonicalCenter
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Exact
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product

/-! Identify the coordinate algebra of the actual torus image in the
central enlargement with the group algebra of the characters trivial
on the antidiagonal graph, in arbitrary characteristic. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
open scoped TensorProduct
universe u
noncomputable section
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k]
variable {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
variable {r : ℕ} (U : SplitMaximalTorus k G r)
variable (hG : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
local notation "Z" => ActualCenterCharacters U
local notation "qZ" => QuotientGroup.mk' (actualRootLattice U)
local notation "D" => maximalTorusCoordinate (k := k) (r := r)
local notation "eZ" => actualCenterCoordinateIso U hG

/-- The center restriction on the actual original maximal torus. -/
def actualCenterTorusRestriction : D ⟶ centerAlgebra G :=
  _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k qZ) ≫ (eZ).inv

theorem actualCenterTorusRestriction_comp :
    U.coordinateMap ≫ actualCenterTorusRestriction U hG =
      _root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G) := by
  have h := mkQuotient_comp_centerCoordinateIso_hom U hG
    (q := qZ) (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)
  unfold actualCenterTorusRestriction
  rw [← Category.assoc]
  change _root_.CommHopfAlgCat.ofHom
    ((MonoidAlgebra.mapDomainBialgHom k qZ).comp U.coordinateMap.hom) ≫ (eZ).inv = _
  rw [← h]
  simp [actualCenterCoordinateIso,Category.assoc]

variable {M : Type u} [CommGroup M]
variable (W : M →* (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))

/-- Multiplicative form of the lattice restriction (μ,e) ↦ μ-W(e)
modulo the actual root lattice. -/
def actualGraphCharacterRestriction : (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) × M →* Z :=
  ((qZ).comp (MonoidHom.fst (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) M)) * (invMonoidHom.comp ((qZ).comp (W.comp (MonoidHom.snd (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) M))))

theorem actualGraphCharacterRestriction_surjective :
    Function.Surjective (actualGraphCharacterRestriction U W) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (actualRootLattice U) z
  exact ⟨(x,1),by simp [actualGraphCharacterRestriction]⟩

/-- The actual character subgroup annihilating the graph. -/
abbrev ActualEnlargementCharacters := (actualGraphCharacterRestriction U W).ker

variable [Algebra.FiniteType k (MonoidAlgebra k M)]
local notation "T" => _root_.CommHopfAlgCat.of k (MonoidAlgebra k M)
local notation "χ" => actualWeightGraph U hG W
local notation "P" => productAlgebra D T
local notation "S" => centralEnlargementTorusAlgebra G T χ U
local notation "pS" => centralEnlargementTorusProjection G T χ U

/-- The product torus coordinate algebra in product-character coordinates. -/
def actualProductCharacterIso :
    _root_.CommHopfAlgCat.of k (MonoidAlgebra k ((Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) × M)) ≅ P :=
  _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.prodTensorBialgEquiv k)

local notation "eP" => actualProductCharacterIso (k := k) (r := r) (M := M)

/-- The coordinate map from the torus product to the graph is exactly
the group algebra map of the integral character restriction. -/
theorem actualTorusGraph_characterMap :
    (eP).hom ≫ restrictedCentralGraphMap G T χ (actualCenterTorusRestriction U hG) ≫ (eZ).hom =
      _root_.CommHopfAlgCat.ofHom
        (MonoidAlgebra.mapDomainBialgHom k (actualGraphCharacterRestriction U W)) := by
  have hl : actualCenterTorusRestriction U hG ≫ (eZ).hom =
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k qZ) := by
    simp [actualCenterTorusRestriction,Category.assoc]
  have hr : χ ≫ (eZ).hom =
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k (invMonoidHom.comp ((qZ).comp W))) := by
    simp [actualWeightGraph,selectedWeightGraph,Category.assoc]
  apply _root_.CommHopfAlgCat.hom_ext
  apply _root_.MonoidAlgebra.bialgHom_ext
  · intro a
    rw [_root_.CommHopfAlgCat.hom_comp,_root_.CommHopfAlgCat.hom_comp,BialgHom.comp_apply,
      BialgHom.comp_apply]
    change (eZ).hom.hom ((restrictedCentralGraphMap G T χ
      (actualCenterTorusRestriction U hG)).hom
      (MonoidAlgebra.prodTensorBialgEquiv k (MonoidAlgebra.single a 1))) = _
    rw [MonoidAlgebra.prodTensorBialgEquiv_single,restrictedCentralGraphMap,
      _root_.CommHopfAlgCat.tensorProductDesc_apply_tmul,map_mul]
    have h₁ := congrArg (fun f : D ⟶ _root_.CommHopfAlgCat.of k (MonoidAlgebra k Z) =>
      f.hom (MonoidAlgebra.single a.1 1)) hl
    have h₂ := congrArg (fun f : T ⟶ _root_.CommHopfAlgCat.of k (MonoidAlgebra k Z) =>
      f.hom (MonoidAlgebra.single a.2 1)) hr
    change ((eZ).hom.hom ((actualCenterTorusRestriction U hG).hom (MonoidAlgebra.single a.1 1)) *
      (eZ).hom.hom ((χ).hom (MonoidAlgebra.single a.2 1))) = _
    change (eZ).hom.hom ((actualCenterTorusRestriction U hG).hom (MonoidAlgebra.single a.1 1)) =
      (MonoidAlgebra.mapDomainBialgHom k qZ) (MonoidAlgebra.single a.1 1) at h₁
    change (eZ).hom.hom ((χ).hom (MonoidAlgebra.single a.2 1)) =
      (MonoidAlgebra.mapDomainBialgHom k (invMonoidHom.comp ((qZ).comp W))) (MonoidAlgebra.single a.2 1) at h₂
    rw [h₁,h₂]
    simp [actualGraphCharacterRestriction,MonoidAlgebra.single_mul_single]
  · exact Subsingleton.elim _ _

/-- The algebra of the annihilating lattice, inserted into the actual
product torus coordinate ring. -/
def actualAnnihilatorCoordinateMap :
    _root_.CommHopfAlgCat.of k (MonoidAlgebra k (ActualEnlargementCharacters U W)) ⟶ P :=
  _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k
    (actualGraphCharacterRestriction U W).ker.subtype) ≫ (eP).hom

/-- The integral character sequence identifies the kernel quotient at
the level of actual Hopf algebras, through the original product and
center isomorphisms. -/
theorem actualAnnihilator_exact :
    IsShortExact (actualAnnihilatorCoordinateMap U W)
      (restrictedCentralGraphMap G T χ (actualCenterTorusRestriction U hG)) := by
  let ρ := actualGraphCharacterRestriction U W
  let a := _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k ρ.ker.subtype)
  let b := _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k ρ)
  have hb : Function.Surjective ρ := actualGraphCharacterRestriction_surjective U W
  have h := DiagonalizableGroup.isShortExact_mapDomainBialgHom k ρ.ker.subtype ρ
    Subtype.val_injective hb (by ext x; exact ⟨fun ⟨y,hy⟩ => hy ▸ y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩)
  have hb' : (eP).inv ≫ b ≫ (eZ).inv =
      restrictedCentralGraphMap G T χ (actualCenterTorusRestriction U hG) := by
    rw [show b = (eP).hom ≫ restrictedCentralGraphMap G T χ (actualCenterTorusRestriction U hG) ≫ (eZ).hom
      from (actualTorusGraph_characterMap U hG W).symm]
    simp [Category.assoc]
  have h' := h.of_iso (Iso.refl _) (eP) (eZ).symm
  have h'' : IsShortExact (a ≫ (eP).hom) ((eP).inv ≫ b ≫ (eZ).inv) := by
    simpa only [Iso.refl_inv,Category.id_comp,Iso.symm_hom] using h'
  rw [hb'] at h''
  exact h'' 

/-- Two faithfully flat coordinate embeddings with the same
scheme-theoretic kernel present isomorphic quotient groups. This
is the quotient universal property, not an axiom of the construction. -/
def quotientIsoOfSameKernel
    {A B C : _root_.CommHopfAlgCat.{u} k} (p : A ⟶ C) (s : B ⟶ C)
    (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hs : s.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (he : kernelHopfIdeal p = kernelHopfIdeal s) : A ≅ B := by
  have h₁ := (existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat s p hs).mpr he.le
  have h₂ := (existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat p s hp).mpr he.ge
  let f := Classical.choose h₁.exists
  let g := Classical.choose h₂.exists
  have hf : f ≫ s = p := Classical.choose_spec h₁.exists
  have hg : g ≫ p = s := Classical.choose_spec h₂.exists
  refine ⟨f,g,?_,?_⟩
  · apply _root_.CommHopfAlgCat.hom_ext
    apply BialgHom.ext
    intro x
    apply hp.injective
    have h : (f ≫ g) ≫ p = (𝟙 A) ≫ p := by simp [Category.assoc,hg,hf]
    exact congrArg (fun j : A ⟶ C => j.hom x) h
  · apply _root_.CommHopfAlgCat.hom_ext
    apply BialgHom.ext
    intro x
    apply hs.injective
    have h : (g ≫ f) ≫ s = (𝟙 B) ≫ s := by simp [Category.assoc,hf,hg]
    exact congrArg (fun j : B ⟶ C => j.hom x) h

theorem quotientIsoOfSameKernel_hom_comp
    {A B C : _root_.CommHopfAlgCat.{u} k} (p : A ⟶ C) (s : B ⟶ C)
    (hp : p.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hs : s.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (he : kernelHopfIdeal p = kernelHopfIdeal s) :
    (quotientIsoOfSameKernel p s hp hs he).hom ≫ s = p := by
  unfold quotientIsoOfSameKernel
  exact Classical.choose_spec
    ((existsUnique_comp_iff_kernelHopfIdeal_le_of_faithfullyFlat s p hs).mpr he.le).exists

/-- Coordinate ring of the actual scheme-theoretic torus image:
the group algebra of the annihilator of the antidiagonal graph
in the actual character lattice. -/
def actualEnlargementTorusCharacterIso :
    S ≅ _root_.CommHopfAlgCat.of k (MonoidAlgebra k (ActualEnlargementCharacters U W)) := by
  have hS := centralEnlargementTorus_exact G T χ U
    (actualCenterTorusRestriction U hG) (actualCenterTorusRestriction_comp U hG)
  have hL := actualAnnihilator_exact U hG W
  apply quotientIsoOfSameKernel (pS) (actualAnnihilatorCoordinateMap U W)
    hS.faithfullyFlat hL.faithfullyFlat
  rw [← hS.kerOfSurjective_eq_kernelHopfIdeal,← hL.kerOfSurjective_eq_kernelHopfIdeal]

/-- The identification matches the original pullback of functions
along the actual quotient of the product of tori. -/
theorem actualEnlargementTorusCharacterIso_comp :
    (actualEnlargementTorusCharacterIso U hG W).hom ≫
      actualAnnihilatorCoordinateMap U W = pS := by
  unfold actualEnlargementTorusCharacterIso
  exact quotientIsoOfSameKernel_hom_comp _ _ _ _ _

end
end LiuV3

#print axioms LiuV3.actualCenterTorusRestriction_comp
#print axioms LiuV3.actualGraphCharacterRestriction_surjective
#print axioms LiuV3.actualTorusGraph_characterMap
#print axioms LiuV3.actualAnnihilator_exact
#print axioms LiuV3.quotientIsoOfSameKernel
#print axioms LiuV3.quotientIsoOfSameKernel_hom_comp
#print axioms LiuV3.actualEnlargementTorusCharacterIso
#print axioms LiuV3.actualEnlargementTorusCharacterIso_comp
