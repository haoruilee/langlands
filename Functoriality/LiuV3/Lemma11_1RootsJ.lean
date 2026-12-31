/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1BridgeCharacters
import Functoriality.Group.ZExtension.Characters
import Functoriality.Group.RootSpaces.BorelDimension
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Adjoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.WeightSpace

/-! # Liu v3, Lemma 11.1(1), p. 147: the weights of `T_J` on `Lie J`, any characteristic

`J = (G × G_m^m)/Z(G)` and `T_J ⊂ J` the image of `T_G × G_m^m`, whose characters form
`L ⊆ X^*(T_G) × ℤ^m` (`actualEnlargementTorusCharacterIso`). Let `σ : T_J → J` be this torus, with
character group `L` (`liuSigma`). This file shows:

* `snd_eq_one_of_adjointWeightSpace_ne_bot`: every weight `(x, w)` of `T_J` on `Lie J` has `w = 0`
  (the factor `G_m^m` is central in `J`, `centralEnlargementRight_central`);
* `exists_mem_nontrivialAdjointWeights_liuSigma`: for every root `α` of `(G, T_G)`, `(α, 0)` is a
  weight of `T_J` on `Lie J`. The proof pushes a root vector of `Lie G` to `Lie(G × G_m^m)` and
  uses that `G × G_m^m → J` has central kernel (`nontrivialAdjointWeights_subset_comp_of_isCentral_kernel`),
  which holds in every characteristic, although `Lie(G × G_m^m) → Lie J` need not be bijective.

The converse (no other weights) is proved by counting dimensions in `Lemma11_1RootsJCount.lean`. -/
namespace LiuV3
open CategoryTheory TauCeti Derivation
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k] (G : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k G]
  {r : ℕ} (U : SplitMaximalTorus k G r)
  (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  {m : ℕ} (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ))

local notation "L" => ActualEnlargementCharacters U (liuWeights ϖ)
local notation "p" => centralEnlargementProjection G (liuTorus (k := k) m) (liuGraph G U hred ϖ)

/-- The torus `T_J ⊂ J` with character group `L ⊆ X^*(T_G) × ℤ^m`: restriction of functions
`O(J) → O(T_J) ≅ k[L]`. -/
def liuSigma : liuJ G U hred ϖ →ₐc[k] MonoidAlgebra k L :=
  (centralEnlargementTorusInclusion G (liuTorus m) (liuGraph G U hred ϖ) U ≫
    (actualEnlargementTorusCharacterIso U hred (liuWeights ϖ)).hom).hom

theorem liuSigma_surjective : Function.Surjective (liuSigma G U hred ϖ) := by
  intro y
  set iso := actualEnlargementTorusCharacterIso U hred (liuWeights ϖ)
  obtain ⟨x, hx⟩ := centralEnlargementTorusInclusion_surjective G (liuTorus m) (liuGraph G U hred ϖ) U
    (iso.inv.hom y)
  refine ⟨x, ?_⟩
  exact (congrArg iso.hom.hom hx).trans
    (DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom iso.inv_hom_id) y)

/-- The torus `T_G × G_m^m ⊂ G × G_m^m` with character group `X^*(T_G) × ℤ^m`. -/
def liuPiE : productAlgebra G (liuTorus (k := k) m) →ₐc[k] MonoidAlgebra k
    (Multiplicative (ULift.{u} (Fin r) →₀ ℤ) × Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) :=
  (MonoidAlgebra.prodTensorBialgEquiv k (G := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
    (H := Multiplicative (ULift.{u} (Fin m) →₀ ℤ))).symm.toBialgHom.comp
    (Bialgebra.TensorProduct.map U.coordinateMap.hom (BialgHom.id k (liuTorus (k := k) m)))

/-- **`T_G × G_m^m → T_J ⊂ J` is `T_G × G_m^m ⊂ G × G_m^m → J`**, on characters `L ⊆ X^*(T_G) × ℤ^m`. -/
theorem liuPiE_comp_projection :
    (liuPiE G U (m := m)).comp (p).hom =
      (MonoidAlgebra.mapDomainBialgHom k (L).subtype).comp (liuSigma G U hred ϖ) := by
  have hcomp := actualEnlargementTorusCharacterIso_comp U hred (liuWeights ϖ)
  have hfac := centralEnlargementTorus_factor G (liuTorus m) (liuGraph G U hred ϖ) U
  refine BialgHom.ext fun x ↦ ?_
  refine (MonoidAlgebra.prodTensorBialgEquiv k (G := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
    (H := Multiplicative (ULift.{u} (Fin m) →₀ ℤ))).symm_apply_eq.2 ?_
  have h2 := DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom hcomp)
    ((centralEnlargementTorusInclusion G (liuTorus m) (liuGraph G U hred ϖ) U).hom x)
  have h3 := DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom hfac) x
  exact (h2.trans h3).symm

section Product
variable {A B : Type u} [CommGroup A] [CommGroup B]

private theorem mapDomain_fst_eq (z : MonoidAlgebra k (A × B)) :
    MonoidAlgebra.mapDomainBialgHom k (MonoidHom.fst A B) z =
      Bialgebra.TensorProduct.projectLeft (MonoidAlgebra.prodTensorBialgEquiv k z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c =>
    rw [MonoidAlgebra.prodTensorBialgEquiv_single, Bialgebra.TensorProduct.projectLeft_tmul,
      MonoidAlgebra.mapDomainBialgHom_single]
    simp

private theorem mapDomain_snd_eq (z : MonoidAlgebra k (A × B)) :
    MonoidAlgebra.mapDomainBialgHom k (MonoidHom.snd A B) z =
      Bialgebra.TensorProduct.projectRight (MonoidAlgebra.prodTensorBialgEquiv k z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g c =>
    rw [MonoidAlgebra.prodTensorBialgEquiv_single, Bialgebra.TensorProduct.projectRight_tmul,
      MonoidAlgebra.mapDomainBialgHom_single]
    simp

end Product

/-- Restricting `T_G × G_m^m ⊂ G × G_m^m` to `T_G` is `T_G ⊂ G ⊂ G × G_m^m`. -/
theorem mapDomain_fst_comp_liuPiE :
    (MonoidAlgebra.mapDomainBialgHom k (MonoidHom.fst _ _)).comp (liuPiE G U (m := m)) =
      U.coordinateMap.hom.comp Bialgebra.TensorProduct.projectLeft := by
  refine BialgHom.ext fun x ↦ ?_
  change MonoidAlgebra.mapDomainBialgHom k (MonoidHom.fst _ _) ((MonoidAlgebra.prodTensorBialgEquiv k (G := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      (H := Multiplicative (ULift.{u} (Fin m) →₀ ℤ))).symm
      (Bialgebra.TensorProduct.map U.coordinateMap.hom (BialgHom.id k (liuTorus (k := k) m)) x)) =
    U.coordinateMap.hom (Bialgebra.TensorProduct.projectLeft x)
  rw [mapDomain_fst_eq, BialgEquiv.apply_symm_apply]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.projectLeft_tmul,
      Bialgebra.TensorProduct.projectLeft_tmul, _root_.map_smul]
    rfl

/-- Restricting `T_G × G_m^m ⊂ G × G_m^m` to `G_m^m` is `G_m^m ⊂ G × G_m^m`. -/
theorem mapDomain_snd_comp_liuPiE :
    (MonoidAlgebra.mapDomainBialgHom k (MonoidHom.snd _ _)).comp (liuPiE G U (m := m)) =
      Bialgebra.TensorProduct.projectRight := by
  refine BialgHom.ext fun x ↦ ?_
  change MonoidAlgebra.mapDomainBialgHom k (MonoidHom.snd _ _) ((MonoidAlgebra.prodTensorBialgEquiv k (G := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      (H := Multiplicative (ULift.{u} (Fin m) →₀ ℤ))).symm
      (Bialgebra.TensorProduct.map U.coordinateMap.hom (BialgHom.id k (liuTorus (k := k) m)) x)) =
    Bialgebra.TensorProduct.projectRight x
  rw [mapDomain_snd_eq, BialgEquiv.apply_symm_apply]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [Bialgebra.TensorProduct.map_tmul, Bialgebra.TensorProduct.projectRight_tmul,
      Bialgebra.TensorProduct.projectRight_tmul, BialgHom.id_apply]
    congr 1
    exact CoalgHomClass.counit_comp_apply _ _

/-- `G_m^m → J` is `G_m^m = T_J`-part of `T_J`: restricting `σ` along `L → ℤ^m`. -/
theorem liuJRight_eq :
    (liuJRight G U hred ϖ).hom = (MonoidAlgebra.mapDomainBialgHom k
      ((MonoidHom.snd _ _).comp (L).subtype)).comp (liuSigma G U hred ϖ) := by
  rw [MonoidAlgebra.mapDomainBialgHom_comp, BialgHom.comp_assoc, ← liuPiE_comp_projection,
    ← BialgHom.comp_assoc, mapDomain_snd_comp_liuPiE]
  rfl

/-- `G_m^m ⊂ J` is central (`centralEnlargementRight_central`). -/
theorem isCentralPoint_liuJRight :
    HopfAlgebra.IsCentralPoint (WithConv.toConv (liuJRight G U hred ϖ).hom.toAlgHom) :=
  centralEnlargementRight_central G (liuTorus m) (liuGraph G U hred ϖ)
    (WithConv.toConv (AlgHom.id k (liuTorus (k := k) m)))

/-- **Every weight of `T_J` on `Lie J` is trivial on the central `G_m^m`**: if the weight space of
`(x, w) ∈ L` is nonzero, then `w = 0`. -/
theorem snd_eq_one_of_adjointWeightSpace_ne_bot {l : L}
    (h : adjointWeightSpace (liuSigma G U hred ϖ) l ≠ ⊥) : l.1.2 = 1 := by
  by_contra hne
  have he := BialgHom.nontrivialAdjointWeights_eq_empty_of_isCentralPoint _
    (isCentralPoint_liuJRight G U hred ϖ)
  rw [liuJRight_eq] at he
  have hmem : l.1.2 ∈ nontrivialAdjointWeights ((MonoidAlgebra.mapDomainBialgHom k
      ((MonoidHom.snd _ _).comp (L).subtype)).comp (liuSigma G U hred ϖ)) := by
    refine ⟨hne, fun hbot ↦ h (eq_bot_iff.2 ?_)⟩
    rw [← hbot, adjointWeightSpace_mapDomainBialgHom_comp]
    exact le_biSup (fun l' ↦ adjointWeightSpace (liuSigma G U hred ϖ) l') (rfl : _ = _)
  rw [he] at hmem
  exact hmem

/-- **For every root `α` of `(G, T_G)`, `(α, 0)` is a weight of `T_J` on `Lie J`** (any
characteristic; `G` semisimple, so that `G × G_m^m → J` is a central isogeny). -/
theorem exists_mem_nontrivialAdjointWeights_liuSigma
    (hss : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    {α : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hα : α ∈ nontrivialAdjointWeights U.coordinateMap.hom) :
    ∃ l ∈ nontrivialAdjointWeights (liuSigma G U hred ϖ), l.1 = (α, 1) := by
  have : Algebra.FiniteType k (productAlgebra G (liuTorus (k := k) m)) :=
    FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hα.2
  let pL := (_root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := G)
    (H₂ := liuTorus (k := k) m)) : productAlgebra G (liuTorus (k := k) m) ⟶ G).hom
  have hpL : Function.Surjective pL := fun x ↦ ⟨x ⊗ₜ[k] 1, by
    simp [pL, Bialgebra.TensorProduct.projectLeft_tmul]⟩
  have h1 := (Derivation.dualCotangentMap_mem_adjointWeightSpace_iff pL hpL
    U.coordinateMap.hom α y).2 hy
  have hpi : U.coordinateMap.hom.comp pL =
      (MonoidAlgebra.mapDomainBialgHom k (MonoidHom.fst _ _)).comp (liuPiE G U (m := m)) :=
    (mapDomain_fst_comp_liuPiE G U).symm
  rw [hpi, adjointWeightSpace_mapDomainBialgHom_comp] at h1
  have hz : dualCotangentMap pL y ≠ 0 := fun h0 ↦ hy0
    (pL.dualCotangentMap_injective_of_surjective hpL (h0.trans (map_zero _).symm))
  obtain ⟨ν, hν1, hν⟩ : ∃ ν : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ×
      Multiplicative (ULift.{u} (Fin m) →₀ ℤ),
      ν.1 = α ∧ adjointWeightSpace (liuPiE G U (m := m)) ν ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    apply hz
    have hbot : (⨆ ν ∈ (MonoidHom.fst _ _) ⁻¹' {α},
        adjointWeightSpace (liuPiE G U (m := m)) ν) = ⊥ := by
      simp only [iSup_eq_bot]
      exact fun ν hν ↦ hcon ν hν
    rw [hbot] at h1
    exact (Submodule.mem_bot _).1 h1
  have hν1' : ν ≠ 1 := fun h ↦ hα.1 (by rw [← hν1, h]; rfl)
  have hc := (centralEnlargement_isCentralIsogeny G (liuTorus m) (liuGraph G U hred ϖ)
    hss).isCentral_kernelHopfIdeal
  have h2 := CommHopfAlgCat.nontrivialAdjointWeights_subset_comp_of_isCentral_kernel (p) hc
    (liuPiE G U (m := m)) ⟨hν1', hν⟩
  rw [liuPiE_comp_projection, Functoriality.nontrivialAdjointWeights_mapDomain _
    (Subgroup.subtype_injective _)] at h2
  obtain ⟨l, hl, rfl⟩ := h2
  exact ⟨l, hl, Prod.ext hν1 (snd_eq_one_of_adjointWeightSpace_ne_bot G U hred ϖ hl.2)⟩

end
end LiuV3

#print axioms LiuV3.liuSigma_surjective
#print axioms LiuV3.liuPiE_comp_projection
#print axioms LiuV3.mapDomain_fst_comp_liuPiE
#print axioms LiuV3.mapDomain_snd_comp_liuPiE
#print axioms LiuV3.liuJRight_eq
#print axioms LiuV3.isCentralPoint_liuJRight
#print axioms LiuV3.snd_eq_one_of_adjointWeightSpace_ne_bot
#print axioms LiuV3.exists_mem_nontrivialAdjointWeights_liuSigma
