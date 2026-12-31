/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DeltaGroupDescent
import Functoriality.LiuV3.Lemma11_1DeltaTorusS
import Functoriality.LiuV3.Lemma11_1TorusSProduct
import Functoriality.LiuV3.Lemma11_1DeltaActual

/-! # Liu v3, Lemma 11.1, p. 146: `Δ` acting on `J` at the group level

> Let `Δ` be a group of pinned automorphisms of `G` [...]. Let `Δ` act on `𝔾ₘ^m` by permuting
> the coordinates [...], hence on `J`.   (Lemma 11.1, p. 146)

The paper takes `Δ` as given, so here a single `δ ∈ Δ` is given as **input**:
* `φ : G ⟶ G`, an endomorphism of `O(G)`: the comorphism of `δ⁻¹`, i.e. `f ↦ f ∘ δ⁻¹`, so that it
  acts on characters as `δ` does;
* the diagram permutation `σ ∈ t.diagramSymmetry` of `δ`, with the **compatibility hypothesis**
  `hφ : φ ≫ U.coordinateMap = U.coordinateMap ≫ liuTGAut e hσ`: `φ` preserves `T_G` and acts on
  `X^*(T_G)` by the root-datum automorphism `actualDiagramAutHom e σ` (`α_i ↦ α_{σ i}`);
* `τ` permuting `m` with `ν (τ k) = σ (ν k)`, acting on `𝔾ₘ^m` by `ε_k ↦ ε_{τ k}`
  (`liuTorusPerm`).

Constructed:
* `liuCenterAut`: `δ` on `Z(G) = D(X/Q)`, and `δ` maps `Z(G)` to itself compatibly
  (`liuCenterAut_compat`); `ϖ_{ν (τ k)} = δ ϖ_{ν k}` (`liuWeights_comp_liuPermChar`), so the graph
  of `z ↦ (ϖ_{ν k}(z))_k` is preserved (`liuGraph_compat`);
* `liuDeltaJ`: **the induced endomorphism of `J`**, restricting to `φ × τ` on `G × 𝔾ₘ^m`
  (`liuDeltaJ_comp_projection`); `G ⊂ J` and `𝔾ₘ^m ⊂ J` are equivariant (`liuDeltaJ_comp_left`,
  `liuDeltaJ_comp_right`);
* **`δ` preserves `T_J`**, acting there by the character-level `liuDeltaTJ` of
  `Lemma11_1DeltaTorusS.lean` (`liuDeltaJ_comp_torusInclusion`; via `liuDeltaTJ_comp_projection`),
  so on `X^*(T_J)` by `liuDeltaX`, i.e. `deltaOn` in the coordinates of type `t`
  (`liuCharacterEquiv_liuDeltaX`); under the canonical `X^*(T_J) ≃ X^*(TJ)` this is
  `liuDeltaAutHom` (`liuTJCharEquiv_liuDeltaX`, `Lemma11_1DeltaGroupAssembly.lean`);
* **`δ` preserves `S`** (`liuDeltaJ_preserves_torus_and_S`), acting by `liuDeltaS`, and
  **`T_J = S × 𝔾ₘ^m` is `δ`-equivariant** (`liuDeltaTJ_comp_liuTJProductIso`).

The group action (multiplicativity in `δ`) is `Lemma11_1DeltaGroupAction.lean`.

**The hypothesis `hφ` is weaker than "`δ` is a pinned automorphism"**: only that `φ` preserves
`T_G` and acts on `X^*(T_G)` by the diagram automorphism of `σ` is used; root groups are not. -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
open scoped TensorProduct
universe u
noncomputable section

namespace Lemma11_1Lattice
variable {t : DynkinType} {ht : t.Valid} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {ν : κ → Fin t.rank} {σ : Equiv.Perm (Fin t.rank)} {τ : Equiv.Perm κ}

/-- Diagram symmetries preserve the root lattice: `μ ∈ Q ⇒ μ ∘ σ⁻¹ ∈ Q`. -/
theorem comp_symm_mem_rootLattice (hσ : σ ∈ t.diagramSymmetry) (hτ : ∀ k, ν (τ k) = σ (ν k))
    {μ : Fin t.rank → ℤ} (hμ : μ ∈ rootLattice t ht) : μ ∘ σ.symm ∈ rootLattice t ht := by
  have h := deltaAct_mem (ht := ht) hσ hτ ⟨(μ, (0 : κ → ℤ)), by
    change μ - weightMap t ν 0 ∈ rootLattice t ht
    simpa using hμ⟩
  change (μ ∘ σ.symm) - weightMap t ν ((0 : κ → ℤ) ∘ τ.symm) ∈ rootLattice t ht at h
  simpa using h

/-- `ν ∘ τ = σ ∘ ν` makes the weight map equivariant. -/
theorem weightMap_comp_symm (hτ : ∀ k, ν (τ k) = σ (ν k)) (v : κ → ℤ) :
    weightMap t ν (v ∘ τ.symm) = weightMap t ν v ∘ σ.symm := by
  funext i
  simp only [weightMap_apply, Finset.sum_apply, Function.comp_apply, Pi.smul_apply,
    fundamentalWeight]
  refine Fintype.sum_equiv τ.symm _ _ fun k ↦ ?_
  congr 1
  rw [show ν k = σ (ν (τ.symm k)) by rw [← hτ, Equiv.apply_symm_apply]]
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

end Lemma11_1Lattice

variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank) {σ : Equiv.Perm (Fin t.rank)} {τ : Equiv.Perm (Fin m)}
  (hσ : σ ∈ t.diagramSymmetry) (hτ : ∀ k, ν (τ k) = σ (ν k))

local notation "D" => maximalTorusCoordinate (k := k) (r := r)
local notation "eZ" => actualCenterCoordinateIso U hred

/-- `δ` on `X^*(T_G)`: the root-datum automorphism `actualDiagramAutHom e σ`. -/
def liuWeightAut : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ) :=
  AddMonoidHom.toMultiplicative
    (actualDiagramAutHom e ⟨σ, hσ⟩).weightEquiv.toLinearMap.toAddMonoidHom

theorem liuWeightAut_apply (x : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
    (liuWeightAut e hσ x).toAdd = (actualDiagramAutHom e ⟨σ, hσ⟩).weightEquiv x.toAdd := rfl

/-- `δ` on `T_G`, on `O(T_G) = k[X^*(T_G)]`. -/
def liuTGAut : D ⟶ D :=
  _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k (liuWeightAut e hσ))

include hτ in
/-- `δ` preserves the root lattice `Q ⊂ X^*(T_G)`. -/
theorem liuWeightAut_mem {x : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)} (hx : x ∈ actualRootLattice U) :
    liuWeightAut e hσ x ∈ actualRootLattice U := by
  rw [show liuWeightAut e hσ x = Multiplicative.ofAdd (liuWeightAut e hσ x).toAdd from rfl,
    mem_actualRootLattice_iff e, liuWeightAut_apply, actualDiagramAutHom_weightEquiv_apply]
  rw [show x = Multiplicative.ofAdd x.toAdd from rfl, mem_actualRootLattice_iff e] at hx
  exact comp_symm_mem_rootLattice (ν := ν) hσ hτ hx

/-- `δ` on `X^*(Z(G)) = X/Q`. -/
def liuCenterChar : ActualCenterCharacters U →* ActualCenterCharacters U :=
  QuotientGroup.map _ _ (liuWeightAut e hσ) fun _ hx ↦ liuWeightAut_mem e ν hσ hτ hx

/-- `δ` on `Z(G)`, on `O(Z(G)) ≅ k[X/Q]`. -/
def liuCenterAut : centerAlgebra G ⟶ centerAlgebra G :=
  (eZ).hom ≫ _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k
    (liuCenterChar e ν hσ hτ)) ≫ (eZ).inv

/-- `τ` on `X^*(𝔾ₘ^m) = ℤ^m`: `ε_k ↦ ε_{τ k}`. -/
def liuPermChar (τ : Equiv.Perm (Fin m)) :
    Multiplicative (ULift.{u} (Fin m) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin m) →₀ ℤ) :=
  AddMonoidHom.toMultiplicative
    (Finsupp.domCongr (Equiv.ulift.trans (τ.trans Equiv.ulift.symm))).toAddMonoidHom

/-- `τ` acting on `𝔾ₘ^m` by permuting the coordinates. -/
def liuTorusPerm (τ : Equiv.Perm (Fin m)) : liuTorus (k := k) m ⟶ liuTorus m :=
  _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k (liuPermChar τ))

theorem liuCoordEquiv_liuPermChar (w : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) :
    liuCoordEquiv m (liuPermChar τ w).toAdd = liuCoordEquiv m w.toAdd ∘ τ.symm := by
  funext j
  simp [liuPermChar, liuCoordEquiv_apply, Finsupp.domCongr_apply, Equiv.ulift]

include hτ in
/-- **`ϖ_{ν (τ k)} = δ ϖ_{ν k}`**: the selected weights are permuted compatibly. -/
theorem liuWeights_comp_liuPermChar :
    (liuWeights (selectedWeights e ν)).comp (liuPermChar τ) =
      (liuWeightAut e hσ).comp (liuWeights (selectedWeights e ν)) := by
  refine MonoidHom.ext fun w ↦ ?_
  apply (Multiplicative.toAdd).injective
  apply e.weightEquiv.injective
  change e.weightEquiv (liuWeights (selectedWeights e ν) (liuPermChar τ w)).toAdd =
    e.weightEquiv (liuWeightAut e hσ (liuWeights (selectedWeights e ν) w)).toAdd
  rw [liuWeightAut_apply, actualDiagramAutHom_weightEquiv_apply,
    show liuPermChar τ w = Multiplicative.ofAdd (liuPermChar τ w).toAdd from rfl,
    weightEquiv_liuWeights, liuCoordEquiv_liuPermChar,
    show w = Multiplicative.ofAdd w.toAdd from rfl, weightEquiv_liuWeights]
  exact weightMap_comp_symm hτ _

theorem liuTGAut_comp_restriction :
    liuTGAut e hσ ≫ actualCenterTorusRestriction U hred =
      actualCenterTorusRestriction U hred ≫ liuCenterAut e ν hσ hτ := by
  unfold actualCenterTorusRestriction liuCenterAut liuTGAut
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← _root_.CommHopfAlgCat.ofHom_comp, ← Category.assoc,
    ← _root_.CommHopfAlgCat.ofHom_comp, ← MonoidAlgebra.mapDomainBialgHom_comp,
    ← MonoidAlgebra.mapDomainBialgHom_comp]
  rfl

/-- `G_m^m ⟶ Z(G)` (the graph `χ`) is `liuGraph`; `δ` on `Z(G)` is compatible with `τ`. -/
theorem liuGraph_compat :
    liuTorusPerm τ ≫ liuGraph G U hred (selectedWeights e ν) =
      liuGraph G U hred (selectedWeights e ν) ≫ liuCenterAut e ν hσ hτ := by
  unfold liuGraph actualWeightGraph selectedWeightGraph liuCenterAut liuTorusPerm
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, ← _root_.CommHopfAlgCat.ofHom_comp, ← Category.assoc,
    ← _root_.CommHopfAlgCat.ofHom_comp, ← MonoidAlgebra.mapDomainBialgHom_comp,
    ← MonoidAlgebra.mapDomainBialgHom_comp]
  congr 3
  refine MonoidHom.ext fun w ↦ ?_
  have h := congrArg (fun f ↦ (QuotientGroup.mk' (actualRootLattice U)) (f w))
    (liuWeights_comp_liuPermChar e ν hσ hτ)
  simp only [MonoidHom.comp_apply] at h
  simp only [MonoidHom.comp_apply, invMonoidHom_apply, h, map_inv]
  rfl

/-- On characters of `T_J`, `liuDeltaX` is `deltaOn` in the coordinates of type `t`. -/
theorem liuCharacterEquiv_liuDeltaX (a : Additive (LiuTorusCharacters G U hred (selectedWeights e ν))) :
    liuCharacterEquiv e ν (liuDeltaX e ν hσ hτ a) = deltaOn hσ hτ (liuCharacterEquiv e ν a) := by
  simp only [liuDeltaX, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

/-- **`T_G × 𝔾ₘ^m → T_J` is `δ`-equivariant**, `δ` acting on `T_J` by `liuDeltaTJ`
(`Lemma11_1DeltaTorusS.lean`) and on `T_G × 𝔾ₘ^m` by `liuTGAut × τ`. -/
theorem liuDeltaTJ_comp_projection :
    liuDeltaTJ e ν hσ hτ ≫
        centralEnlargementTorusProjection G (liuTorus m) (liuGraph G U hred (selectedWeights e ν)) U =
      centralEnlargementTorusProjection G (liuTorus m) (liuGraph G U hred (selectedWeights e ν)) U ≫
        productMap _ (liuTorus m) (liuTGAut e hσ) (liuTorusPerm τ) := by
  rw [← cancel_epi (liuTJIso e ν).inv]
  apply _root_.CommHopfAlgCat.hom_ext
  apply MonoidAlgebra.bialgHom_ext
  · intro l
    obtain ⟨a, rfl⟩ := (liuTorusCharactersEquiv G U hred _).surjective l
    simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
    rw [liuTJIso_inv_single]
    have h1 := liuDeltaTJ_val e ν hσ hτ (Additive.ofMul a)
    change liuTJPullback G U hred _ ((liuDeltaTJ e ν hσ hτ).hom (Additive.ofMul a).toMul.val) =
      (productMap _ (liuTorus m) (liuTGAut e hσ) (liuTorusPerm τ)).hom
        (liuTJPullback G U hred _ (Additive.ofMul a).toMul.val)
    rw [h1, pullback_liuCharacterEquiv, pullback_liuCharacterEquiv, prodCharacter, prodCharacter,
      productMap_tmul, liuCharacterEquiv_liuDeltaX]
    rw [deltaOn_apply]
    erw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.mapDomainBialgHom_single]
    congr 2
    · apply (Multiplicative.toAdd).injective
      apply e.weightEquiv.injective
      change _ = e.weightEquiv (liuWeightAut e hσ _).toAdd
      rw [liuWeightAut_apply, actualDiagramAutHom_weightEquiv_apply]
      simp
    · apply (Multiplicative.toAdd).injective
      apply (liuCoordEquiv m).injective
      change _ = liuCoordEquiv m (liuPermChar τ _).toAdd
      rw [liuCoordEquiv_liuPermChar]
      simp
  · exact Subsingleton.elim _ _

local notation "TJ" => liuTJ G U hred (selectedWeights e ν)

/-- `δ` on `T_J` commutes with the centre restriction `O(T_J) → O(𝔾ₘ^m)`, `δ` acting on `𝔾ₘ^m`
by `τ`. -/
theorem liuDeltaTJ_comp_liuCenterRestriction :
    liuDeltaTJ e ν hσ hτ ≫ liuCenterRestriction G U hred (selectedWeights e ν) =
      liuCenterRestriction G U hred (selectedWeights e ν) ≫ liuTorusPerm τ := by
  rw [liuCenterRestriction, ← Category.assoc, liuDeltaTJ_comp_projection, Category.assoc,
    Category.assoc]
  congr 1
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  exact Algebra.TensorProduct.ext' fun x y ↦ by simp [productMap]

theorem liuSIdeal_map_le :
    (liuSIdeal e ν).map (liuDeltaTJ e ν hσ hτ).hom ≤ liuSIdeal e ν := by
  rw [← HopfIdeal.toIdeal_le_toIdeal, HopfIdeal.map_toIdeal, map_liuSIdeal_liuDeltaTJ]

/-- **`δ` on `S`**: `liuDeltaTJ` preserves the ideal of `S` (`map_liuSIdeal_liuDeltaTJ`), so it
induces an endomorphism of `O(S)`, the restriction of `δ` to `S`. -/
def liuDeltaS : liuS e ν ⟶ liuS e ν :=
  _root_.CommHopfAlgCat.quotientMap _ _ (liuDeltaTJ e ν hσ hτ) (liuSIdeal_map_le e ν hσ hτ)

theorem mkQuotient_comp_liuDeltaS :
    _root_.CommHopfAlgCat.mkQuotient TJ (liuSIdeal e ν) ≫ liuDeltaS e ν hσ hτ =
      liuDeltaTJ e ν hσ hτ ≫ _root_.CommHopfAlgCat.mkQuotient TJ (liuSIdeal e ν) :=
  _root_.CommHopfAlgCat.mkQuotient_comp_quotientMap _ _ _ _

/-- **`T_J = S × 𝔾ₘ^m` is `Δ`-equivariant as group schemes** (Liu v3, Lemma 11.1(2), p. 147):
the multiplication isomorphism `S × 𝔾ₘ^m ≅ T_J` intertwines `δ` on `T_J` with `δ|_S × τ`. -/
theorem liuDeltaTJ_comp_liuTJProductIso :
    liuDeltaTJ e ν hσ hτ ≫ (liuTJProductIso e ν).hom =
      (liuTJProductIso e ν).hom ≫ productMap (liuS e ν) (liuTorus m) (liuDeltaS e ν hσ hτ)
        (liuTorusPerm τ) := by
  apply _root_.CommHopfAlgCat.hom_ext
  refine BialgHom.ext fun x ↦ ?_
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  rw [liuTJProductIso_hom_apply, liuTJProductIso_hom_apply]
  have h1 := congrArg (fun f ↦ (_root_.CommHopfAlgCat.Hom.hom f).toLinearMap)
    (mkQuotient_comp_liuDeltaS e ν hσ hτ)
  have h2 := congrArg (fun f ↦ (_root_.CommHopfAlgCat.Hom.hom f).toLinearMap)
    (liuDeltaTJ_comp_liuCenterRestriction e ν hσ hτ)
  simp only [_root_.CommHopfAlgCat.hom_comp] at h1 h2
  rw [show Coalgebra.comul (R := k) ((liuDeltaTJ e ν hσ hτ).hom x) =
      TensorProduct.map (liuDeltaTJ e ν hσ hτ).hom.toLinearMap
        (liuDeltaTJ e ν hσ hτ).hom.toLinearMap (Coalgebra.comul (R := k) x) from
    (CoalgHomClass.map_comp_comul_apply _ _).symm]
  change _ = TensorProduct.map (liuDeltaS e ν hσ hτ).hom.toLinearMap
    (liuTorusPerm τ).hom.toLinearMap (TensorProduct.map _ _ _)
  rw [TensorProduct.map_map, TensorProduct.map_map]
  exact congrArg (fun f ↦ f (Coalgebra.comul (R := k) x)) (congrArg₂ TensorProduct.map h1.symm h2)

variable {φ : G ⟶ G} (hφ : φ ≫ U.coordinateMap = U.coordinateMap ≫ liuTGAut e hσ)
include hτ hφ

/-- **`δ` maps `Z(G)` to itself**, acting there by `liuCenterAut`. -/
theorem liuCenterAut_compat :
    φ ≫ _root_.CommHopfAlgCat.mkQuotient G (TauCeti.CommHopfAlgCat.centerDefiningIdeal G) =
      _root_.CommHopfAlgCat.mkQuotient G (TauCeti.CommHopfAlgCat.centerDefiningIdeal G) ≫
        liuCenterAut e ν hσ hτ := by
  rw [← actualCenterTorusRestriction_comp U hred, ← Category.assoc, hφ, Category.assoc,
    liuTGAut_comp_restriction, Category.assoc]

/-- **`δ × τ` preserves the central graph** `{(z, (ϖ_{ν k}(z)⁻¹)_k)} ⊂ G × 𝔾ₘ^m`. -/
theorem liuDelta_map_centralGraphIdeal_le :
    (centralGraphIdeal G (liuTorus m) (liuGraph G U hred (selectedWeights e ν))).map
        (productMap G (liuTorus m) φ (liuTorusPerm τ)).hom ≤
      centralGraphIdeal G (liuTorus m) (liuGraph G U hred (selectedWeights e ν)) :=
  map_centralGraphIdeal_le _ (productMap_comp_centralGraphMap _ _ _ _
    (liuCenterAut_compat e ν hσ hτ hφ) (liuGraph_compat e ν hσ hτ))

/-- **`δ` acting on `J = (G × 𝔾ₘ^m)/Z(G)`** (Liu v3, Lemma 11.1, p. 146), on `O(J)`: induced by
`φ × τ` on `G × 𝔾ₘ^m`. -/
def liuDeltaJ : liuJ G U hred (selectedWeights e ν) ⟶ liuJ G U hred (selectedWeights e ν) :=
  centralEnlargementMap _ φ (liuTorusPerm τ) (liuDelta_map_centralGraphIdeal_le e ν hσ hτ hφ)

/-- `G × 𝔾ₘ^m → J` is `δ`-equivariant. -/
theorem liuDeltaJ_comp_projection :
    liuDeltaJ e ν hσ hτ hφ ≫ centralEnlargementProjection _ _ _ =
      centralEnlargementProjection _ _ _ ≫ productMap G (liuTorus m) φ (liuTorusPerm τ) :=
  centralEnlargementMap_comp_projection _

/-- **`G ⊂ J` is `δ`-equivariant.** -/
theorem liuDeltaJ_comp_left :
    liuDeltaJ e ν hσ hτ hφ ≫ liuJLeft G U hred (selectedWeights e ν) =
      liuJLeft G U hred (selectedWeights e ν) ≫ φ :=
  centralEnlargementMap_comp_left _

/-- **`𝔾ₘ^m ⊂ J` is `δ`-equivariant**, `δ` acting on `𝔾ₘ^m` by `τ`. -/
theorem liuDeltaJ_comp_right :
    liuDeltaJ e ν hσ hτ hφ ≫ liuJRight G U hred (selectedWeights e ν) =
      liuJRight G U hred (selectedWeights e ν) ≫ liuTorusPerm τ :=
  centralEnlargementMap_comp_right _

/-- `T_G × 𝔾ₘ^m → J` is `δ`-equivariant. -/
theorem liuDeltaJ_comp_torusRestriction :
    liuDeltaJ e ν hσ hτ hφ ≫ centralEnlargementTorusRestriction _ _ _ U =
      centralEnlargementTorusRestriction _ _ _ U ≫
        productMap _ (liuTorus m) (liuTGAut e hσ) (liuTorusPerm τ) :=
  centralEnlargementMap_comp_torusRestriction _ U hφ

/-- **`δ` on `J` preserves `T_J`, acting there by `liuDeltaTJ`**: `T_J ⊂ J` is `δ`-equivariant.
Hence (`liuDeltaTJ_val`) `δ` acts on `X^*(T_J)` by `liuDeltaX`, which is `deltaOn` in the
coordinates of type `t`, the action underlying `liuDeltaAutHom` (`liuSLatticeEquiv_liuDelta`). -/
theorem liuDeltaJ_comp_torusInclusion :
    liuDeltaJ e ν hσ hτ hφ ≫ centralEnlargementTorusInclusion _ _ _ U =
      centralEnlargementTorusInclusion _ _ _ U ≫ liuDeltaTJ e ν hσ hτ := by
  have : Mono (centralEnlargementTorusProjection G (liuTorus m)
      (liuGraph G U hred (selectedWeights e ν)) U) :=
    ConcreteCategory.mono_of_injective _ (liuTJPullback_injective G U hred _)
  rw [← cancel_mono (centralEnlargementTorusProjection G (liuTorus m)
      (liuGraph G U hred (selectedWeights e ν)) U), Category.assoc, Category.assoc,
    centralEnlargementTorus_factor, liuDeltaTJ_comp_projection, ← Category.assoc,
    centralEnlargementTorus_factor]
  exact liuDeltaJ_comp_torusRestriction e ν hσ hτ hφ

/-- **`δ` preserves `T_J` and `S`**: the Hopf ideals of `T_J ⊂ J` and of `S ⊂ T_J` are mapped
into themselves. -/
theorem liuDeltaJ_preserves_torus_and_S :
    (HopfIdeal.kerOfSurjective (centralEnlargementTorusInclusion G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U).hom
        (centralEnlargementTorusInclusion_surjective _ _ _ U)).map (liuDeltaJ e ν hσ hτ hφ).hom ≤
      HopfIdeal.kerOfSurjective (centralEnlargementTorusInclusion G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U).hom
        (centralEnlargementTorusInclusion_surjective _ _ _ U) ∧
    (liuSIdeal e ν).map (liuDeltaTJ e ν hσ hτ).hom ≤ liuSIdeal e ν := by
  refine ⟨?_, liuSIdeal_map_le e ν hσ hτ⟩
  rw [HopfIdeal.map_le_iff]
  intro x hx
  rw [HopfIdeal.mem_kerOfSurjective] at hx ⊢
  have h := congrArg (fun f ↦ _root_.CommHopfAlgCat.Hom.hom f x)
    (liuDeltaJ_comp_torusInclusion e ν hσ hτ hφ)
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at h
  rw [h, hx, map_zero]

end
end LiuV3

#print axioms LiuV3.Lemma11_1Lattice.comp_symm_mem_rootLattice
#print axioms LiuV3.Lemma11_1Lattice.weightMap_comp_symm
#print axioms LiuV3.liuWeightAut_mem
#print axioms LiuV3.liuWeights_comp_liuPermChar
#print axioms LiuV3.liuGraph_compat
#print axioms LiuV3.liuDeltaTJ_comp_projection
#print axioms LiuV3.liuDeltaTJ_comp_liuCenterRestriction
#print axioms LiuV3.liuDeltaS
#print axioms LiuV3.liuDeltaTJ_comp_liuTJProductIso
#print axioms LiuV3.liuCenterAut_compat
#print axioms LiuV3.liuDelta_map_centralGraphIdeal_le
#print axioms LiuV3.liuDeltaJ
#print axioms LiuV3.liuDeltaJ_comp_left
#print axioms LiuV3.liuDeltaJ_comp_right
#print axioms LiuV3.liuDeltaJ_comp_torusInclusion
#print axioms LiuV3.liuDeltaJ_preserves_torus_and_S
