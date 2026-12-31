/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DeltaGroup

/-! # Liu v3, Lemma 11.1, p. 146: the action of `Δ` on `J`

The paper's hypothesis "`Δ` is a group of pinned automorphisms of `G`, acting on `𝔾ₘ^m` by
permuting coordinates", as **input**:
* `Δ ≤ t.diagramSymmetry` (the diagram permutation of each pinned automorphism), and
  `τΔ : Δ →* Perm (Fin m)` with `ν (τΔ δ k) = δ (ν k)` (`m` is `Δ`-stable);
* `φΔ : Δ →* Aut G`, `δ` acting on `O(G)` by `f ↦ f ∘ δ⁻¹` (a left action on functions, so a group
  homomorphism with `Aut`'s multiplication `(a * b).hom = b.hom ≫ a.hom`);
* `hφΔ`: each `φΔ δ` preserves `T_G` and acts on `X^*(T_G)` by `actualDiagramAutHom e δ`.

**`hφΔ` is weaker than "`Δ` acts by pinned automorphisms"**: the pinning (root groups) is not
used, only the compatibility `hφΔ` of `φΔ δ` with `T_G` and the diagram automorphism of `δ`.

Constructed: `liuDeltaJAut : Δ →* Aut J`, **the action of `Δ` on `J` by group-scheme
automorphisms** (`liuDeltaJAut_hom` identifies `δ` with `liuDeltaJ`, so the equivariance statements
of `Lemma11_1DeltaGroup.lean` apply). -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)

theorem liuTorusPerm_mul (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    liuTorusPerm (k := k) (τ₁ * τ₂) = liuTorusPerm τ₂ ≫ liuTorusPerm τ₁ := by
  rw [liuTorusPerm, liuTorusPerm, liuTorusPerm, ← _root_.CommHopfAlgCat.ofHom_comp,
    ← MonoidAlgebra.mapDomainBialgHom_comp]
  congr 2
  refine MonoidHom.ext fun w ↦ ?_
  apply Multiplicative.toAdd.injective
  ext j
  simp [liuPermChar, Finsupp.domCongr_apply, Equiv.ulift, Equiv.Perm.mul_def]

theorem liuTorusPerm_one : liuTorusPerm (k := k) (1 : Equiv.Perm (Fin m)) = 𝟙 _ := by
  rw [liuTorusPerm, show (liuPermChar (1 : Equiv.Perm (Fin m)) :
      Multiplicative (ULift.{u} (Fin m) →₀ ℤ) →* _) = MonoidHom.id _ from
    MonoidHom.ext fun w ↦ by
      apply Multiplicative.toAdd.injective
      ext j
      simp [liuPermChar, Finsupp.domCongr_apply, Equiv.ulift, Equiv.Perm.one_def],
    MonoidAlgebra.mapDomainBialgHom_id]
  rfl

variable (Δ : Subgroup (Equiv.Perm (Fin t.rank))) (hΔ : Δ ≤ t.diagramSymmetry)
  (τΔ : Δ →* Equiv.Perm (Fin m)) (hτΔ : ∀ (δ : Δ) k, ν (τΔ δ k) = (δ : Equiv.Perm (Fin t.rank)) (ν k))
  (φΔ : Δ →* Aut G)
  (hφΔ : ∀ δ : Δ, (φΔ δ).asIso.hom ≫ U.coordinateMap = U.coordinateMap ≫ liuTGAut e (hΔ δ.2))

local notation "J" => liuJ G U hred (selectedWeights e ν)
local notation "π" => centralEnlargementProjection G (liuTorus m) (liuGraph G U hred (selectedWeights e ν))

/-- `δ ∈ Δ` acting on `J`. -/
def liuDeltaJAct (δ : Δ) : J ⟶ J := liuDeltaJ e ν (hΔ δ.2) (hτΔ δ) (hφΔ δ)

theorem liuDeltaJAct_comp_projection (δ : Δ) :
    liuDeltaJAct e ν Δ hΔ τΔ hτΔ φΔ hφΔ δ ≫ π =
      π ≫ productMap G (liuTorus m) (φΔ δ).asIso.hom (liuTorusPerm (τΔ δ)) :=
  liuDeltaJ_comp_projection _ _ _ _ _

theorem liuDeltaJAct_mul (δ δ' : Δ) :
    liuDeltaJAct e ν Δ hΔ τΔ hτΔ φΔ hφΔ (δ * δ') =
      liuDeltaJAct e ν Δ hΔ τΔ hτΔ φΔ hφΔ δ' ≫ liuDeltaJAct e ν Δ hΔ τΔ hτΔ φΔ hφΔ δ := by
  refine (centralEnlargementMap_unique (liuDelta_map_centralGraphIdeal_le e ν (hΔ (δ * δ').2)
    (hτΔ _) (hφΔ _)) _ ?_).symm
  rw [Category.assoc, liuDeltaJAct_comp_projection, ← Category.assoc,
    liuDeltaJAct_comp_projection, Category.assoc, productMap_comp, map_mul, map_mul,
    liuTorusPerm_mul]
  rfl

theorem liuDeltaJAct_one : liuDeltaJAct e ν Δ hΔ τΔ hτΔ φΔ hφΔ 1 = 𝟙 J := by
  refine centralEnlargementMap_eq_id _ ?_
  rw [liuDeltaJAct_comp_projection, map_one, map_one, liuTorusPerm_one]
  change π ≫ productMap G (liuTorus m) (𝟙 G) (𝟙 _) = π
  rw [productMap_id, Category.comp_id]

/-- **`Δ` acts on `J` by automorphisms of group schemes** (Liu v3, Lemma 11.1, p. 146): induced by
`φΔ` on `G` and the permutations `τΔ` on `𝔾ₘ^m`. -/
def liuDeltaJAut : Δ →* Aut J where
  toFun δ := .of
    { hom := liuDeltaJAct e ν Δ hΔ τΔ hτΔ φΔ hφΔ δ
      inv := liuDeltaJAct e ν Δ hΔ τΔ hτΔ φΔ hφΔ δ⁻¹
      hom_inv_id := by
        rw [← liuDeltaJAct_mul, inv_mul_cancel, liuDeltaJAct_one]
      inv_hom_id := by
        rw [← liuDeltaJAct_mul, mul_inv_cancel, liuDeltaJAct_one] }
  map_one' := Aut.ext (Iso.ext (liuDeltaJAct_one e ν Δ hΔ τΔ hτΔ φΔ hφΔ))
  map_mul' δ δ' := Aut.ext (Iso.ext (liuDeltaJAct_mul e ν Δ hΔ τΔ hτΔ φΔ hφΔ δ δ'))

theorem liuDeltaJAut_hom (δ : Δ) :
    (liuDeltaJAut e ν Δ hΔ τΔ hτΔ φΔ hφΔ δ).asIso.hom = liuDeltaJ e ν (hΔ δ.2) (hτΔ δ) (hφΔ δ) :=
  rfl

end
end LiuV3

#print axioms LiuV3.liuTorusPerm_mul
#print axioms LiuV3.liuDeltaJAct_mul
#print axioms LiuV3.liuDeltaJAct_one
#print axioms LiuV3.liuDeltaJAut
#print axioms LiuV3.liuDeltaJAut_hom
