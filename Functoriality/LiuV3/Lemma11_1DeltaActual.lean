/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DeltaLattice
import Functoriality.LiuV3.Lemma11_1RootsJCorootActual
import Functoriality.LiuV3.Lemma11_1Actual

/-! # Liu v3, Lemma 11.1, pp. 146–148: `Δ` acting on the actual root data of `G` and `J`

Liu takes a group `Δ` of pinned automorphisms of `G` (`Δ = 1` in type `A_{2n}`), a `Δ`-stable `m`,
and lets `Δ` act on `𝔾ₘ^m` by permutations, hence on `J`. He uses `Δ` through the
characters and cocharacters: `Δ` permutes the simple roots and the `χ_i` (2), `T_J = S × 𝔾ₘ^m`
compatibly with `Δ` (2), and `κ` is fixed by `Δ` (3).

**This file is at the level of root data and character lattices only.** The actual `G` is
given by its root datum (`e : PinnedSimplyConnectedOfType U hred t ht`), not by a pinning of the
group scheme. So a pinned automorphism is represented by the automorphism it induces on the based
root datum, which is determined by its diagram permutation `σ`. Turning `σ` into an automorphism of
the group scheme `G`, and then of `J`, would need an isomorphism theorem for pinned groups in every
characteristic; upstream, `IsPinnedBy.exists_iso_of_addEquiv` is proved only over algebraically
closed fields of characteristic zero. Here `Δ` is a subgroup of `t.diagramSymmetry`, and
`τΔ : Δ →* Perm (Fin m)` with `ν ∘ τΔ δ = δ ∘ ν` is the `Δ`-stability of `m` together with the
permutation action on `𝔾ₘ^m`. The paper's hypothesis `Δ = 1` in type `A_{2n}` is not needed for these
statements, so it is not assumed.

* `actualDiagramAutHom e`: diagram symmetries act on the actual root datum of `(G, T_G)`, permuting
  the simple roots as `σ` does (`actualDiagramAut_simpleIndex`).
* `liuDeltaAutHom`: `Δ →* Aut(rootDatum hJ TJ)`, the action of `Δ` on the actual root datum of `J`,
  transported from the lattice model along `liuRootDatumEquivJ`. It is compatible with the
  restriction to `T_G` (`liuRootRestriction_liuDelta`) and acts on the `𝔾ₘ^m`-component by `τΔ`
  (`liuCenterCharRestriction_liuDelta`). It permutes the simple roots of `J` (`liuDelta_simpleIndex`)
  and the characters `χ_i` (`liuDelta_liuTJChi`). `T_J = S × 𝔾ₘ^m` compatibly with `Δ`
  (`restrictionEquiv_liuDelta`), and `κ` is fixed (`liuTJKappa_liuDelta`). -/
namespace LiuV3
open CategoryTheory TauCeti Derivation Lemma11_1Lattice Module
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)

local notation "PG" => Functoriality.SplitMaximalTorus.rootDatum hred U

/-- **Diagram symmetries act on the actual root datum of `(G, T_G)`**: the automorphism induced by
a pinned automorphism of `G` with diagram permutation `σ`, transported along `e`. -/
def actualDiagramAutHom : t.diagramSymmetry →* (PG).Aut :=
  (rootDatumAutCongr e).comp (DynkinType.diagramAutHom ht)

theorem actualDiagramAutHom_weightEquiv_apply (σ : t.diagramSymmetry)
    (x : ULift.{u} (Fin r) →₀ ℤ) :
    e.weightEquiv ((actualDiagramAutHom e σ).weightEquiv x) = e.weightEquiv x ∘ (σ : Equiv.Perm _).symm := by
  rw [actualDiagramAutHom, MonoidHom.comp_apply, rootDatumAutCongr_weightEquiv_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- The automorphism induced by `σ` maps the simple root `α_i` to `α_{σ i}`. -/
theorem actualDiagramAut_simpleIndex (σ : t.diagramSymmetry) (i : Fin t.rank) :
    (actualDiagramAutHom e σ).indexEquiv (actualSimpleIndex e i) =
      actualSimpleIndex e ((σ : Equiv.Perm _) i) := by
  rw [actualDiagramAutHom, MonoidHom.comp_apply, rootDatumAutCongr_indexEquiv_apply,
    actualSimpleIndex, Equiv.apply_symm_apply]
  change e.indexEquiv.symm (DynkinType.diagramRootPerm ht σ.2 (t.simpleIndex ht i)) = _
  rw [DynkinType.diagramRootPerm_simpleIndex]
  rfl

variable (ν : Fin m → Fin t.rank)
  (hJ : reductiveCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred (selectedWeights e ν))))
  (TJ : SplitMaximalTorus k (liuJ G U hred (selectedWeights e ν)) (r + m))
  (hTJ : TJ.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m)
    (liuGraph G U hred (selectedWeights e ν)) U)
  (Δ : Subgroup (Equiv.Perm (Fin t.rank))) (hΔ : Δ ≤ t.diagramSymmetry)
  (τΔ : Δ →* Equiv.Perm (Fin m)) (hτΔ : ∀ (δ : Δ) k, ν (τΔ δ k) = (δ : Equiv.Perm (Fin t.rank)) (ν k))

local notation "PJ" => Functoriality.SplitMaximalTorus.rootDatum hJ TJ
local notation "L" => liuSLatticeEquiv e ν TJ hTJ
local notation "E" => liuRootEquiv G U hred (selectedWeights e ν) (semisimple_of_rootDatumEquiv e) hJ TJ hTJ

/-- **`Δ` acting on the actual root datum of `J`** (Liu v3, Lemma 11.1, p. 146): the action of the
lattice model (`deltaAutJHom`), transported along `liuRootDatumEquivJ`. Root-datum level only. -/
def liuDeltaAutHom : Δ →* (PJ).Aut :=
  (rootDatumAutCongr (liuRootDatumEquivJ e ν hJ TJ hTJ)).comp (deltaAutJHom Δ hΔ τΔ hτΔ)

theorem liuSLatticeEquiv_liuDelta (δ : Δ) (x : ULift.{u} (Fin (r + m)) →₀ ℤ) :
    L ((liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv x) = deltaOn (hΔ δ.2) (hτΔ δ) (L x) := by
  have hL : (liuRootDatumEquivJ e ν hJ TJ hTJ).weightEquiv = L := LinearEquiv.ext fun _ ↦ rfl
  rw [liuDeltaAutHom, MonoidHom.comp_apply, rootDatumAutCongr_weightEquiv_apply, hL,
    LinearEquiv.apply_symm_apply]
  rfl

/-- **`G ⊂ J` is `Δ`-equivariant on characters**: restriction `X^*(T_J) → X^*(T_G)` intertwines `δ`
on `J` with the automorphism of `G` it induces. -/
theorem liuRootRestriction_liuDelta (δ : Δ) (x : ULift.{u} (Fin (r + m)) →₀ ℤ) :
    liuRootRestriction G U hred _ TJ hTJ ((liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv x) =
      (actualDiagramAutHom e ⟨δ, hΔ δ.2⟩).weightEquiv (liuRootRestriction G U hred _ TJ hTJ x) := by
  apply e.weightEquiv.injective
  rw [actualDiagramAutHom_weightEquiv_apply, ← liuSLatticeEquiv_apply_fst,
    liuSLatticeEquiv_liuDelta, deltaOn_apply, liuSLatticeEquiv_apply_fst]

/-- **`Δ` acts on the central `𝔾ₘ^m` by the permutation `τΔ`.** -/
theorem liuCenterCharRestriction_liuDelta (δ : Δ) (x : ULift.{u} (Fin (r + m)) →₀ ℤ) :
    liuCoordEquiv m (liuCenterCharRestriction G U hred _ TJ hTJ
      ((liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv x)) =
      liuCoordEquiv m (liuCenterCharRestriction G U hred _ TJ hTJ x) ∘ (τΔ δ).symm := by
  rw [← liuSLatticeEquiv_apply_snd, liuSLatticeEquiv_liuDelta, deltaOn_apply,
    liuSLatticeEquiv_apply_snd]

/-- **`Δ` permutes the simple roots of `J`** (Liu v3, Lemma 11.1(2), p. 147): the simple root of
`J` over `α_i` goes to the one over `α_{δ i}`. -/
theorem liuDelta_simpleIndex (δ : Δ) (i : Fin t.rank) :
    (liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).indexEquiv ((E).symm (actualSimpleIndex e i)) =
      (E).symm (actualSimpleIndex e ((δ : Equiv.Perm _) i)) := by
  rw [liuDeltaAutHom, MonoidHom.comp_apply, rootDatumAutCongr_indexEquiv_apply]
  change (E).symm (e.indexEquiv.symm (DynkinType.diagramRootPerm ht (hΔ δ.2)
    (e.indexEquiv ((E) ((E).symm (actualSimpleIndex e i)))))) = _
  rw [Equiv.apply_symm_apply, actualSimpleIndex, Equiv.apply_symm_apply,
    DynkinType.diagramRootPerm_simpleIndex]
  rfl

/-- **The action of `Δ` on the actual root datum of `J` is faithful**: a nontrivial `δ` moves some
simple root. -/
theorem liuDeltaAutHom_injective : Function.Injective (liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ) := by
  rw [injective_iff_map_eq_one]
  intro δ h
  refine Subtype.ext (Equiv.ext fun i ↦ ?_)
  have := liuDelta_simpleIndex e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ i
  rw [h] at this
  change (E).symm (actualSimpleIndex e i) = _ at this
  have h2 := (E).symm.injective this
  simp only [actualSimpleIndex, Equiv.apply_eq_iff_eq] at h2
  exact ((t.simpleIndex_injective ht) h2).symm

/-- The character `χ_j = (ϖ_j − n_j α_j, ε_j)` of the maximal torus `TJ` of `J`, as an element of
`X^*(TJ) = ℤ^{r+m}` (`pullback_liuTJChi` gives its pullback to `T_G × 𝔾ₘ^m`). -/
def liuTJChi (j : Fin m) : ULift.{u} (Fin (r + m)) →₀ ℤ :=
  (L).symm (characterBasis t ht ν (.inr j))

/-- **The defining property of `χ_j`**: its pullback to `T_G × 𝔾ₘ^m` is the character
`(ϖ_j − n_j α_j, ε_j)`, with `n_j = ⌈⟨ϖ_j, ϱ^∨⟩⌉` (`ceilRho_eq_ceil_actual`). -/
theorem pullback_liuTJChi (j : Fin m) :
    liuTJPullback G U hred _ (liuSCharacter G U hred _ TJ hTJ
        (Multiplicative.ofAdd (liuTJChi e ν TJ hTJ j))).val =
      prodCharacter (selectedWeights e ν j - ceilRho t ht ν j • actualSimpleRoot e (ν j))
        (Finsupp.single ⟨j⟩ 1) := by
  rw [pullback_liuSCharacter]
  change prodCharacter (liuRootRestriction G U hred _ TJ hTJ (liuTJChi e ν TJ hTJ j))
    (liuCenterCharRestriction G U hred _ TJ hTJ (liuTJChi e ν TJ hTJ j)) = _
  have hL : L (liuTJChi e ν TJ hTJ j) = characterBasis t ht ν (.inr j) :=
    LinearEquiv.apply_symm_apply _ _
  congr 1
  · apply e.weightEquiv.injective
    rw [← liuSLatticeEquiv_apply_fst, hL, coe_characterBasis_inr, map_sub, map_zsmul,
      selectedWeights, actualSimpleRoot, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  · apply (liuCoordEquiv m).injective
    rw [← liuSLatticeEquiv_apply_snd, hL, coe_characterBasis_inr, ← liuCoordEquiv_symm_single,
      AddEquiv.apply_symm_apply]
    rfl

/-- **`Δ` permutes the characters `χ_i`** (Liu v3, Lemma 11.1(2), p. 147). -/
theorem liuDelta_liuTJChi (δ : Δ) (j : Fin m) :
    (liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv (liuTJChi e ν TJ hTJ j) =
      liuTJChi e ν TJ hTJ (τΔ δ j) := by
  apply (L).injective
  rw [liuSLatticeEquiv_liuDelta, liuTJChi, liuTJChi, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, deltaOn_characterBasis, Sum.map_inr]

/-- **`T_J = TJ × 𝔾ₘ^m` compatibly with `Δ`** (Liu v3, Lemma 11.1(2), p. 147), in the coordinates
of the lattice model: the splitting intertwines `δ` with `Δ` on `X^*(S)` and `τΔ δ` on `ℤ^m`. -/
theorem restrictionEquiv_liuDelta (δ : Δ) (x : ULift.{u} (Fin (r + m)) →₀ ℤ) :
    restrictionEquiv t ht ν (L ((liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv x)) =
      (deltaOnS (hΔ δ.2) (hτΔ δ) (restrictionEquiv t ht ν (L x)).1,
        (restrictionEquiv t ht ν (L x)).2 ∘ (τΔ δ).symm) := by
  rw [liuSLatticeEquiv_liuDelta, restrictionEquiv_deltaOn]

/-- The cocharacter `κ` of Liu v3, Lemma 11.1(3), as a linear form on `X^*(TJ)`: `1` on the simple
roots and `0` on the `χ_j`, i.e. a cocharacter of `TJ` with values in `S = ⋂ ker χ_j`
(`liuTJKappa_root`, `liuTJKappa_chi`, `liuTJKappa_unique`). -/
def liuTJKappa : Module.Dual ℤ (ULift.{u} (Fin (r + m)) →₀ ℤ) :=
  kappa t ht ν ∘ₗ (L).toLinearMap

/-- **`κ` is fixed by `Δ`** (Liu v3, Lemma 11.1(3), p. 147). -/
theorem liuTJKappa_liuDelta (δ : Δ) (x : ULift.{u} (Fin (r + m)) →₀ ℤ) :
    liuTJKappa e ν TJ hTJ ((liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv x) =
      liuTJKappa e ν TJ hTJ x := by
  change kappa t ht ν (L _) = kappa t ht ν (L x)
  rw [liuSLatticeEquiv_liuDelta, kappa_deltaOn]

theorem liuSLatticeEquiv_root_simple (i : Fin t.rank) :
    L ((PJ).root ((E).symm (actualSimpleIndex e i))) = characterBasis t ht ν (.inl i) := by
  have := congrFun (liuRootDatumEquivJ e ν hJ TJ hTJ).root_weightMap ((E).symm (actualSimpleIndex e i))
  refine this.trans (Subtype.ext ?_)
  rw [coe_characterBasis_inl]
  change (rootJ t ht ν (e.indexEquiv ((E) ((E).symm (actualSimpleIndex e i)))) :
    (Fin t.rank → ℤ) × (Fin m → ℤ)) = _
  rw [Equiv.apply_symm_apply, actualSimpleIndex, Equiv.apply_symm_apply]
  rfl

/-- `⟨α_i, κ⟩ = 1` for the simple roots `α_i` of `J`. -/
theorem liuTJKappa_root (i : Fin t.rank) :
    liuTJKappa e ν TJ hTJ ((PJ).root ((E).symm (actualSimpleIndex e i))) = 1 := by
  change kappa t ht ν (L _) = 1
  rw [liuSLatticeEquiv_root_simple, kappa_inl]

/-- `⟨χ_j, κ⟩ = 0`: `κ` is a cocharacter of `S = ⋂ ker χ_j`. -/
theorem liuTJKappa_chi (j : Fin m) : liuTJKappa e ν TJ hTJ (liuTJChi e ν TJ hTJ j) = 0 := by
  change kappa t ht ν (L ((L).symm _)) = 0
  rw [LinearEquiv.apply_symm_apply, kappa_inr]

/-- **`κ` is unique** (Liu v3, Lemma 11.1(3), p. 147): a linear form on `X^*(TJ)` that is `1` on the
simple roots of `J` and `0` on the `χ_j` is `liuTJKappa`. -/
theorem liuTJKappa_unique (f : Module.Dual ℤ (ULift.{u} (Fin (r + m)) →₀ ℤ))
    (h₁ : ∀ i, f ((PJ).root ((E).symm (actualSimpleIndex e i))) = 1)
    (h₂ : ∀ j, f (liuTJChi e ν TJ hTJ j) = 0) : f = liuTJKappa e ν TJ hTJ := by
  have hf : f ∘ₗ (L).symm.toLinearMap = kappa t ht ν :=
    (existsUnique_kappa t ht ν).unique
      ⟨fun i ↦ by
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← liuSLatticeEquiv_root_simple e ν hJ TJ hTJ,
          LinearEquiv.symm_apply_apply]
        exact h₁ i,
       fun j ↦ h₂ j⟩
      ⟨kappa_inl t ht ν, kappa_inr t ht ν⟩
  refine LinearMap.ext fun x ↦ ?_
  change f x = kappa t ht ν (L x)
  rw [← hf, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

end
end LiuV3

#print axioms LiuV3.actualDiagramAutHom
#print axioms LiuV3.actualDiagramAutHom_weightEquiv_apply
#print axioms LiuV3.actualDiagramAut_simpleIndex
#print axioms LiuV3.liuDeltaAutHom
#print axioms LiuV3.liuSLatticeEquiv_liuDelta
#print axioms LiuV3.liuRootRestriction_liuDelta
#print axioms LiuV3.liuCenterCharRestriction_liuDelta
#print axioms LiuV3.liuDelta_simpleIndex
#print axioms LiuV3.liuDeltaAutHom_injective
#print axioms LiuV3.pullback_liuTJChi
#print axioms LiuV3.liuDelta_liuTJChi
#print axioms LiuV3.restrictionEquiv_liuDelta
#print axioms LiuV3.liuTJKappa_liuDelta
#print axioms LiuV3.liuSLatticeEquiv_root_simple
#print axioms LiuV3.liuTJKappa_root
#print axioms LiuV3.liuTJKappa_chi
#print axioms LiuV3.liuTJKappa_unique
