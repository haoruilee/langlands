/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DeltaGroupAction

/-! # Liu v3, Lemma 11.1, pp. 146–147: `Δ` on `J`, assembled

* `liuTJCharEquiv`: the canonical identification `X^*(liuTJ) ≃ X^*(TJ)` of the characters of the
  concrete torus `liuTJ = T_J` with those of a split maximal torus `TJ` of `J` cut out by the same
  ideal (`hTJ`): `X^*(liuTJ) ≃ L` (`liuTorusCharactersEquiv`) followed by `L ≃ X^*(TJ)`
  (`liuSCharEquiv`, induced by the unique isomorphism `O(liuTJ) ≅ O(TJ)` compatible with
  restriction from `O(J)`).
* `liuTJCharEquiv_liuDeltaX`: **the group-level action and the root-datum action agree**: under
  `liuTJCharEquiv`, `liuDeltaX δ` (the action of `δ` on `X^*(T_J)` induced by `liuDeltaJ`,
  `liuDeltaJ_comp_torusInclusion` and `liuDeltaTJ_val`) is `(liuDeltaAutHom δ).weightEquiv`
  (`Lemma11_1DeltaActual.lean`).
* `Lemma11_1DeltaGroup` and `lemma11_1_delta_group`: the bundle.

Hypotheses: those of `Lemma11_1DeltaGroupAction.lean`. **`hφΔ` is weaker than "`Δ` acts by pinned
automorphisms"**: only that `φΔ δ` preserves `T_G` and acts on `X^*(T_G)` by the diagram automorphism
of `δ` is used; the root groups of a pinning are never used. -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)
  (hJ : reductiveCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred (selectedWeights e ν))))
  (TJ : SplitMaximalTorus k (liuJ G U hred (selectedWeights e ν)) (r + m))
  (hTJ : TJ.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m)
    (liuGraph G U hred (selectedWeights e ν)) U)

local notation "XJ" => Additive (LiuTorusCharacters G U hred (selectedWeights e ν))

/-- The canonical identification `X^*(liuTJ) ≃ X^*(TJ)`. -/
def liuTJCharEquiv : XJ ≃+ (ULift.{u} (Fin (r + m)) →₀ ℤ) :=
  (MulEquiv.toAdditive (liuTorusCharactersEquiv G U hred _)).trans
    (MulEquiv.toAdditive (liuSCharEquiv G U hred (selectedWeights e ν) TJ hTJ))

/-- Under `liuTJCharEquiv`, `liuSLatticeEquiv` is `liuCharacterEquiv`. -/
theorem liuSLatticeEquiv_liuTJCharEquiv (a : XJ) :
    liuSLatticeEquiv e ν TJ hTJ (liuTJCharEquiv e ν TJ hTJ a) = liuCharacterEquiv e ν a := by
  change actualEnlargementCharactersEquiv e ν (Additive.ofMul
    ((liuSCharEquiv G U hred (selectedWeights e ν) TJ hTJ).symm
      (liuSCharEquiv G U hred (selectedWeights e ν) TJ hTJ
        (liuTorusCharactersEquiv G U hred _ a.toMul)))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

variable (Δ : Subgroup (Equiv.Perm (Fin t.rank))) (hΔ : Δ ≤ t.diagramSymmetry)
  (τΔ : Δ →* Equiv.Perm (Fin m)) (hτΔ : ∀ (δ : Δ) k, ν (τΔ δ k) = (δ : Equiv.Perm (Fin t.rank)) (ν k))

/-- **The action on characters of `T_J` induced by the group-level action is the root-datum action
`liuDeltaAutHom`.** -/
theorem liuTJCharEquiv_liuDeltaX (δ : Δ) (a : XJ) :
    liuTJCharEquiv e ν TJ hTJ (liuDeltaX e ν (hΔ δ.2) (hτΔ δ) a) =
      (liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv (liuTJCharEquiv e ν TJ hTJ a) := by
  apply (liuSLatticeEquiv e ν TJ hTJ).injective
  rw [liuSLatticeEquiv_liuDelta, liuSLatticeEquiv_liuTJCharEquiv, liuSLatticeEquiv_liuTJCharEquiv,
    liuCharacterEquiv_liuDeltaX]

variable (φΔ : Δ →* Aut G)
  (hφΔ : ∀ δ : Δ, (φΔ δ).asIso.hom ≫ U.coordinateMap = U.coordinateMap ≫ liuTGAut e (hΔ δ.2))

local notation "J" => liuJ G U hred (selectedWeights e ν)
local notation "ιT" => centralEnlargementTorusInclusion G (liuTorus m)
  (liuGraph G U hred (selectedWeights e ν)) U

/-- **Liu v3, Lemma 11.1, pp. 146–147, the `Δ`-clauses at group level.** For `Δ` acting on `G`
(`φΔ`, compatible with `T_G` and the diagram automorphisms, `hφΔ`) and on `𝔾ₘ^m` by `τΔ`:
`Δ` acts on `J` (`action`), `G ⊂ J` and `𝔾ₘ^m ⊂ J` are equivariant, `T_J` and `S` are preserved,
`T_J = S × 𝔾ₘ^m` is equivariant, and on `X^*(T_J)` the action is `liuDeltaAutHom` (`characters`,
via `liuTJCharEquiv`). -/
structure Lemma11_1DeltaGroup : Prop where
  /-- `Δ` acts on `J` by automorphisms of group schemes, restricting to `φΔ` on `G`, to `τΔ` on
  `𝔾ₘ^m`, and to `liuDeltaTJ` on `T_J`; it preserves `S`, and `T_J = S × 𝔾ₘ^m` equivariantly. -/
  action : ∃ A : Δ →* Aut J, ∀ δ : Δ,
    (A δ).asIso.hom ≫ liuJLeft G U hred (selectedWeights e ν) =
        liuJLeft G U hred (selectedWeights e ν) ≫ (φΔ δ).asIso.hom ∧
    (A δ).asIso.hom ≫ liuJRight G U hred (selectedWeights e ν) =
        liuJRight G U hred (selectedWeights e ν) ≫ liuTorusPerm (τΔ δ) ∧
    (A δ).asIso.hom ≫ ιT = ιT ≫ liuDeltaTJ e ν (hΔ δ.2) (hτΔ δ) ∧
    (HopfIdeal.kerOfSurjective (ιT).hom (centralEnlargementTorusInclusion_surjective _ _ _ U)).map
        (A δ).asIso.hom.hom ≤
      HopfIdeal.kerOfSurjective (ιT).hom (centralEnlargementTorusInclusion_surjective _ _ _ U) ∧
    (liuSIdeal e ν).map (liuDeltaTJ e ν (hΔ δ.2) (hτΔ δ)).hom ≤ liuSIdeal e ν ∧
    liuDeltaTJ e ν (hΔ δ.2) (hτΔ δ) ≫ (liuTJProductIso e ν).hom =
      (liuTJProductIso e ν).hom ≫ productMap (liuS e ν) (liuTorus m)
        (liuDeltaS e ν (hΔ δ.2) (hτΔ δ)) (liuTorusPerm (τΔ δ))
  /-- On characters, `liuDeltaTJ δ` is `liuDeltaX δ`, which is `liuDeltaAutHom δ` on `X^*(TJ)`. -/
  characters : ∀ (δ : Δ) (a : XJ),
    (liuDeltaTJ e ν (hΔ δ.2) (hτΔ δ)).hom a.toMul.val =
        (liuDeltaX e ν (hΔ δ.2) (hτΔ δ) a).toMul.val ∧
      liuTJCharEquiv e ν TJ hTJ (liuDeltaX e ν (hΔ δ.2) (hτΔ δ) a) =
        (liuDeltaAutHom e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ).weightEquiv (liuTJCharEquiv e ν TJ hTJ a)

include hφΔ in
theorem lemma11_1_delta_group :
    Lemma11_1DeltaGroup e ν hJ TJ hTJ Δ hΔ τΔ hτΔ φΔ where
  action := ⟨liuDeltaJAut e ν Δ hΔ τΔ hτΔ φΔ hφΔ, fun δ ↦
    ⟨liuDeltaJ_comp_left e ν (hΔ δ.2) (hτΔ δ) (hφΔ δ), liuDeltaJ_comp_right e ν (hΔ δ.2) (hτΔ δ) (hφΔ δ),
      liuDeltaJ_comp_torusInclusion e ν (hΔ δ.2) (hτΔ δ) (hφΔ δ),
      (liuDeltaJ_preserves_torus_and_S e ν (hΔ δ.2) (hτΔ δ) (hφΔ δ)).1,
      (liuDeltaJ_preserves_torus_and_S e ν (hΔ δ.2) (hτΔ δ) (hφΔ δ)).2,
      liuDeltaTJ_comp_liuTJProductIso e ν (hΔ δ.2) (hτΔ δ)⟩⟩
  characters δ a := ⟨liuDeltaTJ_val e ν (hΔ δ.2) (hτΔ δ) a, liuTJCharEquiv_liuDeltaX e ν hJ TJ hTJ Δ hΔ τΔ hτΔ δ a⟩

end
end LiuV3

#print axioms LiuV3.liuTJCharEquiv
#print axioms LiuV3.liuSLatticeEquiv_liuTJCharEquiv
#print axioms LiuV3.liuTJCharEquiv_liuDeltaX
#print axioms LiuV3.lemma11_1_delta_group
