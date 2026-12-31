/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1TorusS
import Functoriality.LiuV3.Lemma11_1DeltaLattice

/-! # Liu v3, Lemma 11.1(2), p. 147: `Δ` preserves the subtorus `S ⊂ T_J`

For a diagram symmetry `σ` of `t` and the permutation `τ` of the `Δ`-stable `m` with
`ν (τ k) = σ (ν k)`, `deltaOn` is an automorphism of `X^*(T_J)`. Since `T_J` is a split torus, it
induces an automorphism of the group scheme `T_J`: on `O(T_J) ≅ k[X^*(T_J)]` it is the Hopf algebra
automorphism `liuDeltaTJ` with `liuDeltaTJ χ = δ χ` on characters (`liuDeltaTJ_val`). It sends the
generators `χ_j − 1` of the ideal of `S = ⋂_j ker χ_j` (`liuSIdeal_toIdeal`) to the generators
`χ_{τ j} − 1`, so it maps the ideal of `S` onto itself (`map_liuSIdeal_liuDeltaTJ`): **`Δ` preserves
`S`**. The action of `Δ` on `J` itself, from an action on `G` compatible with `T_G`, is
constructed in `Lemma11_1DeltaGroup.lean` (`liuDeltaJ`, `liuDeltaJAut`); it restricts to
`liuDeltaTJ` on `T_J` (`liuDeltaJ_comp_torusInclusion`). -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank) {σ : Equiv.Perm (Fin t.rank)} {τ : Equiv.Perm (Fin m)}
  (hσ : σ ∈ t.diagramSymmetry) (hτ : ∀ k, ν (τ k) = σ (ν k))

local notation "TJ" => liuTJ G U hred (selectedWeights e ν)
local notation "XJ" => Additive (LiuTorusCharacters G U hred (selectedWeights e ν))
local notation "LJ" => ActualEnlargementCharacters U (liuWeights (selectedWeights e ν))

/-- `δ` on the actual character group `X^*(T_J)`, transported from `deltaOn`. -/
def liuDeltaX : XJ ≃+ XJ :=
  ((liuCharacterEquiv e ν).trans (deltaEquiv hσ hτ).toAddEquiv).trans (liuCharacterEquiv e ν).symm

theorem liuDeltaX_liuCharacterBasis (j : Fin t.rank ⊕ Fin m) :
    liuDeltaX e ν hσ hτ (liuCharacterBasis e ν j) = liuCharacterBasis e ν (j.map σ τ) := by
  apply (liuCharacterEquiv e ν).injective
  change liuCharacterEquiv e ν ((liuCharacterEquiv e ν).symm
    (deltaOn hσ hτ (liuCharacterEquiv e ν (liuCharacterBasis e ν j)))) = _
  rw [AddEquiv.apply_symm_apply, liuCharacterEquiv_liuCharacterBasis,
    liuCharacterEquiv_liuCharacterBasis, deltaOn_characterBasis]

/-- `δ` on the weights `L` of `T_J`. -/
def liuDeltaL : LJ →* LJ :=
  (liuTorusCharactersEquiv G U hred _).toMonoidHom.comp
    ((MulEquiv.toAdditive.symm (liuDeltaX e ν hσ hτ)).toMonoidHom.comp
      (liuTorusCharactersEquiv G U hred _).symm.toMonoidHom)

/-- **`δ` acting on the torus `T_J`**: the Hopf algebra endomorphism of `O(T_J) ≅ k[L]` induced by
`δ` on characters. -/
def liuDeltaTJ : TJ ⟶ TJ :=
  (liuTJIso e ν).hom ≫ _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k
    (liuDeltaL e ν hσ hτ)) ≫ (liuTJIso e ν).inv

/-- `liuDeltaTJ` sends a character `a` of `T_J` to `δ a`. -/
theorem liuDeltaTJ_val (a : XJ) :
    (liuDeltaTJ e ν hσ hτ).hom a.toMul.val = (liuDeltaX e ν hσ hτ a).toMul.val := by
  change (liuTJIso e ν).inv.hom (MonoidAlgebra.mapDomainBialgHom k (liuDeltaL e ν hσ hτ)
    ((liuTJIso e ν).hom.hom a.toMul.val)) = _
  rw [liuTJIso_hom_val, MonoidAlgebra.mapDomainBialgHom_single]
  have : liuDeltaL e ν hσ hτ (liuTorusCharactersEquiv G U hred _ a.toMul) =
      liuTorusCharactersEquiv G U hred _ (liuDeltaX e ν hσ hτ a).toMul := by
    change liuTorusCharactersEquiv G U hred _ (Additive.toMul (liuDeltaX e ν hσ hτ
      (Additive.ofMul ((liuTorusCharactersEquiv G U hred _).symm
        (liuTorusCharactersEquiv G U hred _ a.toMul))))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [this, liuTJIso_inv_single]

/-- **`Δ` preserves `S`** (Liu v3, Lemma 11.1(2), p. 147): `δ` maps the ideal of
`S = ⋂_j ker χ_j ⊂ T_J` onto itself, since it permutes the generators `χ_j − 1`. -/
theorem map_liuSIdeal_liuDeltaTJ :
    (liuSIdeal e ν).toIdeal.map (liuDeltaTJ e ν hσ hτ).hom = (liuSIdeal e ν).toIdeal := by
  rw [liuSIdeal_toIdeal, Ideal.map_span, ← Set.range_comp]
  congr 1
  have h (j : Fin m) : (liuDeltaTJ e ν hσ hτ).hom ((liuCharacterBasis e ν (.inr j)).toMul.val - 1) =
      (liuCharacterBasis e ν (.inr (τ j))).toMul.val - 1 := by
    rw [map_sub, map_one, liuDeltaTJ_val, liuDeltaX_liuCharacterBasis, Sum.map_inr]
  ext x
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨τ j, (h j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨τ.symm j, (h _).trans (by rw [Equiv.apply_symm_apply])⟩

end
end LiuV3

#print axioms LiuV3.liuDeltaX
#print axioms LiuV3.liuDeltaX_liuCharacterBasis
#print axioms LiuV3.liuDeltaTJ
#print axioms LiuV3.liuDeltaTJ_val
#print axioms LiuV3.map_liuSIdeal_liuDeltaTJ
