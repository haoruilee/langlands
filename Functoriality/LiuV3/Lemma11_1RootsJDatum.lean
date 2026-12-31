/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1RootsJCount

/-! # Liu v3, Lemma 11.1(1), p. 147: the roots of the actual root datum of `J`

`J = (G × G_m^m)/Z(G)`, `S` a split maximal torus of `J` of rank `r + m` cut out by the image
`T_J` of `T_G × G_m^m` (`Lemma11_1Part1.split`), and `Functoriality.SplitMaximalTorus.rootDatum hJ S`
the root datum of `(J, S)`. A character `χ ∈ ℤ^{r+m} = X^*(S)` corresponds to the character
`liuSCharacter χ ∈ X^*(T_J) = GroupLike O(T_J)` (`LiuTorusCharacters`), via the unique isomorphism
`O(T_J) ≅ O(S)` compatible with restriction from `O(J)`.

* `mem_range_rootDatum_root_liuJ`: `χ` is a root of `(J, S)` iff its pullback to `T_G × G_m^m` is
  `(α, 0)` for a root `α` of `(G, T_G)`.
* `liuRootEquiv`: the bijection `Φ(J, S) ≃ Φ(G, T_G)`, `α_J ↦ α` with `α_J|_{T_G × G_m^m} = (α, 0)`.

Every characteristic. Hypotheses: `G` semisimple (the paper's `G` is simple), `J` reductive
(`Lemma11_1Part1.reductive`). The coroots are not treated here. -/
namespace LiuV3
open CategoryTheory TauCeti Derivation
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k] (G : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k G]
  {r : ℕ} (U : SplitMaximalTorus k G r)
  (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  {m : ℕ} (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ))
  {n : ℕ} (S : SplitMaximalTorus k (liuJ G U hred ϖ) n)
  (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m) (liuGraph G U hred ϖ) U)

/-- `X^*(S) = ℤ^n ≃ X^*(T_J)`: the character of `T_J` corresponding to a character of `S`. -/
def liuSCharacter :
    Multiplicative (ULift.{u} (Fin n) →₀ ℤ) ≃* LiuTorusCharacters G U hred ϖ :=
  (liuSCharEquiv G U hred ϖ S hS).symm.trans (liuTorusCharactersEquiv G U hred ϖ).symm

theorem pullback_liuSCharacter (χ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :
    liuTJPullback G U hred ϖ (liuSCharacter G U hred ϖ S hS χ).val =
      prodCharacter ((liuSCharEquiv G U hred ϖ S hS).symm χ).1.1.toAdd
        ((liuSCharEquiv G U hred ϖ S hS).symm χ).1.2.toAdd := by
  rw [pullback_liuTorusCharactersEquiv, liuSCharacter, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]

omit [Algebra.FiniteType k G] in
theorem prodCharacter_inj {x x' : ULift.{u} (Fin r) →₀ ℤ} {w w' : ULift.{u} (Fin m) →₀ ℤ} :
    prodCharacter (k := k) x w = prodCharacter x' w' ↔ x = x' ∧ w = w' := by
  have h (x : ULift.{u} (Fin r) →₀ ℤ) (w : ULift.{u} (Fin m) →₀ ℤ) : prodCharacter (k := k) x w =
      MonoidAlgebra.prodTensorBialgEquiv k (MonoidAlgebra.single
        (Multiplicative.ofAdd x, Multiplicative.ofAdd w) 1) :=
    by rw [MonoidAlgebra.prodTensorBialgEquiv_single]; rfl
  rw [h, h, EquivLike.apply_eq_iff_eq,
    (MonoidAlgebra.single_left_injective (one_ne_zero (α := k))).eq_iff, Prod.mk.injEq]
  exact and_congr Multiplicative.ofAdd.injective.eq_iff Multiplicative.ofAdd.injective.eq_iff

omit [Algebra.FiniteType k G] in
private theorem mem_range_root_iff {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {d : ℕ}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H d) (χ : ULift.{u} (Fin d) →₀ ℤ) :
    χ ∈ Set.range (Functoriality.SplitMaximalTorus.rootDatum hH T).root ↔
      Multiplicative.ofAdd χ ∈ nontrivialAdjointWeights T.coordinateMap.hom := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [Functoriality.SplitMaximalTorus.rootDatum_root]
    exact i.2
  · intro h
    exact ⟨⟨_, h⟩, by rw [Functoriality.SplitMaximalTorus.rootDatum_root]; rfl⟩

variable (hss : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred ϖ)))
  (S' : SplitMaximalTorus k (liuJ G U hred ϖ) (r + m))
  (hS' : S'.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m) (liuGraph G U hred ϖ) U)

include hss in
/-- **Liu v3, Lemma 11.1(1), p. 147: the roots of `(J, S)` are the roots of `(G, T_G)`.** A
character `χ` of `S` is a root of the actual root datum of `J` iff the corresponding character of
`T_J` pulls back to `(α, 0)` on `T_G × G_m^m` for a root `α` of the actual root datum of `G`. -/
theorem mem_range_rootDatum_root_liuJ (χ : ULift.{u} (Fin (r + m)) →₀ ℤ) :
    χ ∈ Set.range (Functoriality.SplitMaximalTorus.rootDatum hJ S').root ↔
      ∃ α ∈ Set.range (Functoriality.SplitMaximalTorus.rootDatum hred U).root,
        liuTJPullback G U hred ϖ (liuSCharacter G U hred ϖ S' hS' (Multiplicative.ofAdd χ)).val =
          prodCharacter α 0 := by
  rw [mem_range_root_iff hJ S', nontrivialAdjointWeights_coordinateMap_eq_image G U hred ϖ S' hS',
    nontrivialAdjointWeights_liuSigma G U hred ϖ hss hJ S' hS', pullback_liuSCharacter]
  have hmem {A : Set (ActualEnlargementCharacters U (liuWeights ϖ))} :
      Multiplicative.ofAdd χ ∈ liuSCharEquiv G U hred ϖ S' hS' '' A ↔
        (liuSCharEquiv G U hred ϖ S' hS').symm (Multiplicative.ofAdd χ) ∈ A :=
    ⟨fun ⟨l, hl, he⟩ ↦ by rw [← he, MulEquiv.symm_apply_apply]; exact hl,
      fun h ↦ ⟨_, h, MulEquiv.apply_symm_apply _ _⟩⟩
  rw [hmem]
  generalize (liuSCharEquiv G U hred ϖ S' hS').symm (Multiplicative.ofAdd χ) = l
  constructor
  · rintro ⟨h2, h1⟩
    refine ⟨l.1.1.toAdd, (mem_range_root_iff hred U _).2 h1, prodCharacter_inj.2 ⟨rfl, ?_⟩⟩
    rw [h2]
    rfl
  · rintro ⟨α, hα, he⟩
    obtain ⟨h1, h2⟩ := prodCharacter_inj.1 he
    refine ⟨Multiplicative.toAdd.injective h2, ?_⟩
    rw [mem_range_root_iff hred U, ← h1] at hα
    exact hα

include hss hJ in
/-- A root of `(J, S)` pulls back to `(α, 0)` with `α` a root of `(G, T_G)`. -/
theorem mem_of_mem_coordinateMap {i : Multiplicative (ULift.{u} (Fin (r + m)) →₀ ℤ)}
    (hi : i ∈ nontrivialAdjointWeights S'.coordinateMap.hom) :
    ((liuSCharEquiv G U hred ϖ S' hS').symm i).1.2 = 1 ∧
      ((liuSCharEquiv G U hred ϖ S' hS').symm i).1.1 ∈
        nontrivialAdjointWeights U.coordinateMap.hom := by
  rw [nontrivialAdjointWeights_coordinateMap_eq_image G U hred ϖ S' hS',
    nontrivialAdjointWeights_liuSigma G U hred ϖ hss hJ S' hS'] at hi
  obtain ⟨l, hl, rfl⟩ := hi
  rw [MulEquiv.symm_apply_apply]
  exact hl

/-- **The bijection `Φ(J, S) ≃ Φ(G, T_G)`**: a root of `J` restricts to `(α, 0)` on
`T_G × G_m^m` (`pullback_liuSCharacter_root`). -/
def liuRootEquiv :
    nontrivialAdjointWeights S'.coordinateMap.hom ≃ nontrivialAdjointWeights U.coordinateMap.hom :=
  Equiv.ofBijective (fun i ↦ ⟨((liuSCharEquiv G U hred ϖ S' hS').symm i.1).1.1,
      (mem_of_mem_coordinateMap G U hred ϖ hss hJ S' hS' i.2).2⟩) <| by
    constructor
    · intro i j h
      have h' := congrArg Subtype.val h
      refine Subtype.ext ((liuSCharEquiv G U hred ϖ S' hS').symm.injective (Subtype.ext
        (Prod.ext h' ?_)))
      exact (mem_of_mem_coordinateMap G U hred ϖ hss hJ S' hS' i.2).1.trans
        (mem_of_mem_coordinateMap G U hred ϖ hss hJ S' hS' j.2).1.symm
    · intro α
      obtain ⟨l, hl, he⟩ := exists_mem_nontrivialAdjointWeights_liuSigma G U hred ϖ hss α.2
      refine ⟨⟨liuSCharEquiv G U hred ϖ S' hS' l, ?_⟩, Subtype.ext ?_⟩
      · rw [nontrivialAdjointWeights_coordinateMap_eq_image G U hred ϖ S' hS']
        exact ⟨l, hl, rfl⟩
      · simp only [MulEquiv.symm_apply_apply, he]

/-- **A root `α_J` of `(J, S)` restricts to `(α, 0)` on `T_G × G_m^m`**, `α = liuRootEquiv α_J`. -/
theorem pullback_liuSCharacter_root (i : nontrivialAdjointWeights S'.coordinateMap.hom) :
    liuTJPullback G U hred ϖ (liuSCharacter G U hred ϖ S' hS'
        (Multiplicative.ofAdd ((Functoriality.SplitMaximalTorus.rootDatum hJ S').root i))).val =
      prodCharacter ((Functoriality.SplitMaximalTorus.rootDatum hred U).root
        (liuRootEquiv G U hred ϖ hss hJ S' hS' i)) 0 := by
  rw [Functoriality.SplitMaximalTorus.rootDatum_root, Functoriality.SplitMaximalTorus.rootDatum_root,
    pullback_liuSCharacter]
  exact prodCharacter_inj.2
    ⟨rfl, congrArg Multiplicative.toAdd (mem_of_mem_coordinateMap G U hred ϖ hss hJ S' hS' i.2).1⟩

end
end LiuV3

#print axioms LiuV3.pullback_liuSCharacter
#print axioms LiuV3.prodCharacter_inj
#print axioms LiuV3.mem_range_rootDatum_root_liuJ
#print axioms LiuV3.mem_of_mem_coordinateMap
#print axioms LiuV3.liuRootEquiv
#print axioms LiuV3.pullback_liuSCharacter_root
