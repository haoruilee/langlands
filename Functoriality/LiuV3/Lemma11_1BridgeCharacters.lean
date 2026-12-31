/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1Bridge
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike
import TauCeti.Algebra.Bialgebra.GroupLike.Map

/-! # Liu v3, Lemma 11.1(2), p. 147: the character group of the actual torus `T_J`

`T_J ⊂ J = (G × G_m^m)/Z(G)` is the image of `T_G × G_m^m` (`centralEnlargementTorusAlgebra`;
it is a split maximal torus of `J`, `Lemma11_1Part1.split`). Its character group is
`X^*(T_J) := GroupLike k O(T_J)`, the group-like elements of its coordinate Hopf algebra
(= homomorphisms `T_J → G_m`).

* `liuTorusCharactersEquiv`: `X^*(T_J) ≃ L`, where `L ⊆ X^*(T_G) × ℤ^m` is the group of characters
  of `T_G × G_m^m` trivial on `Z(G)`; `pullback_liuTorusCharactersEquiv`: this is pulling back
  a character along `T_G × G_m^m → T_J`. Intrinsic to `G`; no Dynkin type is used.
* `liuCharacterEquiv e ν`: for `G` of type `t` (`e : PinnedSimplyConnectedOfType …`) and
  `ϖ_i = selectedWeights e ν`, `X^*(T_J) ≃ characterLattice t ht ν`, the lattice model of
  `Lemma11_1Lattice.lean`. -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k] (G : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k G]
  {r : ℕ} (U : SplitMaximalTorus k G r)
  (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  {m : ℕ} (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ))

/-- `T_J`, the image of `T_G × G_m^m` in `J` (coordinate Hopf algebra). -/
abbrev liuTJ := centralEnlargementTorusAlgebra G (liuTorus (k := k) m) (liuGraph G U hred ϖ) U

/-- `X^*(T_J)`: the characters of `T_J`, i.e. the group-like elements of `O(T_J)`. -/
abbrev LiuTorusCharacters := GroupLike k (liuTJ G U hred ϖ)

/-- The character of `T_G × G_m^m` with weights `(x, w) ∈ X^*(T_G) × ℤ^m`, as an element of
`O(T_G × G_m^m) = k[X] ⊗ k[ℤ^m]`. -/
def prodCharacter (x : ULift.{u} (Fin r) →₀ ℤ) (w : ULift.{u} (Fin m) →₀ ℤ) :
    productAlgebra (maximalTorusCoordinate (k := k) (r := r)) (liuTorus (k := k) m) :=
  (MonoidAlgebra.single (Multiplicative.ofAdd x) 1 : MonoidAlgebra k _) ⊗ₜ[k]
    (MonoidAlgebra.single (Multiplicative.ofAdd w) 1 : MonoidAlgebra k _)

/-- Pull back a function on `T_J` to `T_G × G_m^m`. This map is injective (`T_J` is the image). -/
abbrev liuTJPullback :=
  (centralEnlargementTorusProjection G (liuTorus (k := k) m) (liuGraph G U hred ϖ) U).hom

/-- `X^*(T_J) ≃ L`, `L` the characters of `T_G × G_m^m` trivial on the graph of `Z(G)`. -/
def liuTorusCharactersEquiv :
    LiuTorusCharacters G U hred ϖ ≃* ActualEnlargementCharacters U (liuWeights ϖ) :=
  (BialgEquiv.mapGroupLike (_root_.CommHopfAlgCat.ofIso
    (actualEnlargementTorusCharacterIso U hred (liuWeights ϖ)))).trans
    (MonoidAlgebra.groupLikeEquiv (R := k))

/-- **`liuTorusCharactersEquiv` is pullback along `T_G × G_m^m → T_J`.** A character `a` of
`T_J` pulls back to the character of `T_G × G_m^m` with weights `liuTorusCharactersEquiv a`. -/
theorem pullback_liuTorusCharactersEquiv (a : LiuTorusCharacters G U hred ϖ) :
    liuTJPullback G U hred ϖ a.val =
      prodCharacter (liuTorusCharactersEquiv G U hred ϖ a).1.1.toAdd
        (liuTorusCharactersEquiv G U hred ϖ a).1.2.toAdd := by
  set iso := actualEnlargementTorusCharacterIso U hred (liuWeights ϖ)
  have hcomp := actualEnlargementTorusCharacterIso_comp U hred (liuWeights ϖ)
  have h1 : iso.hom.hom a.val =
      MonoidAlgebra.single (liuTorusCharactersEquiv G U hred ϖ a) 1 := by
    have := (MonoidAlgebra.groupLikeEquiv_apply_eq_iff k (BialgEquiv.mapGroupLike
      (_root_.CommHopfAlgCat.ofIso iso) a) (liuTorusCharactersEquiv G U hred ϖ a)).mp rfl
    exact this
  have h2 : liuTJPullback G U hred ϖ a.val =
      (actualAnnihilatorCoordinateMap U (liuWeights ϖ)).hom (iso.hom.hom a.val) :=
    (DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom hcomp) a.val).symm
  rw [h2, h1]
  change (MonoidAlgebra.prodTensorBialgEquiv k)
    (MonoidAlgebra.mapDomainBialgHom k (actualGraphCharacterRestriction U (liuWeights ϖ)).ker.subtype
      (MonoidAlgebra.single _ 1)) = _
  rw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.prodTensorBialgEquiv_single]
  rfl

/-- A character of `T_J` is determined by its pullback to `T_G × G_m^m`. -/
theorem liuTJPullback_injective : Function.Injective (liuTJPullback G U hred ϖ) :=
  CommHopfAlgCat.imageι_injective _

variable {G U hred} {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)

/-- `L ⊆ X^*(T_G) × ℤ^m`, in the coordinates of type `t`, is the lattice model's
`characterLattice`: `(x, w) ∈ L ↔ e(x) - ∑ w_k ϖ_{ν k} ∈ Q`. -/
theorem mem_actualEnlargementCharacters_iff
    (p : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) × Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) :
    p ∈ ActualEnlargementCharacters U (liuWeights (selectedWeights e ν)) ↔
      (e.weightEquiv p.1.toAdd, liuCoordEquiv m p.2.toAdd) ∈ characterLattice t ht ν := by
  change (actualGraphCharacterRestriction U _ p = 1) ↔
    e.weightEquiv p.1.toAdd - weightMap t ν (liuCoordEquiv m p.2.toAdd) ∈ rootLattice t ht
  rw [← weightEquiv_liuWeights e ν p.2.toAdd, ← map_sub, ← mem_actualRootLattice_iff e]
  simp only [actualGraphCharacterRestriction, mul_apply, MonoidHom.coe_comp,
    Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, invMonoidHom_apply,
    QuotientGroup.mk'_apply, mul_inv_eq_one, QuotientGroup.eq]
  simp only [ofAdd_sub, ofAdd_toAdd, div_eq_mul_inv]
  rw [← Subgroup.inv_mem_iff, mul_inv_rev, inv_inv, mul_comm]

/-- `L ≃ characterLattice t ht ν`, `(x, w) ↦ (e(x), w)`. -/
def actualEnlargementCharactersEquiv :
    Additive (ActualEnlargementCharacters U (liuWeights (selectedWeights e ν))) ≃+
      characterLattice t ht ν where
  toFun p := ⟨(e.weightEquiv p.toMul.1.1.toAdd, liuCoordEquiv m p.toMul.1.2.toAdd),
    (mem_actualEnlargementCharacters_iff e ν _).1 p.toMul.2⟩
  invFun q := Additive.ofMul ⟨(Multiplicative.ofAdd (e.weightEquiv.symm q.1.1),
      Multiplicative.ofAdd ((liuCoordEquiv m).symm q.1.2)),
    (mem_actualEnlargementCharacters_iff e ν _).2 (by simp only [toAdd_ofAdd, LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; exact q.2)⟩
  left_inv p := by
    apply Additive.toMul.injective; apply Subtype.ext; simp
  right_inv q := by
    apply Subtype.ext; simp
  map_add' p q := by
    apply Subtype.ext
    change (e.weightEquiv (p.toMul.1.1.toAdd + q.toMul.1.1.toAdd),
      liuCoordEquiv m (p.toMul.1.2.toAdd + q.toMul.1.2.toAdd)) = _
    simp only [map_add]; rfl

/-- **`X^*(T_J) ≃ characterLattice t ht ν`** for `G` of type `t` and `ϖ_i = selectedWeights e ν`:
the actual character group of `T_J` is the lattice model of Liu v3, Lemma 11.1(2), p. 147. -/
def liuCharacterEquiv :
    Additive (LiuTorusCharacters G U hred (selectedWeights e ν)) ≃+ characterLattice t ht ν :=
  (MulEquiv.toAdditive (liuTorusCharactersEquiv G U hred _)).trans
    (actualEnlargementCharactersEquiv e ν)

/-- **The pullback of a character of `T_J`, in the coordinates of type `t`**: if
`liuCharacterEquiv e ν a = (μ, w)`, then `a` pulls back to the character `(e⁻¹ μ, w)` of
`T_G × G_m^m`. This characterizes `liuCharacterEquiv` (`liuTJPullback_injective`). -/
theorem pullback_liuCharacterEquiv (a : Additive (LiuTorusCharacters G U hred (selectedWeights e ν))) :
    liuTJPullback G U hred _ a.toMul.val =
      prodCharacter (e.weightEquiv.symm (liuCharacterEquiv e ν a).1.1)
        ((liuCoordEquiv m).symm (liuCharacterEquiv e ν a).1.2) := by
  rw [pullback_liuTorusCharactersEquiv]
  simp [liuCharacterEquiv, actualEnlargementCharactersEquiv]

end
end LiuV3

#print axioms LiuV3.pullback_liuTorusCharactersEquiv
#print axioms LiuV3.liuTJPullback_injective
#print axioms LiuV3.mem_actualEnlargementCharacters_iff
#print axioms LiuV3.liuCharacterEquiv
#print axioms LiuV3.pullback_liuCharacterEquiv
