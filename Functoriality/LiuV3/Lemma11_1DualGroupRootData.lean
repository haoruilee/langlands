/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.Group.SplitRootData
import Functoriality.Ported.TauCeti.SplitRootDatum
import Functoriality.Ported.TauCeti.WeylGroupBaseChange

/-!
# The absolute root datum of a split reductive group, over any field

Upstream `AbsoluteRootData.ofSplit` (`Functoriality/Group/SplitRootData.lean`) needs the simple
reflections to be induced by points over the base field, which upstream proves only over an
algebraically closed field. This file gives the absolute root datum of a reductive group `G` with a
split maximal torus `T` over an arbitrary field, with the root datum
`SplitMaximalTorus.rootDatum hG T` (`Functoriality/Ported/TauCeti/SplitRootDatum.lean`, any
characteristic): the reflections are taken over the algebraic closure
(`toMulAut_reflection_rootDatum_mem_weylGroup_baseChange`), which is what `AbsoluteRootData` asks.

The seven private helpers from `characterMulEquiv` to `characterMulEquiv_mem_iff`, which compare the
restriction to `T` over `F` and over `F̄`, are copies of private declarations of
`Functoriality/Group/SplitRootData.lean` (upstream keeps them private).
-/

open TauCeti CategoryTheory
open scoped TensorProduct

namespace LiuV3

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {r : ℕ}
  (T : SplitMaximalTorus F G.obj r)

/-- `ℤʳ` as the (multiplicative) characters of `T` over `F̄`. -/
private noncomputable def characterMulEquiv : Multiplicative (ULift.{0} (Fin r) →₀ ℤ) ≃*
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj T.definingIdeal) :=
  AddEquiv.toMultiplicativeLeft (Functoriality.SplitMaximalTorus.characterEquiv T).toAddEquiv

private theorem characterMulEquiv_ofAdd (m : ULift.{0} (Fin r) →₀ ℤ) :
    characterMulEquiv T (Multiplicative.ofAdd m) = (Functoriality.SplitMaximalTorus.characterEquiv T m).toMul :=
  rfl

private theorem coordinateIso_inv_coordinateMap (h : G.obj) :
    T.coordinateIso.inv.hom.hom (T.coordinateMap.hom h) = (CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom h := by
  have hh : T.coordinateIso.hom.hom.hom ((CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom h) =
      T.coordinateMap.hom h := congrArg (fun f ↦ f.hom.hom h) T.mkQuotient_comp_coordinateIso_hom
  rw [← hh]
  exact congrArg (fun f ↦ f.hom.hom ((CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom h))
    T.coordinateIso.hom_inv_id

private theorem liftGroupLike_characterMulEquiv (y : MonoidAlgebra F (Multiplicative (ULift.{0} (Fin r) →₀ ℤ))) :
    MonoidAlgebra.liftGroupLikeBialgHom (MonoidAlgebra.domCongr (AlgebraicClosure F) (AlgebraicClosure F)
      (characterMulEquiv T) (MonoidAlgebra.mapAlgHom _ (Algebra.ofId F (AlgebraicClosure F)) y)) =
      1 ⊗ₜ[F] T.coordinateIso.inv.hom.hom y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, TensorProduct.tmul_add]
  | single x a =>
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective x
    have ha : (MonoidAlgebra.single (Multiplicative.ofAdd m) a : MonoidAlgebra F _) =
        a • MonoidAlgebra.single (Multiplicative.ofAdd m) 1 := by simp
    rw [MonoidAlgebra.mapAlgHom_single, MonoidAlgebra.domCongr_single, GroupLike.liftGroupLikeBialgHom_single,
      characterMulEquiv_ofAdd, Functoriality.SplitMaximalTorus.val_characterEquiv, ha, map_smul,
      TensorProduct.tmul_smul, Algebra.ofId_apply, algebraMap_smul]
    rfl

variable (hT : Submodule.span (AlgebraicClosure F) (Set.range (GroupLike.val (R := AlgebraicClosure F)
  (A := AlgebraicClosure F ⊗[F] CommHopfAlgCat.quotient G.obj T.definingIdeal))) = ⊤)

private theorem characterRestriction_one_tmul (h : G.obj) :
    (CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom.characterRestriction hT (1 ⊗ₜ h) =
      MonoidAlgebra.domCongr (AlgebraicClosure F) (AlgebraicClosure F) (characterMulEquiv T)
        (MonoidAlgebra.mapAlgHom _ (Algebra.ofId F (AlgebraicClosure F)) (T.coordinateMap.hom h)) := by
  rw [BialgHom.characterRestriction_eq_iff, liftGroupLike_characterMulEquiv, coordinateIso_inv_coordinateMap]
  rfl

/-- Restriction to `T` over `F̄` is the restriction to the base change of `T`, up to the names of
the characters. -/
private theorem characterRestriction_eq :
    (CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom.characterRestriction hT =
      (MonoidAlgebra.domCongrBialgEquiv (AlgebraicClosure F) (AlgebraicClosure F)
        (characterMulEquiv T)).toBialgHom.comp (T.baseChange (AlgebraicClosure F)).coordinateMap.hom := by
  refine BialgHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, hy, hz, map_add]
  | tmul c h =>
    have hc : c ⊗ₜ[F] h = c • ((1 : AlgebraicClosure F) ⊗ₜ[F] h) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, characterRestriction_one_tmul]
    congr 1
    rw [BialgHom.comp_apply, SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul]
    rfl

/-- The roots of `T` over `F̄` are its roots over `F`. -/
private theorem characterMulEquiv_mem_iff (x : Multiplicative (ULift.{0} (Fin r) →₀ ℤ)) :
    characterMulEquiv T x ∈ Derivation.nontrivialAdjointWeights
        ((CommHopfAlgCat.mkQuotient G.obj T.definingIdeal).hom.characterRestriction hT) ↔
      x ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  rw [← T.nontrivialAdjointWeights_baseChange (AlgebraicClosure F), characterRestriction_eq,
    Derivation.mem_nontrivialAdjointWeights, Derivation.mem_nontrivialAdjointWeights,
    Derivation.adjointWeightSpace_domCongr]
  exact and_congr_left' (not_congr (map_eq_one_iff _ (characterMulEquiv T).injective))

omit hT in
private theorem span_groupLike : Submodule.span (AlgebraicClosure F) (Set.range (GroupLike.val
    (R := AlgebraicClosure F) (A := AlgebraicClosure F ⊗[F] CommHopfAlgCat.quotient G.obj T.definingIdeal))) = ⊤ :=
  ((T.isMaximalTorus_geometricFiber (AlgebraicClosure F)).of_baseChange_of_isAlgebraic.torus.multiplicativeType
    F _).span_groupLike_algebraicClosure_eq_top

variable (hG : reductiveCommHopfAlgProperty F G)

/-- **The absolute root datum of a reductive group with a split maximal torus `T`**, over any
field: the root datum is `SplitMaximalTorus.rootDatum hG T` on `X*(T) = ℤʳ`, with a base `b`. -/
noncomputable def absoluteRootDataOfSplit (b : (Functoriality.SplitMaximalTorus.rootDatum hG T).Base) :
    AbsoluteRootData G (Derivation.nontrivialAdjointWeights T.coordinateMap.hom) (ULift.{0} (Fin r) →₀ ℤ)
      (ULift.{0} (Fin r) → ℤ) where
  reductive := hG
  torus := T.definingIdeal
  isMaximalTorus_baseChange := T.isMaximalTorus_geometricFiber (AlgebraicClosure F)
  rootDatum := Functoriality.SplitMaximalTorus.rootDatum hG T
  isReduced := Functoriality.SplitMaximalTorus.isReduced_rootDatum hG T
  base := b
  characterEquiv := Functoriality.SplitMaximalTorus.characterEquiv T
  image_range_root := by
    ext χ
    obtain ⟨m, rfl⟩ := (Functoriality.SplitMaximalTorus.characterEquiv T).surjective χ
    rw [HopfIdeal.mem_absoluteRoots_iff, (Functoriality.SplitMaximalTorus.characterEquiv T).injective.mem_set_image]
    change _ ↔ characterMulEquiv T (Multiplicative.ofAdd m) ∈ _
    rw [characterMulEquiv_mem_iff T (span_groupLike T)]
    have hx := Set.ext_iff.mp (Functoriality.SplitMaximalTorus.range_ofAdd_rootDatum_root hG T)
      (Multiplicative.ofAdd m)
    refine Iff.trans ?_ hx
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Multiplicative.ofAdd hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Multiplicative.ofAdd.injective hi⟩⟩
  exists_reflection i := by
    have hw := Functoriality.SplitMaximalTorus.toMulAut_reflection_rootDatum_mem_weylGroup_baseChange hG T i
    rw [HopfIdeal.absoluteWeylGroup_def]
    refine ⟨_, Functoriality.BialgHom.conj_mem_weylGroup_domCongr _ _ (fun x ↦ DFunLike.congr_fun (characterRestriction_eq T (span_groupLike T)) x)
        hw, fun x ↦ ?_⟩
    have he' (y : ULift.{0} (Fin r) →₀ ℤ) :
        (Functoriality.SplitMaximalTorus.characterEquiv T y).toMul = characterMulEquiv T (Multiplicative.ofAdd y) :=
      rfl
    rw [he', he', MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply,
      ← RootPairing.Equiv.reflection_smul]
    rfl
  splittingField := ⊥
  split := by exact T.splitTorus_quotient.baseChange _

/-- The root datum of a split maximal torus has a base. -/
theorem nonempty_base_rootDatum :
    Nonempty (Functoriality.SplitMaximalTorus.rootDatum hG T).Base := by
  have := Functoriality.SplitMaximalTorus.isReduced_rootDatum hG T
  have := (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).to_subtype
  exact RootPairing.nonempty_base_int _

end LiuV3

#print axioms LiuV3.absoluteRootDataOfSplit
#print axioms LiuV3.nonempty_base_rootDatum
