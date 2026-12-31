/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DualGroupRootData
import Functoriality.LiuV3.Lemma11_1DualGroupActual
import Functoriality.Group.AbsoluteRootDatum

/-!
# Liu v3, Lemma 11.1(4), p. 147-148: absolute root data of `G` and `J`, and `Ĵ_der` simply connected

> (4) The dual group `Ĵ` has a simply connected derived group [...]

The upstream dual group `DualGroup D` (`Functoriality/Dual/Basic.lean`) of a group with absolute
root datum `D` is a pinned complex group whose based root datum is the dual of `D`: its characters
are `Y`, and its roots are the coroots of `D`. So its cocharacters are `X` and its coroot span is
the root span of `D`, and "`Ĵ` has a simply connected derived group" is the condition of upstream
`HasSimplyConnectedDerivedGroup` for the dual root datum `D.rootDatum.flip`: `X ⧸ ℤΦ^∨(Ĵ)` is
torsion-free.

* `absoluteRootDataG`, `absoluteRootDataJ`: absolute root data of the actual `G` and of the actual
  `J = liuJ G U hred ϖ = (G × 𝔾ₘ^m)/Z(G)` (`Lemma11_1Geometry.lean`), from their split maximal tori,
  over any field of any characteristic (`absoluteRootDataOfSplit`).
* `lemma11_1_part4_dual_simplyConnected`: for **every** absolute root datum `D` of `J` (so for the
  dual group `Ĵ` of every choice of data, `DualGroup D`), the dual root datum has torsion-free
  `X ⧸ ℤΦ^∨`.

**Not formalized** (see the report): the morphism of root data `D_J → D_G` induced by `G ⊂ J`, so
neither the pinned homomorphism `Ĵ → Ĝ` over it (upstream `DualGroup.pinnedHom` once `f` is given),
nor its surjectivity, nor its kernel.
-/

open TauCeti CategoryTheory

namespace LiuV3

variable {k : Type} [Field k] {G : _root_.CommHopfAlgCat.{0} k} [Algebra.FiniteType k G]
  {r m : ℕ} {ϖ : Fin m → (ULift.{0} (Fin r) →₀ ℤ)}

/-- A base of the root datum of a split maximal torus. -/
private theorem nonempty_base {H : FiniteTypeCommHopfAlgCat.{0, 0} k} {n : ℕ}
    (hH : reductiveCommHopfAlgProperty k H) (S : SplitMaximalTorus k H.obj n) :
    Nonempty (Functoriality.SplitMaximalTorus.rootDatum hH S).Base := by
  have := Functoriality.SplitMaximalTorus.isReduced_rootDatum hH S
  have := (Derivation.finite_nontrivialAdjointWeights S.coordinateMap.hom).to_subtype
  exact RootPairing.nonempty_base_int _

/-- **The absolute root datum of `G`**, from its split maximal torus `U`. -/
noncomputable def absoluteRootDataG (U : SplitMaximalTorus k G r)
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)) :=
  absoluteRootDataOfSplit (G := FiniteTypeCommHopfAlgCat.of k G) U hG.reductive
    (nonempty_base hG.reductive U).some

/-- **The absolute root datum of `J`**, from a split maximal torus `S` of `J` (by Lemma 11.1(1) there
is one of rank `r + m`, `Lemma11_1Part1.split`). -/
noncomputable def absoluteRootDataJ (U : SplitMaximalTorus k G r)
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)) (hgen : LiuGenerates G U ϖ)
    {r' : ℕ} (S : SplitMaximalTorus k (liuJ G U hG.reductive ϖ) r') :=
  absoluteRootDataOfSplit (G := FiniteTypeCommHopfAlgCat.of k (liuJ G U hG.reductive ϖ)) S
    (lemma11_1_part1_of_semisimple U hG hgen).reductive
    (nonempty_base (lemma11_1_part1_of_semisimple U hG hgen).reductive S).some

/-- An isomorphism of root data identifies the quotients of the weights by the root spans. -/
private theorem isTorsionFree_quotient_rootSpan_congr {ι ι' X Y X' Y' : Type*} [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'}
    (e : P.Equiv P') (h : Module.IsTorsionFree ℤ (X ⧸ P.rootSpan ℤ)) :
    Module.IsTorsionFree ℤ (X' ⧸ P'.rootSpan ℤ) := by
  have hmap : (P.rootSpan ℤ).map e.weightEquiv.toLinearMap = P'.rootSpan ℤ := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.indexEquiv i, (RootPairing.Hom.root_weightMap_apply P P' i e.toHom).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨e.indexEquiv.symm j, by
        simpa using RootPairing.Hom.root_weightMap_apply P P' (e.indexEquiv.symm j) e.toHom⟩
  let l := Submodule.Quotient.equiv _ _ e.weightEquiv hmap
  exact l.symm.injective.moduleIsTorsionFree l.symm (map_smul l.symm)

/-- **Liu v3, Lemma 11.1(4), p. 148: the dual group `Ĵ` has a simply connected derived group.** For
every absolute root datum `D` of the actual group `J`, the dual root datum `D.rootDatum.flip` (the
based root datum of the dual group `Ĵ = DualGroup D`) has torsion-free quotient of its cocharacters
`X` by its coroot span. Hypotheses: those of Lemma 11.1(1) (`lemma11_1_part1_of_semisimple`). -/
theorem lemma11_1_part4_dual_simplyConnected (U : SplitMaximalTorus k G r)
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)) (hgen : LiuGenerates G U ϖ)
    {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k (liuJ G U hG.reductive ϖ)) ι X Y) :
    Module.IsTorsionFree ℤ (X ⧸ D.rootDatum.flip.corootSpan ℤ) := by
  obtain ⟨S, -⟩ := (lemma11_1_part1_of_semisimple U hG hgen).split
  obtain ⟨e, -⟩ := Functoriality.exists_equiv_rootDatum (absoluteRootDataJ U hG hgen S) D
  exact isTorsionFree_quotient_rootSpan_congr e (isTorsionFree_quotient_corootSpan_dual_actual U hG hgen S)

end LiuV3

#print axioms LiuV3.absoluteRootDataOfSplit
#print axioms LiuV3.absoluteRootDataG
#print axioms LiuV3.absoluteRootDataJ
#print axioms LiuV3.lemma11_1_part4_dual_simplyConnected
