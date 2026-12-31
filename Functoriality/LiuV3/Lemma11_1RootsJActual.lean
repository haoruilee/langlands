/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1RootsJBase
import Functoriality.LiuV3.Lemma11_1ActualAssembly

/-! # Liu v3, Lemma 11.1(1), p. 147: roots and simple roots of the actual root datum of `J`

For `G` split simple simply connected pinned of type `t` and `m` with the paper's generation
hypothesis (the setting of `lemma11_1_actual`), `J` is reductive with a split maximal torus `S` of
rank `r + m` cut out by `T_J` (`Lemma11_1Part1`), and the roots of the actual root datum
`rootDatum hJ S` of `J` are exactly the characters whose pullback to `T_G × G_m^m` is `(α, 0)`, `α` a
root of `G`; the images of the simple roots of `G` satisfy the root conditions of a base of `J`
(`liuRootBase`). The coroots of `J` are those of `G` (`toLinearMap_coroot_liuJ`,
`Lemma11_1RootsJCorootEq.lean`), and are primitive (`isPrimitive_coroot_liuJ`,
`Lemma11_1RootsJCorootActual.lean`). -/
namespace LiuV3
open CategoryTheory TauCeti Derivation Lemma11_1Lattice
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)

/-- **Liu v3, Lemma 11.1(1), p. 147, roots of the actual `J`.** There is a split maximal torus `S`
of `J` of rank `r + m` cut out by `T_J`; for every such `S`, the roots of `(J, S)` are the
characters restricting to `(α, 0)` on `T_G × G_m^m`, `α` a root of `(G, T_G)`, and the roots of `J`
corresponding to a base of `G` are linearly independent with every root of `J` a non-negative or
non-positive integral combination of them. -/
theorem lemma11_1_rootsJ_actual (hgen : LiuGenerates G U (selectedWeights e ν)) :
    (∃ S : SplitMaximalTorus k (liuJ G U hred (selectedWeights e ν)) (r + m),
      S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U) ∧
    ∀ (S : SplitMaximalTorus k (liuJ G U hred (selectedWeights e ν)) (r + m))
      (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U),
      (∀ χ, χ ∈ Set.range (Functoriality.SplitMaximalTorus.rootDatum
          (lemma11_1_actual e ν hgen).part1.reductive S).root ↔
        ∃ α ∈ Set.range (Functoriality.SplitMaximalTorus.rootDatum hred U).root,
          liuTJPullback G U hred _ (liuSCharacter G U hred _ S hS (Multiplicative.ofAdd χ)).val =
            prodCharacter α 0) ∧
      ∀ b : (Functoriality.SplitMaximalTorus.rootDatum hred U).Base,
        let E := liuRootEquiv G U hred _ (semisimple_of_rootDatumEquiv e)
          (lemma11_1_actual e ν hgen).part1.reductive S hS
        LinearIndepOn ℤ (Functoriality.SplitMaximalTorus.rootDatum
            (lemma11_1_actual e ν hgen).part1.reductive S).root (E.symm '' (b.support : Set _)) ∧
          ∀ j, (Functoriality.SplitMaximalTorus.rootDatum
              (lemma11_1_actual e ν hgen).part1.reductive S).root j ∈
              AddSubmonoid.closure ((Functoriality.SplitMaximalTorus.rootDatum
                (lemma11_1_actual e ν hgen).part1.reductive S).root '' (E.symm '' (b.support : Set _))) ∨
            -(Functoriality.SplitMaximalTorus.rootDatum
              (lemma11_1_actual e ν hgen).part1.reductive S).root j ∈
              AddSubmonoid.closure ((Functoriality.SplitMaximalTorus.rootDatum
                (lemma11_1_actual e ν hgen).part1.reductive S).root '' (E.symm '' (b.support : Set _))) :=
  ⟨(lemma11_1_actual e ν hgen).part1.split, fun S hS ↦
    ⟨mem_range_rootDatum_root_liuJ G U hred _ (semisimple_of_rootDatumEquiv e) _ S hS,
      fun b ↦ liuRootBase G U hred _ (semisimple_of_rootDatumEquiv e) _ S hS b⟩⟩

end
end LiuV3

#print axioms LiuV3.lemma11_1_rootsJ_actual
