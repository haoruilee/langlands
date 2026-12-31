/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DualGroupRootData
import Functoriality.LiuV3.Lemma11_1DualGroupActual
import Functoriality.Group.AbsoluteRootDatum
import Functoriality.Group.ZExtension.RootDatum
import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# Liu v3, Lemma 11.1(4), p. 148: the root lattice of `J` is saturated, for every absolute root datum

ROOT-DATUM LEVEL. `absoluteRootDataJ` is an absolute root datum of the actual group
`J = liuJ G U hred ϖ = (G × 𝔾ₘ^m)/Z(G)` (`Lemma11_1Geometry.lean`), built from a split maximal
torus over any field (`absoluteRootDataOfSplit`). `lemma11_1_part4_rootSpan` says that for
**every** absolute root datum `D` of `J`, `X ⧸ ℤΦ(D)` is torsion-free. This is the root-datum input
of "`Ĵ` has a simply connected derived group"; the group-level statement about the complex group
`Ĵ = DualGroup D` is `lemma11_1_part4_dualGroup` in `Lemma11_1DualGroupSC.lean`.
-/

open TauCeti CategoryTheory

namespace LiuV3

variable {k : Type} [Field k] {G : _root_.CommHopfAlgCat.{0} k} [Algebra.FiniteType k G]
  {r m : ℕ} {ϖ : Fin m → (ULift.{0} (Fin r) →₀ ℤ)}

/-- **An absolute root datum of the actual `J`**, from a split maximal torus `S` of `J` (by
Lemma 11.1(1) there is one of rank `r + m`, `Lemma11_1Part1.split`). -/
noncomputable def absoluteRootDataJ (U : SplitMaximalTorus k G r)
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)) (hgen : LiuGenerates G U ϖ)
    {r' : ℕ} (S : SplitMaximalTorus k (liuJ G U hG.reductive ϖ) r') :=
  absoluteRootDataOfSplit (G := FiniteTypeCommHopfAlgCat.of k (liuJ G U hG.reductive ϖ)) S
    (lemma11_1_part1_of_semisimple U hG hgen).reductive
    (nonempty_base_rootDatum (G := FiniteTypeCommHopfAlgCat.of k (liuJ G U hG.reductive ϖ)) S
      (lemma11_1_part1_of_semisimple U hG hgen).reductive).some

/-- **Liu v3, Lemma 11.1(4), p. 148, root-datum input: `ℤΦ(J)` is saturated in `X*(T_J)`.** For
every absolute root datum `D` of the actual group `J`, `X ⧸ ℤΦ` is torsion-free (equivalently, the
dual root datum `D.rootDatum.flip` has torsion-free `X ⧸ ℤΦ^∨`). Hypotheses: those of Lemma 11.1(1)
(`lemma11_1_part1_of_semisimple`). -/
theorem lemma11_1_part4_rootSpan (U : SplitMaximalTorus k G r)
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)) (hgen : LiuGenerates G U ϖ)
    {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k (liuJ G U hG.reductive ϖ)) ι X Y) :
    Module.IsTorsionFree ℤ (X ⧸ D.rootDatum.rootSpan ℤ) := by
  obtain ⟨S, -⟩ := (lemma11_1_part1_of_semisimple U hG hgen).split
  obtain ⟨e, -⟩ := Functoriality.exists_equiv_rootDatum (absoluteRootDataJ U hG hgen S) D
  exact (Functoriality.isTorsionFree_quotient_corootSpan_congr e.flip).2
    (isTorsionFree_quotient_corootSpan_dual_actual U hG hgen S)

end LiuV3

#print axioms LiuV3.absoluteRootDataJ
#print axioms LiuV3.lemma11_1_part4_rootSpan
