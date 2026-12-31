/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DualGroupApplyDual
import Functoriality.LiuV3.Lemma11_1DualGroupKernelDim

/-!
# Liu v3, Lemma 11.1(4), p. 147-148: `dim A = #m` for the actual `Ĵ → Ĝ` (GROUP level)

> (4) ... The kernel `A` of `Ĵ → Ĝ` is a central torus with character group `X_*(J/G)`, and `dim A = #m`.

Setting and notation as in `Lemma11_1DualGroupApplyDual.lean` (`liuAbsJ`, `liuAbsG`, `liuAbsHom`).

## Main results

* `lemma11_1_part4_kernelDim`: the scheme-theoretic kernel `A` of every pinned `Ĵ → Ĝ` has `dim A = #m`.
* `lemma11_1_part4_kernel_le_torus_of`: `A ⊆ T̂_J` (target K2) from `PinnedHom.NormalCentralOfDimEq Jd`
  (`Lemma11_1DualGroupKernelDim.lean`), which holds by `DualGroup.normalCentralOfDimEq`
  (`Lemma11_1DualGroupKernelCentral.lean`; the unconditional statement is `lemma11_1_part4_kernel` there).

Hypotheses beyond the paper: `k : Type` (as upstream `DualGroup`); `hm` is the paper's generation hypothesis in
lattice form (as in `lemma11_1_part4_torusKernel`).
-/

set_option linter.unusedSectionVars false

namespace LiuV3

open CategoryTheory TauCeti Lemma11_1Lattice Module Functoriality Functoriality.DualGroup

variable {k : Type} [Field k] {G : _root_.CommHopfAlgCat.{0} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)
  (hJ : reductiveCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred (selectedWeights e ν))))
  (S : SplitMaximalTorus k (liuJ G U hred (selectedWeights e ν)) (r + m))
  (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m)
    (liuGraph G U hred (selectedWeights e ν)) U)

attribute [local instance] DualGroup.finiteType DualGroup.smooth

/-- **Liu v3, Lemma 11.1(4): `dim A = #m`** (GROUP level). For dual groups `Jd`, `Gd` of `J`, `G` and any pinned
homomorphism `φ : Ĵ → Ĝ` over `f`, the scheme-theoretic kernel `A` of `φ` has Krull dimension `#m`. -/
theorem lemma11_1_part4_kernelDim (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤)
    (Jd : DualGroup (liuAbsJ e ν hJ S hS)) (Gd : DualGroup (liuAbsG e))
    (φ : PinnedHom (liuAbsHom e ν hJ S hS) Jd Gd) :
    ringKrullDim (Jd.coord ⧸ (CommHopfAlgCat.kernelHopfIdeal φ.coordHom).toIdeal) = m := by
  rw [PinnedHom.ringKrullDim_kernel φ (liuDualHom_coweightMap_injective e ν hJ S hS),
    (lemma11_1_part4_torusKernel e ν hJ S hS hm Jd).2.2.2.1]

/-- **Liu v3, Lemma 11.1(4): `A ⊆ T̂_J`, from `NormalCentralOfDimEq`.** If `NormalCentralOfDimEq Jd` holds (a normal
closed subgroup of `Ĵ` containing a central closed subgroup of the same dimension is central), then the kernel of
every pinned `Ĵ → Ĝ` lies in the maximal torus of `Ĵ`; with `PinnedHom.isShortExact_of_le_kernel` this gives
`1 → D(C) → Ĵ → Ĝ → 1`. -/
theorem lemma11_1_part4_kernel_le_torus_of (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤)
    (Jd : DualGroup (liuAbsJ e ν hJ S hS)) (Gd : DualGroup (liuAbsG e))
    (hR : PinnedHom.NormalCentralOfDimEq Jd) :
    PinnedHom.KernelLeTorus (liuAbsHom e ν hJ S hS) Jd Gd := by
  have := (lemma11_1_part4_torusKernel e ν hJ S hS hm Jd).2.2.1
  exact PinnedHom.kernelLeTorus_of_normalCentralOfDimEq hR

end LiuV3

#print axioms LiuV3.lemma11_1_part4_kernelDim
#print axioms LiuV3.lemma11_1_part4_kernel_le_torus_of
