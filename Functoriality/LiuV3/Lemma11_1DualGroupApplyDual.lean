/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DualGroupApply
import Functoriality.LiuV3.Lemma11_1DualGroupSurj
import Functoriality.LiuV3.Lemma11_1DualGroupKernel
import Functoriality.LiuV3.Lemma11_1ActualAssembly

/-!
# Liu v3, Lemma 11.1(4), p. 147-148: `Ĵ → Ĝ` for the actual groups (GROUP level)

> (4) The dual group `Ĵ` has a simply connected derived group, and `Ĵ → Ĝ` is surjective. The kernel `A` of
> `Ĵ → Ĝ` is a central torus with character group `X_*(J/G)`, and `dim A = #m`.

Here `G` is split simple simply connected pinned of type `t` (`e : PinnedSimplyConnectedOfType U hred t ht`), and `J`
is the actual group `liuJ G U hred ϖ = (G × 𝔾ₘ^m)/Z(G)` with `ϖ = selectedWeights e ν`. The absolute root data are
`liuAbsJ` (split maximal torus `S` of `J`, base `liuBaseJ`) and `liuAbsG` (torus `U`, base of the pinning), and
`liuAbsHom` is the morphism `f : Ψ(J) → Ψ(G)` of `Lemma11_1DualGroupApply.lean`. The dual of `G ⊂ J` is `Ĵ → Ĝ`: a
pinned homomorphism `PinnedHom f Jd Gd` (upstream naming `Ĝ → Ĥ` with `Ĝ := Ĵ`, `Ĥ := Ĝ`).

## Main results

* `lemma11_1_part4_surjective`: for any dual groups `Jd`, `Gd` there is a pinned homomorphism `Ĵ → Ĝ` over `f`, and
  each one is surjective (`ℂ[Ĝ] → ℂ[Ĵ]` injective) and faithfully flat (from `LiuV3.PinnedHom.injective_coordHom`).
* `lemma11_1_part4_torusKernel`: `1 → D(C) → T_Ĵ → T_Ĝ → 1` is exact with `C ≃ X_*(J/G)` free of rank `#m`; the image
  of `D(C)` in `Ĵ` is central and contained in the kernel of `Ĵ → Ĝ`.
* `lemma11_1_part4_actual`: the surjectivity and the rank statement from the paper's hypotheses alone (`hgen`), with
  `J` reductive and split by Lemma 11.1(1).

That the kernel of `Ĵ → Ĝ` is the central torus `D(C)` (`1 → D(C) → Ĵ → Ĝ → 1` exact) is `lemma11_1_part4_kernel`
(`Lemma11_1DualGroupKernelCentral.lean`); all of Lemma 11.1(4) is assembled in `lemma11_1_part4`
(`Lemma11_1DualGroupAssembly.lean`).
The simple connectedness of `Ĵ_der` is `lemma11_1_part4_dualGroup` (`Lemma11_1DualGroupSC.lean`).

Hypotheses beyond the paper: `k : Type` (universe 0, as upstream `DualGroup`).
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

/-- **The absolute root datum of the actual `J`** with the split maximal torus `S` and the base `liuBaseJ`. -/
noncomputable abbrev liuAbsJ :=
  absoluteRootDataOfSplit (G := FiniteTypeCommHopfAlgCat.of k (liuJ G U hred (selectedWeights e ν))) S hJ
    (liuBaseJ e ν hJ S hS)

/-- **The absolute root datum of the actual `G`** with the split maximal torus `U` and the base of the pinning. -/
noncomputable abbrev liuAbsG :=
  absoluteRootDataOfSplit (G := FiniteTypeCommHopfAlgCat.of k G) U hred (liuBaseG e)

/-- `f : Ψ(J) → Ψ(G)`, as a morphism between the root data of `liuAbsJ` and `liuAbsG`. -/
noncomputable abbrev liuAbsHom : (liuAbsJ e ν hJ S hS).rootDatum.Hom (liuAbsG e).rootDatum :=
  liuDualHom e ν hJ S hS

/-- **Liu v3, Lemma 11.1(4): `Ĵ → Ĝ` exists and is surjective** (GROUP level). For any dual groups `Jd` of `J` and
`Gd` of `G` there is a pinned homomorphism `Ĵ → Ĝ` over `f` (upstream `DualGroup.nonempty_pinnedHom`; it is unique,
`PinnedHom.subsingleton`), and every such homomorphism is surjective: `ℂ[Ĝ] → ℂ[Ĵ]` is injective, hence faithfully
flat. -/
theorem lemma11_1_part4_surjective (Jd : DualGroup (liuAbsJ e ν hJ S hS)) (Gd : DualGroup (liuAbsG e)) :
    Nonempty (PinnedHom (liuAbsHom e ν hJ S hS) Jd Gd) ∧
      ∀ φ : PinnedHom (liuAbsHom e ν hJ S hS) Jd Gd,
        Function.Injective φ.coordHom.hom ∧ φ.coordHom.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  ⟨nonempty_pinnedHom (liuBaseG_support e ν hJ S hS) Jd Gd, fun φ ↦
    ⟨PinnedHom.injective_coordHom φ (liuDualHom_coweightMap_injective e ν hJ S hS),
      PinnedHom.faithfullyFlat_coordHom φ (liuDualHom_coweightMap_injective e ν hJ S hS)⟩⟩

/-- **Liu v3, Lemma 11.1(4): the kernel at the level of maximal tori.** With `C := X_*(S) ⧸ X_*(T_G)` (the cokernel
of `f` on cocharacters), `1 → D(C) → T_Ĵ → T_Ĝ → 1` is exact, `C ≃ X_*(J/G)` is free of rank `#m`, and the image of
`D(C)` in `Ĵ` is central and contained in the kernel of every pinned homomorphism `Ĵ → Ĝ`. Hypothesis `hm`: the
paper's generation hypothesis, in lattice form. -/
theorem lemma11_1_part4_torusKernel (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤)
    (Jd : DualGroup (liuAbsJ e ν hJ S hS)) :
    CommHopfAlgCat.IsShortExact
        (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ
          (liuAbsHom e ν hJ S hS).coweightMap.toAddMonoidHom.toMultiplicative))
        (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ
          (PinnedHom.cokerMap (liuAbsHom e ν hJ S hS)).toMultiplicative)) ∧
      Nonempty (((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) ≃ₗ[ℤ]
        Dual ℤ (quotientCharacters t ht ν)) ∧
      Module.Free ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) ∧
      Module.finrank ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) = m ∧
      (HopfIdeal.kerOfSurjective (PinnedHom.torusCokerMap (liuAbsHom e ν hJ S hS) Jd)
        (PinnedHom.torusCokerMap_surjective (liuAbsHom e ν hJ S hS))).IsCentral ∧
      ∀ (Gd : DualGroup (liuAbsG e)) (φ : PinnedHom (liuAbsHom e ν hJ S hS) Jd Gd),
        TauCeti.CommHopfAlgCat.kernelHopfIdeal φ.coordHom ≤
          HopfIdeal.kerOfSurjective (PinnedHom.torusCokerMap (liuAbsHom e ν hJ S hS) Jd)
            (PinnedHom.torusCokerMap_surjective (liuAbsHom e ν hJ S hS)) := by
  obtain ⟨h₁, h₂, -, h₄⟩ := liuDualHom_coker hJ S hS hm
  exact ⟨PinnedHom.torus_isShortExact _ (liuDualHom_coweightMap_injective e ν hJ S hS), h₁, h₂, h₄,
    PinnedHom.isCentral_torusCoker _, fun _ φ ↦ PinnedHom.kernelHopfIdeal_le_torusCoker _ φ⟩

variable {e ν} in
/-- **Liu v3, Lemma 11.1(4), "`Ĵ → Ĝ` is surjective", from the paper's hypotheses only.** Let `G` be split simple simply
connected pinned of type `t` (`e`) and let the `ϖ_i`, `i ∈ m`, generate `X^*(Z(G))` (`hgen`). Then `J` is reductive
with a split maximal torus `S` of rank `r + m` (Lemma 11.1(1)), and for the resulting absolute root data and any dual
groups `Ĵ`, `Ĝ`, there is a pinned homomorphism `Ĵ → Ĝ` over `f`, and it is surjective and faithfully flat; the
cokernel of `f` on cocharacters (the character group of the kernel of `T_Ĵ → T_Ĝ`) is free of rank `#m`. -/
theorem lemma11_1_part4_actual (hgen : LiuGenerates G U (selectedWeights e ν)) :
    ∃ (hJ : reductiveCommHopfAlgProperty k
        (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred (selectedWeights e ν))))
      (S : SplitMaximalTorus k (liuJ G U hred (selectedWeights e ν)) (r + m))
      (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U),
      (∀ (Jd : DualGroup (liuAbsJ e ν hJ S hS)) (Gd : DualGroup (liuAbsG e)),
        Nonempty (PinnedHom (liuAbsHom e ν hJ S hS) Jd Gd) ∧
          ∀ φ : PinnedHom (liuAbsHom e ν hJ S hS) Jd Gd,
            Function.Injective φ.coordHom.hom ∧ φ.coordHom.hom.toAlgHom.toRingHom.FaithfullyFlat) ∧
      Module.Free ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) ∧
      Module.finrank ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) = m := by
  have h1 := lemma11_1_part1_of_semisimple U (semisimple_of_rootDatumEquiv e) hgen
  obtain ⟨S, hS⟩ := h1.split
  obtain ⟨-, h₂, -, h₄⟩ := liuDualHom_coker h1.reductive S hS (sup_eq_top_of_liuGenerates e hgen)
  exact ⟨h1.reductive, S, hS, fun Jd Gd ↦ lemma11_1_part4_surjective e ν h1.reductive S hS Jd Gd, h₂, h₄⟩

end LiuV3

#print axioms LiuV3.lemma11_1_part4_surjective
#print axioms LiuV3.lemma11_1_part4_torusKernel
#print axioms LiuV3.lemma11_1_part4_actual
