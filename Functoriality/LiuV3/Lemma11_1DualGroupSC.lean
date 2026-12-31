/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DualGroupJ
import Functoriality.Dual.Basic
import Functoriality.Group.ZExtension.Basic
import Functoriality.Lemmas.PinningRootDatum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Liu v3, Lemma 11.1(4), p. 148: the dual group `Ĵ` has a simply connected derived group

GROUP LEVEL. Let `Gd : DualGroup D` be a (complex, pinned) dual group of a group with absolute root
datum `D` (upstream `Functoriality/Dual/Basic.lean`). Then `Gd.coord` is a reductive group over `ℂ`,
and `DualGroup.hasSimplyConnectedDerivedGroup_iff` says: its derived group is simply connected
(upstream `HasSimplyConnectedDerivedGroup`) if and only if the root lattice `ℤΦ` of `D` is saturated
in `X`. This is the paper's argument "the coroots of `Ĵ` are the roots of `J`".

*Proof.* The pinning torus of `Gd` gives an absolute root datum `D̂` of `Gd`
(`absoluteRootDataOfSplit`), with a base whose simple roots are those of the pinning
(`HasRootDatum.exists_isSimpleRoot_iff_mem_support_map`). The simple roots of the pinning are the
simple coroots of `D` (`DualGroup.isSimpleRoot_iff`), and the simple coreflections of `D` lie in the
Weyl group (`DualGroup.reflection_mem_weylGroup`); since a finite group contains at most one
reflection in a given root, the simple coroots of `D̂` are the simple roots of `D`
(`coroot_rootDatum_eq_of_mem_weylGroup_baseChange`). So the coroot span of `D̂` is the image of the
root span of `D` under `X ≃ X_*(T̂)`.

`lemma11_1_part4_dualGroup` applies this to the actual `J` of Lemma 11.1.
-/

open TauCeti CategoryTheory Functoriality

namespace LiuV3

/-- Over an algebraically closed field, the root datum of a split maximal torus is the root datum of
the torus in the sense of `HasRootDatum`. -/
theorem hasRootDatum_rootDatum {K : Type} [Field K] [IsAlgClosed K] {H : FiniteTypeCommHopfAlgCat.{0, 0} K}
    {n : ℕ} (hH : reductiveCommHopfAlgProperty K H) (T : SplitMaximalTorus K H.obj n) :
    HasRootDatum (M := ULift.{0} (Fin n) →₀ ℤ) T.coordinateMap.hom (SplitMaximalTorus.rootDatum hH T) where
  surjective := T.surjective
  isMaximalTorus := T.isMaximalTorus_definingIdeal
  nontrivialAdjointWeights_eq := (SplitMaximalTorus.range_ofAdd_rootDatum_root hH T).symm
  reflection_mem_weylGroup i := (SplitMaximalTorus.weylGroup_eq_map_weylGroup_rootDatum hH T).ge
    (Subgroup.mem_map_of_mem _ (RootPairing.weylGroup.ofIdx _ i).property)

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X]
  [AddCommGroup Y] {D : AbsoluteRootData G ι X Y}

attribute [local instance] DualGroup.finiteType DualGroup.smooth

/-- **The derived group of the dual group is simply connected iff `ℤΦ` is saturated** (group level):
for a dual group `Gd` of `G`, `HasSimplyConnectedDerivedGroup Ĝ ↔ X/ℤΦ` is torsion-free, where `Φ`
are the roots of `G`. -/
theorem DualGroup.hasSimplyConnectedDerivedGroup_iff (Gd : DualGroup D) :
    HasSimplyConnectedDerivedGroup (FiniteTypeCommHopfAlgCat.of ℂ Gd.coord) ↔
      Module.IsTorsionFree ℤ (X ⧸ D.rootDatum.rootSpan ℤ) := by
  have hred : reductiveCommHopfAlgProperty ℂ (FiniteTypeCommHopfAlgCat.of ℂ Gd.coord) :=
    Gd.pinning.reductive.reductiveCommHopfAlgProperty
  have := hred.geometricallyConnected.connectedSpace
  let T := Gd.pinning.torus
  let P := SplitMaximalTorus.rootDatum hred T
  have hP := hasRootDatum_rootDatum hred T
  have := hP.finite_index
  obtain ⟨b₀⟩ := nonempty_base_rootDatum (G := FiniteTypeCommHopfAlgCat.of ℂ Gd.coord) T hred
  obtain ⟨v, -, hsimple⟩ := hP.exists_isSimpleRoot_iff_mem_support_map T (j := MulEquiv.refl _)
    (fun a ↦ by rw [reindexTorus_apply]; ext; simp) Gd.pinning.isBorel Gd.pinning.borel_le_torus b₀
  let b := b₀.map v
  rw [Functoriality.hasSimplyConnectedDerivedGroup_iff
    (absoluteRootDataOfSplit (G := FiniteTypeCommHopfAlgCat.of ℂ Gd.coord) T hred b)]
  -- `X ≃ X_*(T̂)`: a weight of `D` is a linear form on `Y = X^*(T̂)`
  let Φ : X ≃ₗ[ℤ] (ULift.{0} (Fin Gd.rank) → ℤ) :=
    (D.rootDatum.toLinearMap.toPerfPair.trans Gd.charEquiv.symm.toIntLinearEquiv.dualMap).trans
      (SplitTorus.dotPairing (σ := ULift.{0} (Fin Gd.rank))).flip.toPerfPair.symm
  have hΦ (x : X) (χ) : SplitTorus.dotPairing χ (Φ x) = D.rootDatum.toLinearMap x (Gd.charEquiv.symm χ) := by
    rw [← LinearMap.flip_apply, ← LinearMap.toPerfPair_apply]
    simp [Φ]
  -- the coroot of `D̂` at a simple root `charEquiv α_i^∨` is `Φ α_i`
  have hcoroot {i : ι} (hi : i ∈ D.base.support) {j} (hj : P.root j = Gd.charEquiv (D.rootDatum.coroot i)) :
      P.coroot j = Φ (D.rootDatum.root i) := by
    have hw := Functoriality.BialgHom.weylGroup_le_weylGroup_of_baseChange _ _
      (T.baseChange (AlgebraicClosure ℂ)).surjective (TauCeti.SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul (AlgebraicClosure ℂ) T)
      (Gd.reflection_mem_weylGroup i hi)
    refine SplitMaximalTorus.coroot_rootDatum_eq_of_mem_weylGroup_baseChange hred T j ?_ hw fun χ ↦ ?_
    · rw [hΦ, hj, AddEquiv.symm_apply_apply]
      exact D.rootDatum.root_coroot_two i
    · change Gd.charEquiv (D.rootDatum.coreflection i (Gd.charEquiv.symm χ)) = _
      rw [RootPairing.coreflection_apply, map_sub, map_zsmul, AddEquiv.apply_symm_apply, hΦ, hj]
  have hset : Φ '' (D.rootDatum.root '' D.base.support) = P.coroot '' b.support := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      obtain ⟨j, hj, hji⟩ := (hsimple (Gd.charEquiv (D.rootDatum.coroot i))).1
        ((Gd.isSimpleRoot_iff _).2 ⟨i, hi, rfl⟩)
      exact ⟨j, hj, hcoroot hi (Multiplicative.ofAdd.injective hji).symm⟩
    · rintro ⟨j, hj, rfl⟩
      have hs := (hsimple (P.root j)).2 ⟨j, hj, rfl⟩
      rw [← AddEquiv.apply_symm_apply Gd.charEquiv (P.root j), Gd.isSimpleRoot_iff] at hs
      obtain ⟨i, hi, hij⟩ := hs
      exact ⟨_, ⟨i, hi, rfl⟩, (hcoroot hi (by rw [hij, AddEquiv.apply_symm_apply])).symm⟩
  have hspan : (D.rootDatum.rootSpan ℤ).map Φ.toLinearMap = P.corootSpan ℤ := by
    change Submodule.map _ (Submodule.span ℤ (Set.range D.rootDatum.root)) =
      Submodule.span ℤ (Set.range P.coroot)
    rw [← D.base.span_int_root_support, ← b.span_int_coroot_support, Submodule.map_span, ← Set.image_comp]
    simp only [LinearEquiv.coe_toLinearMap] at hset ⊢
    rw [← hset, Set.image_comp]
  let l := Submodule.Quotient.equiv _ _ Φ hspan
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Module.IsTorsionFree ℤ ((ULift.{0} (Fin Gd.rank) → ℤ) ⧸ P.corootSpan ℤ) := h
    exact l.injective.moduleIsTorsionFree l (map_smul l)
  · exact l.symm.injective.moduleIsTorsionFree l.symm (map_smul l.symm)

variable {k : Type} [Field k] {G : _root_.CommHopfAlgCat.{0} k} [Algebra.FiniteType k G]
  {r m : ℕ} {ϖ : Fin m → (ULift.{0} (Fin r) →₀ ℤ)}

/-- **Liu v3, Lemma 11.1(4), p. 148: the dual group `Ĵ` has a simply connected derived group**
(group level). For every absolute root datum `D` of the actual group `J = (G × 𝔾ₘ^m)/Z(G)` and every
dual group `Jd : DualGroup D`, the complex group `Ĵ` has simply connected derived group. Hypotheses:
those of Lemma 11.1(1) (`lemma11_1_part1_of_semisimple`). -/
theorem lemma11_1_part4_dualGroup (U : SplitMaximalTorus k G r)
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)) (hgen : LiuGenerates G U ϖ)
    {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {D : AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k (liuJ G U hG.reductive ϖ)) ι X Y} (Jd : DualGroup D) :
    HasSimplyConnectedDerivedGroup (FiniteTypeCommHopfAlgCat.of ℂ Jd.coord) :=
  (LiuV3.DualGroup.hasSimplyConnectedDerivedGroup_iff Jd).2 (lemma11_1_part4_rootSpan U hG hgen D)

end LiuV3

#print axioms LiuV3.hasRootDatum_rootDatum
#print axioms LiuV3.DualGroup.hasSimplyConnectedDerivedGroup_iff
#print axioms LiuV3.lemma11_1_part4_dualGroup
