/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DualGroupSC
import Functoriality.LiuV3.Lemma11_1DualGroupKernel
import Functoriality.Group.RootSpaces.BorelDimension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Dimension
import TauCeti.Algebra.MonoidAlgebra.KrullDimension

/-!
# Liu v3, Lemma 11.1(4), p. 147-148: the dimension of the kernel of `Ĝ → Ĥ` (GROUP level)

> (4) ... `Ĵ → Ĝ` is surjective. The kernel `A` of `Ĵ → Ĝ` is a central torus with character group `X_*(J/G)`, and
> `dim A = #m`.

Route (a′) to target K2 (`PinnedHom.KernelLeTorus`, `Lemma11_1DualGroupKernel.lean`: the kernel `K` of a pinned
`Ĝ → Ĥ` lies in the maximal torus `T̂_G`), via dimensions. Upstream naming: `f : D.rootDatum.Hom D'.rootDatum`,
`PinnedHom f Gd Hd : Ĝ → Ĥ`, `Y' → Y` the cocharacter map, `C = coker (Y' → Y)`, `T_C = D(C) ⊆ T̂_G ⊆ Ĝ`.

## Main results

* `DualGroup.ncard_nontrivialAdjointWeights`: the maximal torus of a dual group `Gd : DualGroup D` has exactly `#ι`
  roots (its roots are the coroots of `D`).
* `DualGroup.ringKrullDim_coord`: `dim Ĝ = rank T̂ + #ι`.
* `PinnedHom.ringKrullDim_kernel`: if `Y' → Y` is injective, `dim K = rank C` (and `ringKrullDim_kernel_add_rank`).
* `PinnedHom.ringKrullDim_torusCoker`: if `C` is torsion-free, `dim T_C = rank C`.
* `PinnedHom.kernelLeTorus_of_normalCentralOfDimEq`: K2 follows from the statement `NormalCentralOfDimEq Gd`
  (a normal closed subgroup containing a central closed subgroup of the same dimension is central), when `C` is
  torsion-free.

`NormalCentralOfDimEq` is proved for every dual group in `Lemma11_1DualGroupKernelCentral.lean`
(`DualGroup.normalCentralOfDimEq`). Hypotheses beyond the paper: `Function.Injective f.coweightMap` and `C` torsion-free, both proved for
Liu's `Ĵ → Ĝ` (`liuDualHom_coweightMap_injective`, `liuDualHom_coker` in `Lemma11_1DualGroupApply.lean`).
-/

open TauCeti CategoryTheory Functoriality

namespace LiuV3

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X]
  [AddCommGroup Y] {D : AbsoluteRootData G ι X Y}

attribute [local instance] DualGroup.finiteType DualGroup.smooth

/-- **The roots of a dual group are the coroots of `D`.** The number of roots of the maximal torus of a dual group
`Gd : DualGroup D` is the number of roots of `D`. -/
theorem DualGroup.ncard_nontrivialAdjointWeights (Gd : DualGroup D) :
    (Derivation.nontrivialAdjointWeights Gd.pinning.torus.coordinateMap.hom).ncard = Nat.card ι := by
  have hred : reductiveCommHopfAlgProperty ℂ (FiniteTypeCommHopfAlgCat.of ℂ Gd.coord) :=
    Gd.pinning.reductive.reductiveCommHopfAlgProperty
  have := hred.geometricallyConnected.connectedSpace
  let T := Gd.pinning.torus
  let P := SplitMaximalTorus.rootDatum hred T
  have hP := hasRootDatum_rootDatum hred T
  have := hP.finite_index
  have := D.finite_index
  have := SplitMaximalTorus.isReduced_rootDatum hred T
  have := D.isReduced
  obtain ⟨b₀⟩ := nonempty_base_rootDatum (G := FiniteTypeCommHopfAlgCat.of ℂ Gd.coord) T hred
  obtain ⟨v, -, hsimple⟩ := hP.exists_isSimpleRoot_iff_mem_support_map T (j := MulEquiv.refl _)
    (fun a ↦ by rw [reindexTorus_apply]; ext; simp) Gd.pinning.isBorel Gd.pinning.borel_le_torus b₀
  let b := b₀.map v
  let Φ : X ≃ₗ[ℤ] (ULift.{0} (Fin Gd.rank) → ℤ) :=
    (D.rootDatum.toLinearMap.toPerfPair.trans Gd.charEquiv.symm.toIntLinearEquiv.dualMap).trans
      (SplitTorus.dotPairing (σ := ULift.{0} (Fin Gd.rank))).flip.toPerfPair.symm
  have hΦ (x : X) (χ) : SplitTorus.dotPairing χ (Φ x) = D.rootDatum.toLinearMap x (Gd.charEquiv.symm χ) := by
    rw [← LinearMap.flip_apply, ← LinearMap.toPerfPair_apply]
    simp [Φ]
  have hcoroot {i : ι} (hi : i ∈ D.base.support) {j} (hj : P.root j = Gd.charEquiv (D.rootDatum.coroot i)) :
      P.coroot j = Φ (D.rootDatum.root i) := by
    have hw := Functoriality.BialgHom.weylGroup_le_weylGroup_of_baseChange _ _
      (T.baseChange (AlgebraicClosure ℂ)).surjective
      (TauCeti.SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul (AlgebraicClosure ℂ) T)
      (Gd.reflection_mem_weylGroup i hi)
    refine SplitMaximalTorus.coroot_rootDatum_eq_of_mem_weylGroup_baseChange hred T j ?_ hw fun χ ↦ ?_
    · rw [hΦ, hj, AddEquiv.symm_apply_apply]
      exact D.rootDatum.root_coroot_two i
    · change Gd.charEquiv (D.rootDatum.coreflection i (Gd.charEquiv.symm χ)) = _
      rw [RootPairing.coreflection_apply, map_sub, map_zsmul, AddEquiv.apply_symm_apply, hΦ, hj]
  -- simple roots of `P` are simple coroots of `D`, and conversely
  have hsP {j} (hj : j ∈ b.support) : ∃ i ∈ D.base.support, P.root j = Gd.charEquiv (D.rootDatum.coroot i) := by
    have hs := (hsimple (P.root j)).2 ⟨j, hj, rfl⟩
    rw [← AddEquiv.apply_symm_apply Gd.charEquiv (P.root j), Gd.isSimpleRoot_iff] at hs
    obtain ⟨i, hi, hij⟩ := hs
    exact ⟨i, hi, by rw [hij, AddEquiv.apply_symm_apply]⟩
  have hsD {i} (hi : i ∈ D.base.support) : ∃ j ∈ b.support, P.root j = Gd.charEquiv (D.rootDatum.coroot i) := by
    obtain ⟨j, hj, hji⟩ := (hsimple (Gd.charEquiv (D.rootDatum.coroot i))).1
      ((Gd.isSimpleRoot_iff _).2 ⟨i, hi, rfl⟩)
    exact ⟨j, hj, (Multiplicative.ofAdd.injective hji).symm⟩
  -- simple reflections correspond
  have step {j' : _} {l : ι} (hl : l ∈ D.base.support) (hj' : P.root j' = Gd.charEquiv (D.rootDatum.coroot l))
      {j : _} {a : ι} (h : P.root j = Gd.charEquiv (D.rootDatum.coroot a)) :
      P.root (P.reflectionPerm j' j) = Gd.charEquiv (D.rootDatum.coroot (D.rootDatum.reflectionPerm l a)) := by
    rw [P.root_reflectionPerm, RootPairing.reflection_apply, D.rootDatum.coroot_reflectionPerm,
      RootPairing.coreflection_apply, map_sub, map_zsmul, ← h, ← hj']
    congr 2
    change (SplitMaximalTorus.rootDatum hred T).toLinearMap (P.root j) (P.coroot j') =
      D.rootDatum.toLinearMap (D.rootDatum.root l) (D.rootDatum.coroot a)
    rw [hcoroot hl hj', SplitMaximalTorus.rootDatum_toLinearMap, hΦ, h, AddEquiv.symm_apply_apply]
  have hneg (j) (a : ι) (h : P.root j = Gd.charEquiv (D.rootDatum.coroot a)) :
      P.root (P.reflectionPerm j j) = Gd.charEquiv (D.rootDatum.coroot (D.rootDatum.reflectionPerm a a)) := by
    rw [P.root_reflectionPerm_self, D.rootDatum.coroot_reflectionPerm, RootPairing.coreflection_apply_self, h,
      map_neg]
  have hP (j) : ∃ a, P.root j = Gd.charEquiv (D.rootDatum.coroot a) := by
    refine b.induction_reflect j (p := fun j ↦ ∃ a, P.root j = Gd.charEquiv (D.rootDatum.coroot a))
      (fun j ⟨a, ha⟩ ↦ ⟨_, hneg j a ha⟩) (fun j hj ↦ (hsP hj).imp fun _ h ↦ h.2) ?_
    rintro j j' ⟨a, ha⟩ hj'
    obtain ⟨l, hl, hl'⟩ := hsP hj'
    exact ⟨_, step hl hl' ha⟩
  have hD (a : ι) : ∃ j, P.root j = Gd.charEquiv (D.rootDatum.coroot a) := by
    refine D.base.induction_reflect a (p := fun a ↦ ∃ j, P.root j = Gd.charEquiv (D.rootDatum.coroot a))
      (fun a ⟨j, hj⟩ ↦ ⟨_, hneg j a hj⟩) (fun a ha ↦ (hsD ha).imp fun _ h ↦ h.2) ?_
    rintro a l ⟨j, hj⟩ hl
    obtain ⟨j', -, hj'⟩ := hsD hl
    exact ⟨_, step hl hj' hj⟩
  choose g hg using hD
  have hbij : Function.Bijective g := by
    refine ⟨fun a a' h ↦ D.rootDatum.coroot.injective (Gd.charEquiv.injective ?_), fun j ↦ ?_⟩
    · rw [← hg, ← hg, h]
    · obtain ⟨a, ha⟩ := hP j
      exact ⟨a, P.root.injective ((hg a).trans ha.symm)⟩
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_eq_of_bijective g hbij).symm


/-- **Dimension of a dual group.** `dim Ĝ = rank T̂ + #roots = Gd.rank + #ι`. -/
theorem DualGroup.ringKrullDim_coord (Gd : DualGroup D) :
    ringKrullDim Gd.coord = (Gd.rank + Nat.card ι : ℕ) := by
  rw [Functoriality.ringKrullDim_eq_add_ncard_nontrivialAdjointWeights
      Gd.pinning.reductive.reductiveCommHopfAlgProperty Gd.pinning.torus,
    LiuV3.DualGroup.ncard_nontrivialAdjointWeights Gd]
  push_cast
  rfl

end LiuV3

namespace LiuV3.PinnedHom

open Functoriality.DualGroup

variable {F : Type} [Field F] {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}
  {f : D.rootDatum.Hom D'.rootDatum} {Gd : DualGroup D} {Hd : DualGroup D'}

attribute [local instance] DualGroup.finiteType DualGroup.smooth

omit [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y'] in
private theorem cancelAux {d : WithBot ℕ∞} {a b : ℕ} (h : d + (a : WithBot ℕ∞) = (b : WithBot ℕ∞)) :
    d = ((b - a : ℕ) : WithBot ℕ∞) ∧ a ≤ b := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h (by rw [WithBot.bot_add]; exact (WithBot.bot_ne_coe))
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      rw [← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_add, WithBot.coe_inj, top_add] at h
      exact absurd h (ENat.top_ne_natCast _)
    | coe d =>
      have h' : d + a = b := by exact_mod_cast h
      subst h'
      refine ⟨?_, by omega⟩
      rw [Nat.add_sub_cancel]
      rfl

/-- **`dim K = dim T_C`** (route (a′) of K2, the dimension count). Let `e : Ĝ → Ĥ` be a pinned homomorphism of dual
groups over `f`, with `Y' → Y` injective, and let `K` be its kernel. Then `dim K = rank coker (Y' → Y)`, which is the
dimension of the central torus `T_C = D(coker (Y' → Y)) ⊆ K` of `Lemma11_1DualGroupKernel.lean`.

Proof: `dim Ĝ = dim K + dim Ĥ` (`ringKrullDim_kernel_add_eq_of_injective`; `e` is schematically dominant by
`injective_coordHom`), `dim Ĝ = rank T̂_G + #ι`, `dim Ĥ = rank T̂_H + #ι'` with `#ι = #ι'` via `f.indexEquiv`, and
`rank coker + rank T̂_H = rank T̂_G` (`finrank_coker_add`). -/
theorem ringKrullDim_kernel (e : PinnedHom f Gd Hd) (hf : Function.Injective f.coweightMap) :
    ringKrullDim (Gd.coord ⧸ (TauCeti.CommHopfAlgCat.kernelHopfIdeal e.coordHom).toIdeal) =
      Module.finrank ℤ (Y ⧸ LinearMap.range f.coweightMap) := by
  have h := TauCeti.CommHopfAlgCat.ringKrullDim_kernel_add_eq_of_injective e.coordHom
    (injective_coordHom e hf)
  rw [LiuV3.DualGroup.ringKrullDim_coord Hd, LiuV3.DualGroup.ringKrullDim_coord Gd,
    Nat.card_congr f.indexEquiv] at h
  obtain ⟨hd, -⟩ := cancelAux h
  rw [hd]
  have := finrank_coker_add f Gd Hd hf
  congr 1
  omega

/-- `dim K + rank T̂_H = rank T̂_G`: the form of `ringKrullDim_kernel` without the cokernel. -/
theorem ringKrullDim_kernel_add_rank (e : PinnedHom f Gd Hd) (hf : Function.Injective f.coweightMap) :
    ringKrullDim (Gd.coord ⧸ (TauCeti.CommHopfAlgCat.kernelHopfIdeal e.coordHom).toIdeal) + Hd.rank =
      Gd.rank := by
  rw [ringKrullDim_kernel e hf, ← finrank_coker_add f Gd Hd hf]
  norm_cast

/-- **`dim T_C = rank C`.** If `C = coker (Y' → Y)` is torsion-free, the subgroup `T_C = D(C) ⊆ Ĝ` has dimension
`rank C`. (Torsion-freeness is only used to compute `dim ℂ[C]` with `TauCeti.AddMonoidAlgebra.ringKrullDim_eq_finrank`;
it holds for Liu's `Ĵ → Ĝ`, see `liuDualHom_coker` in `Lemma11_1DualGroupApply.lean`.) -/
theorem ringKrullDim_torusCoker (Gd : DualGroup D)
    [Module.IsTorsionFree ℤ (Y ⧸ LinearMap.range f.coweightMap)] :
    ringKrullDim (Gd.coord ⧸
        (HopfIdeal.kerOfSurjective (torusCokerMap f Gd) (torusCokerMap_surjective f)).toIdeal) =
      Module.finrank ℤ (Y ⧸ LinearMap.range f.coweightMap) := by
  have := (free_coker f Gd inferInstance).2
  rw [HopfIdeal.kerOfSurjective_toIdeal,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (torusCokerMap_surjective f (Gd := Gd))),
    ← ringKrullDim_eq_of_ringEquiv
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv ℂ ℂ (Y ⧸ LinearMap.range f.coweightMap)).toAlgEquiv.toRingEquiv,
    TauCeti.AddMonoidAlgebra.ringKrullDim_eq_finrank]

/-! ### The remaining step of route (a′) -/

variable (Gd) in
/-- **Remaining lemma of route (a′)** (a statement; proved for all dual groups as `DualGroup.normalCentralOfDimEq` in
`Lemma11_1DualGroupKernelCentral.lean`). In the connected reductive group `Ĝ` over
`ℂ`, a normal closed subgroup `K = V(I)` containing a central closed subgroup `Z = V(J)` of the same dimension is
central. (Hopf ideals reverse inclusions: `Z ⊆ K` is `I ≤ J`.)

The proof there passes to the adjoint group `Ĝ/Z(Ĝ)`, where the image of `K` is finite, normal and reduced, hence
central, hence trivial. -/
def NormalCentralOfDimEq : Prop :=
  ∀ I J : HopfIdeal ℂ Gd.coord, I.IsNormal → J.IsCentral → I ≤ J →
    ringKrullDim (Gd.coord ⧸ I.toIdeal) = ringKrullDim (Gd.coord ⧸ J.toIdeal) → I.IsCentral

/-- **K2 from the remaining lemma.** If `coker (Y' → Y)` is torsion-free and `NormalCentralOfDimEq Gd` holds, then
target K2 (`KernelLeTorus`) holds: the kernel `K` of every pinned `Ĝ → Ĥ` lies in `T̂_G`. Indeed `K` is normal,
contains the central `T_C` (`kernelHopfIdeal_le_torusCoker`, `isCentral_torusCoker`), and `dim K = rank C = dim T_C`
(`ringKrullDim_kernel`, `ringKrullDim_torusCoker`); so `K` is central, hence `K ⊆ T̂_G`
(`definingIdeal_le_of_isCentral`). -/
theorem kernelLeTorus_of_normalCentralOfDimEq
    [Module.IsTorsionFree ℤ (Y ⧸ LinearMap.range f.coweightMap)] (hR : NormalCentralOfDimEq Gd) :
    KernelLeTorus f Gd Hd := fun hf e ↦
  definingIdeal_le_of_isCentral Gd (hR _ _ (TauCeti.CommHopfAlgCat.isNormal_kernelHopfIdeal e.coordHom)
    (isCentral_torusCoker f) (kernelHopfIdeal_le_torusCoker f e)
    (by rw [ringKrullDim_kernel e hf, ringKrullDim_torusCoker]))

end LiuV3.PinnedHom

#print axioms LiuV3.DualGroup.ncard_nontrivialAdjointWeights
#print axioms LiuV3.DualGroup.ringKrullDim_coord
#print axioms LiuV3.PinnedHom.ringKrullDim_kernel
#print axioms LiuV3.PinnedHom.ringKrullDim_kernel_add_rank
#print axioms LiuV3.PinnedHom.ringKrullDim_torusCoker
#print axioms LiuV3.PinnedHom.kernelLeTorus_of_normalCentralOfDimEq
