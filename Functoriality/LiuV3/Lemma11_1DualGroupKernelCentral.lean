/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DualGroupKernelDimApply
import TauCeti.Algebra.AlgebraicGroup.Reductive.CenterQuotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.FiniteEtale
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Image
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Liu v3, Lemma 11.1(4), p. 147-148: the kernel of `Ĵ → Ĝ` is central (GROUP level)

> (4) ... The kernel `A` of `Ĵ → Ĝ` is a central torus with character group `X_*(J/G)`, and `dim A = #m`.

This proves the statement `PinnedHom.NormalCentralOfDimEq` of `Lemma11_1DualGroupKernelDim.lean`, hence target K2
and the exact sequence `1 → D(C) → Ĵ → Ĝ → 1`. The input from upstream is that the adjoint group `H/Z(H)` of a
reductive group has trivial center (TauCeti's
`reductiveCommHopfAlgProperty.centerDefiningIdeal_eq_augmentation_of_kernel_eq_center`).

Proof of `isCentral_of_isNormal_of_le_of_ringKrullDim_eq` (`K = V(I)` normal, `Z' = V(J)` central, `Z' ⊆ K`,
`dim K = dim Z'`): let `π : H → Q = H/Z(H)` (TauCeti's `centerQuotient`, faithfully flat with kernel `Z(H)`) and
`K̄ = V(I.comap π)` the image of `K`. The kernel `K ∩ Z(H)` of `K → K̄` contains `Z'`, so
`dim K̄ = dim K - dim (K ∩ Z(H)) ≤ dim K - dim Z' = 0` (`ringKrullDim_kernel_add_eq_of_injective`). So `K̄` is finite,
reduced (Cartier) and normal in the connected `Q`, hence central (`IsNormal.isCentral_of_finite_of_isReduced_...`),
hence trivial since `Z(Q) = 1`. So `K ⊆ Z(H)`.

## Main results

* `isCentral_of_isNormal_of_le_of_ringKrullDim_eq` (reductive `H` over a field of characteristic `0`).
* `centerQuotientCenterTrivial`: `Z(H/Z(H)) = 1` for reductive `H`.
* `DualGroup.normalCentralOfDimEq`: `NormalCentralOfDimEq Gd` for every dual group.
* `lemma11_1_part4_kernel`: for Liu's `Ĵ → Ĝ`, the kernel is central, `1 → D(C) → Ĵ → Ĝ → 1` is exact with
  `C ≃ X_*(J/G)` free of rank `#m`, and `dim A = #m`.

Hypotheses beyond the paper: `k : Type` and `hm` (the generation hypothesis in lattice form) as in
`Lemma11_1DualGroupApplyDual.lean`.
-/

open CategoryTheory TauCeti Functoriality

namespace LiuV3

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

variable (H) in
/-- **The adjoint group has trivial center**: the center of `H / Z(H)` (TauCeti's represented center quotient
`H.centerQuotient`) is trivial. For `H` reductive over a field of characteristic `0` this is TauCeti's
`reductiveCommHopfAlgProperty.centerDefiningIdeal_eq_augmentation_of_kernel_eq_center` applied to
`H.centerQuotientι`; see `centerQuotientCenterTrivial`. -/
def CenterQuotientCenterTrivial : Prop :=
  CommHopfAlgCat.centerDefiningIdeal H.centerQuotient.obj = HopfIdeal.augmentation k H.centerQuotient.obj

variable [CharZero k]

/-- **The adjoint group of a reductive group has trivial center** (characteristic `0`; TauCeti). -/
theorem centerQuotientCenterTrivial (hH : reductiveCommHopfAlgProperty k H) : CenterQuotientCenterTrivial H :=
  hH.centerDefiningIdeal_eq_augmentation_of_kernel_eq_center H.centerQuotientι H.faithfullyFlat_centerQuotientι
    H.kernelHopfIdeal_centerQuotientι_eq

/-- Cancellation in `WithBot ℕ∞`. -/
private theorem le_zero_of_add_eq {a b c : WithBot ℕ∞} (h : a + b = c) (hle : c ≤ a) (htop : c < ⊤) (hbot : c ≠ ⊥) : b ≤ 0 := by
  induction c using WithBot.recBotCoe with
  | bot => exact absurd rfl hbot
  | coe c =>
  induction c using ENat.recTopCoe with
  | top => exact absurd htop (by simp)
  | coe n =>
  induction a using WithBot.recBotCoe with
  | bot => simp at h
  | coe a =>
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe b =>
  induction a using ENat.recTopCoe with
  | top =>
    rw [← WithBot.coe_add, WithBot.coe_inj, top_add] at h
    exact absurd h (by simp)
  | coe a =>
  induction b using ENat.recTopCoe with
  | top =>
    rw [← WithBot.coe_add, WithBot.coe_inj, add_top] at h
    exact absurd h (by simp)
  | coe b =>
    have h' : a + b = n := by exact_mod_cast h
    have hle' : n ≤ a := by exact_mod_cast hle
    have : b = 0 := by omega
    subst this
    simp

/-- **A normal subgroup containing a central subgroup of the same dimension is central.** Let `H` be a reductive group
over a field of characteristic `0`, `K = V(I)` a normal closed subgroup and `Z' = V(J)` a central closed subgroup with
`Z' ⊆ K` (`I ≤ J`) and `dim K = dim Z'`. Then `K` is central. Proof: the image of `K` in the adjoint group `H/Z(H)` has
dimension `0` (it is the quotient of `K` by `K ∩ Z(H) ⊇ Z'`), so it is finite, reduced (Cartier) and normal in a
connected group, hence central, hence trivial because `Z(H/Z(H)) = 1` (`centerQuotientCenterTrivial`). -/
theorem isCentral_of_isNormal_of_le_of_ringKrullDim_eq (hH : reductiveCommHopfAlgProperty k H)
    {I J : HopfIdeal k H.obj} (hI : I.IsNormal) (hJ : J.IsCentral) (hIJ : I ≤ J)
    (hdim : ringKrullDim (H.obj ⧸ I.toIdeal) = ringKrullDim (H.obj ⧸ J.toIdeal)) : I.IsCentral := by
  classical
  have hZ := centerQuotientCenterTrivial hH
  let Q := H.centerQuotient
  let ι := H.centerQuotientι
  have hff := H.faithfullyFlat_centerQuotientι
  have hι : Function.Injective ι.hom := hff.injective
  let Ib : HopfIdeal k Q.obj := I.comap ι.hom
  have hmap : Ib.map ι.hom ≤ I := HopfIdeal.map_le_iff.mpr fun _ ha ↦ HopfIdeal.mem_comap.mp ha
  let f' := CommHopfAlgCat.quotientMap Ib I ι hmap
  have hf' : Function.Injective f'.hom := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [CommHopfAlgCat.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact HopfIdeal.mem_comap.mpr hx
  have hker : (CommHopfAlgCat.kernelHopfIdeal f').toIdeal =
      Ideal.map (Ideal.Quotient.mk I.toIdeal) (CommHopfAlgCat.centerDefiningIdeal H.obj).toIdeal := by
    rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal_eq_map_of_mkQuotient_comp_eq
      (CommHopfAlgCat.mkQuotient_comp_quotientMap Ib I ι hmap), H.kernelHopfIdeal_centerQuotientι_eq]
  have hZJ : CommHopfAlgCat.centerDefiningIdeal H.obj ≤ J :=
    (CommHopfAlgCat.centerDefiningIdeal_le_iff H.obj J).mpr hJ
  -- finiteness and reducedness instances
  have : Algebra.FiniteType k (H.obj ⧸ I.toIdeal) := inferInstance
  have : Algebra.FiniteType k (Q.obj ⧸ Ib.toIdeal) := inferInstance
  have : IsReduced (Q.obj ⧸ Ib.toIdeal) :=
    HopfAlgebra.isReduced_of_charZero k (CommHopfAlgCat.quotient Q.obj Ib)
  have hd := CommHopfAlgCat.ringKrullDim_kernel_add_eq_of_injective f' hf'
  have hIJ' : I.toIdeal ≤ J.toIdeal := HopfIdeal.toIdeal_le_toIdeal.mpr hIJ
  have hle1 : (CommHopfAlgCat.kernelHopfIdeal f').toIdeal ≤
      RingHom.ker (Ideal.Quotient.factor hIJ') := by
    rw [hker, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hZJ hx
  have hle : ringKrullDim (H.obj ⧸ J.toIdeal) ≤
      ringKrullDim ((H.obj ⧸ I.toIdeal) ⧸ (CommHopfAlgCat.kernelHopfIdeal f').toIdeal) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ (Ideal.Quotient.factor hIJ') fun _ ha ↦ hle1 ha)
      (Ideal.Quotient.lift_surjective_of_surjective _ _ (Ideal.Quotient.factor_surjective hIJ'))
  have hnt : Nontrivial (H.obj ⧸ I.toIdeal) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦ by
    have h1 : (1 : H.obj) ∈ HopfIdeal.augmentation k H.obj :=
      HopfIdeal.le_augmentation _ _ I (HopfIdeal.mem_toIdeal.mp (h ▸ Submodule.mem_top))
    have := (HopfIdeal.mem_augmentation _ _).1 h1
    simp at this
  have htop := ringKrullDim_lt_top_of_finiteType k (H.obj ⧸ I.toIdeal)
  have hbot : ringKrullDim (H.obj ⧸ I.toIdeal) ≠ ⊥ := fun h ↦ by
    have := ringKrullDim_nonneg_of_nontrivial (R := H.obj ⧸ I.toIdeal)
    rw [h] at this
    exact absurd this (by simp)
  have hB : ringKrullDim (Q.obj ⧸ Ib.toIdeal) ≤ 0 :=
    le_zero_of_add_eq hd (hdim ▸ hle) htop hbot
  -- the image `K̄` of `K` in `H/Z(H)` is finite, reduced, normal, hence central
  have : Ring.KrullDimLE 0 (Q.obj ⧸ Ib.toIdeal) := Ring.krullDimLE_iff.mpr (by simpa using hB)
  have : Module.Finite k (Q.obj ⧸ Ib.toIdeal) := (Module.finite_iff_krullDimLE_zero k _).mpr this
  have hIbN : Ib.IsNormal := hI.comap_of_injective ι.hom hι
  have := hH.geometricallyConnected.connectedSpace
  have : ConnectedSpace (PrimeSpectrum Q.obj) :=
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2.connectedSpace
      (PrimeSpectrum.continuous_comap _)
  have hIbC : Ib.IsCentral := hIbN.isCentral_of_finite_of_isReduced_of_connectedSpace
  -- the center of `H/Z(H)` is trivial, so `K̄` is trivial and `K ⊆ Z(H)`
  have hIb : HopfIdeal.augmentation k Q.obj ≤ Ib :=
    hZ ▸ (CommHopfAlgCat.centerDefiningIdeal_le_iff Q.obj Ib).mpr hIbC
  rw [← CommHopfAlgCat.centerDefiningIdeal_le_iff H.obj I, ← H.kernelHopfIdeal_centerQuotientι_eq,
    ← HopfIdeal.toIdeal_le_toIdeal, CommHopfAlgCat.kernelHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  exact HopfIdeal.mem_comap.mp (hIb hx)

attribute [local instance] Functoriality.DualGroup.finiteType Functoriality.DualGroup.smooth in
/-- **`NormalCentralOfDimEq` holds for every dual group.** -/
theorem DualGroup.normalCentralOfDimEq {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
    {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData G ι X Y} (Gd : Functoriality.DualGroup D) :
    PinnedHom.NormalCentralOfDimEq Gd := fun _ _ hI hJ hIJ hdim ↦
  isCentral_of_isNormal_of_le_of_ringKrullDim_eq Gd.pinning.reductive.reductiveCommHopfAlgProperty hI hJ hIJ hdim

section Liu

open Lemma11_1Lattice Functoriality.DualGroup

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

attribute [local instance] Functoriality.DualGroup.finiteType Functoriality.DualGroup.smooth

/-- **Liu v3, Lemma 11.1(4): the kernel `A` of `Ĵ → Ĝ` is a central torus with character group `X_*(J/G)` and
`dim A = #m`** (GROUP level). For any pinned `φ : Ĵ → Ĝ`
over `f`: its kernel `A` is central; `1 → D(C) → Ĵ → Ĝ → 1` is exact, the first map being restriction to `T̂_J`
followed by `X_*(S) → C`, where `C ≃ X_*(J/G)` is free of rank `#m` (`lemma11_1_part4_torusKernel`); and
`dim A = #m`. -/
theorem lemma11_1_part4_kernel (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤)
    (Jd : Functoriality.DualGroup (liuAbsJ e ν hJ S hS)) (Gd : Functoriality.DualGroup (liuAbsG e))
    (φ : PinnedHom (liuAbsHom e ν hJ S hS) Jd Gd) :
    (CommHopfAlgCat.kernelHopfIdeal φ.coordHom).IsCentral ∧
      CommHopfAlgCat.IsShortExact φ.coordHom (PinnedHom.torusHom Jd ≫ _root_.CommHopfAlgCat.ofHom
        (MonoidAlgebra.mapDomainBialgHom ℂ (PinnedHom.cokerMap (liuAbsHom e ν hJ S hS)).toMultiplicative)) ∧
      ringKrullDim (Jd.coord ⧸ (CommHopfAlgCat.kernelHopfIdeal φ.coordHom).toIdeal) = m := by
  have hf := liuDualHom_coweightMap_injective e ν hJ S hS
  have := (lemma11_1_part4_torusKernel e ν hJ S hS hm Jd).2.2.1
  refine ⟨LiuV3.DualGroup.normalCentralOfDimEq Jd _ _ (CommHopfAlgCat.isNormal_kernelHopfIdeal φ.coordHom)
      (PinnedHom.isCentral_torusCoker _) (PinnedHom.kernelHopfIdeal_le_torusCoker _ φ)
      (by rw [PinnedHom.ringKrullDim_kernel φ hf, PinnedHom.ringKrullDim_torusCoker]),
    PinnedHom.isShortExact_of_le_kernel _ φ hf
      (lemma11_1_part4_kernel_le_torus_of e ν hJ S hS hm Jd Gd (LiuV3.DualGroup.normalCentralOfDimEq Jd) hf φ),
    lemma11_1_part4_kernelDim e ν hJ S hS hm Jd Gd φ⟩

end Liu

end LiuV3

#print axioms LiuV3.centerQuotientCenterTrivial
#print axioms LiuV3.isCentral_of_isNormal_of_le_of_ringKrullDim_eq
#print axioms LiuV3.DualGroup.normalCentralOfDimEq
#print axioms LiuV3.lemma11_1_part4_kernel
