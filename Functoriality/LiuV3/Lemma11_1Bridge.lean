/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.ActualRootLatticeBridge
import Functoriality.LiuV3.Lemma11_1Perfect
import Functoriality.LiuV3.Lemma11_1LatticeCases
import Functoriality.LiuV3.Lemma11_1LatticeDual
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Criterion

/-! # Liu v3, Lemma 11.1, p. 146: the hypothesis "split simple simply connected of type `t`"

Liu v3, Lemma 11.1 begins: *Let `G` be a split, simple, simply connected group with a pinning
and maximal torus `T_G`.* We encode this for an actual affine group `G` over a field `k` by

* `hred`: `G` is (connected) reductive, and `U`: a split maximal torus `T_G` of `G`;
* `e : (rootDatum hred U).Equiv (t.simplyConnectedRootDatum ht)`: an isomorphism from the root
  datum of `(G, T_G)` (`Functoriality.SplitMaximalTorus.rootDatum`, built from the actual group)
  to Tau Ceti's pinned simply connected root datum of the Dynkin type `t`.

A Dynkin type `t` is a single irreducible type (`A_n, …, G_2`), so this says that `G` is simple
of type `t`; the target datum has `X^*(T_G)` = weight lattice, i.e. `G` is simply connected;
Tau Ceti's base `simplyConnectedBase` transported by `e` is the base of the pinning. The root
groups of the pinning are not needed in parts (1)–(3) and are not recorded.

With this hypothesis, the paper's fundamental weights `ϖ_i` are actual characters of `T_G`:
`selectedWeights e ν i = e⁻¹(ϖ_{ν i})` for the nodes `ν : Fin m → Fin t.rank` of `m`.

Main results:
* `semisimple_of_rootDatumEquiv`: such a `G` is semisimple (derived, not assumed).
* `liuGenerates_of_sup_eq_top`: the lattice form of the paper's hypothesis "the restrictions of
  the `ϖ_i`, `i ∈ m`, generate `X^*(Z(G))`" gives `LiuGenerates` for the actual `G`;
  `liuGenerates_D4/E6/E7` for the paper's choices of `m`. -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} (U : SplitMaximalTorus k G r)
  (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  {t : DynkinType} {ht : t.Valid}

/-- The paper's hypothesis on `G` (Liu v3, Lemma 11.1, p. 146): `(G, T_G)` is split simple simply
connected of Dynkin type `t`, with the pinned base given by `t`, i.e. its root datum is
identified with Tau Ceti's pinned simply connected root datum of type `t`. -/
abbrev PinnedSimplyConnectedOfType (t : DynkinType) (ht : t.Valid) :=
  (Functoriality.SplitMaximalTorus.rootDatum hred U).Equiv (t.simplyConnectedRootDatum ht)

variable {U hred} (e : PinnedSimplyConnectedOfType U hred t ht)

/-- The paper's `ϖ_i`, `i ∈ m`, as actual characters of `T_G`: `ϖ_{ν i}` transported by `e`. -/
def selectedWeights {m : ℕ} (ν : Fin m → Fin t.rank) : Fin m → (ULift.{u} (Fin r) →₀ ℤ) :=
  fun i ↦ e.weightEquiv.symm (fundamentalWeight t (ν i))

/-- `ℤ^m` in the coordinates of `G_m^m` (`ULift (Fin m) →₀ ℤ`) versus those of the lattice
model (`Fin m → ℤ`). -/
def liuCoordEquiv (m : ℕ) : (ULift.{u} (Fin m) →₀ ℤ) ≃+ (Fin m → ℤ) where
  toFun w i := w ⟨i⟩
  invFun f := Finsupp.equivFunOnFinite.symm fun j ↦ f j.down
  left_inv w := by ext; simp
  right_inv f := by ext; simp
  map_add' _ _ := rfl

@[simp] theorem liuCoordEquiv_apply {m : ℕ} (w : ULift.{u} (Fin m) →₀ ℤ) (i : Fin m) :
    liuCoordEquiv m w i = w ⟨i⟩ := rfl

/-- Under `e`, the actual weight map `ε_i ↦ ϖ_i` is the lattice model's `weightMap`. -/
theorem weightEquiv_liuWeights {m : ℕ} (ν : Fin m → Fin t.rank)
    (w : ULift.{u} (Fin m) →₀ ℤ) :
    e.weightEquiv (liuWeights (selectedWeights e ν) (Multiplicative.ofAdd w)).toAdd =
      weightMap t ν (liuCoordEquiv m w) := by
  change e.weightEquiv (Finsupp.linearCombination ℤ _ w) = _
  rw [weightMap_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
  refine Fintype.sum_equiv Equiv.ulift _ _ fun i ↦ ?_
  simp [selectedWeights, liuCoordEquiv_apply]

/-- The root lattice of the actual `G` corresponds to the root lattice `Q` of type `t`. -/
theorem mem_actualRootLattice_iff (x : ULift.{u} (Fin r) →₀ ℤ) :
    Multiplicative.ofAdd x ∈ actualRootLattice U ↔ e.weightEquiv x ∈ rootLattice t ht :=
  actualRootLattice_mem_iff_of_rootDatumEquiv U hred e x

/-- **The paper's generation hypothesis, transported.** If the `ϖ_{ν i}` generate `X/Q` in the
lattice model (`hm`), then the actual characters `selectedWeights e ν` generate
`X^*(Z(G)) = X^*(T_G)/Q` for the actual `G` (Liu v3, Lemma 11.1, p. 146). -/
theorem liuGenerates_of_sup_eq_top {m : ℕ} {ν : Fin m → Fin t.rank}
    (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    LiuGenerates G U (selectedWeights e ν) := by
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (actualRootLattice U) z
  obtain ⟨y, hy, _, ⟨c, rfl⟩, hyc⟩ :=
    AddSubgroup.mem_sup.1 (hm ▸ AddSubgroup.mem_top (e.weightEquiv x.toAdd))
  refine ⟨Multiplicative.ofAdd ((liuCoordEquiv m).symm c), ?_⟩
  simp only [MonoidHom.coe_comp, Function.comp_apply, QuotientGroup.mk'_apply]
  rw [QuotientGroup.eq]
  rw [show ((liuWeights (selectedWeights e ν)) (Multiplicative.ofAdd ((liuCoordEquiv m).symm c)))⁻¹
      * x = Multiplicative.ofAdd (x.toAdd -
        (liuWeights (selectedWeights e ν) (Multiplicative.ofAdd ((liuCoordEquiv m).symm c))).toAdd)
      by rw [sub_eq_neg_add]; rfl]
  rw [mem_actualRootLattice_iff e, map_sub, weightEquiv_liuWeights, AddEquiv.apply_symm_apply,
    ← hyc, add_sub_cancel_right]
  exact hy

/-- Conversely, `LiuGenerates` for the actual `G` gives the lattice condition. -/
theorem sup_eq_top_of_liuGenerates {m : ℕ} {ν : Fin m → Fin t.rank}
    (h : LiuGenerates G U (selectedWeights e ν)) :
    rootLattice t ht ⊔ (weightMap t ν).range = ⊤ := by
  refine eq_top_iff.2 fun μ _ ↦ ?_
  obtain ⟨w, hw⟩ := h (QuotientGroup.mk (Multiplicative.ofAdd (e.weightEquiv.symm μ)))
  simp only [MonoidHom.coe_comp, Function.comp_apply, QuotientGroup.mk'_apply] at hw
  rw [QuotientGroup.eq] at hw
  rw [show (liuWeights (selectedWeights e ν) w)⁻¹ * Multiplicative.ofAdd (e.weightEquiv.symm μ) =
      Multiplicative.ofAdd (e.weightEquiv.symm μ - (liuWeights (selectedWeights e ν) w).toAdd)
      by rw [sub_eq_neg_add]; rfl, mem_actualRootLattice_iff e, map_sub,
    LinearEquiv.apply_symm_apply, show w = Multiplicative.ofAdd w.toAdd from rfl,
    weightEquiv_liuWeights] at hw
  have : μ = (μ - weightMap t ν (liuCoordEquiv m w.toAdd)) + weightMap t ν (liuCoordEquiv m w.toAdd) :=
    (sub_add_cancel _ _).symm
  rw [this]
  exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hw)
    (AddSubgroup.mem_sup_right ⟨_, rfl⟩)

/-- **The paper's generation hypothesis in the lattice model**: the actual `ϖ_i` generate
`X^*(Z(G))` iff `Q ⊔ ⟨ϖ_{ν i}⟩ = X^*(T_G)` for type `t`. -/
theorem liuGenerates_iff {m : ℕ} {ν : Fin m → Fin t.rank} :
    LiuGenerates G U (selectedWeights e ν) ↔ rootLattice t ht ⊔ (weightMap t ν).range = ⊤ :=
  ⟨sup_eq_top_of_liuGenerates e, liuGenerates_of_sup_eq_top e⟩

/-- The index of the simple root `α_i` in the actual root datum of `G`. -/
def actualSimpleIndex (i : Fin t.rank) : Derivation.nontrivialAdjointWeights U.coordinateMap.hom :=
  e.indexEquiv.symm (t.simpleIndex ht i)

/-- **The `ϖ_j` are the fundamental weights of the actual `G`**: `⟨ϖ_j, α_i^∨⟩ = δ_{i, ν j}` for the
simple coroots `α_i^∨` of the actual root datum of `G`. -/
theorem pairing_selectedWeights {m : ℕ} (ν : Fin m → Fin t.rank) (i : Fin t.rank) (j : Fin m) :
    (Functoriality.SplitMaximalTorus.rootDatum hred U).coroot' (actualSimpleIndex e i)
      (selectedWeights e ν j) = if i = ν j then 1 else 0 := by
  rw [← RootPairing.Equiv.coroot'_weightEquiv e, actualSimpleIndex, Equiv.apply_symm_apply,
    selectedWeights, LinearEquiv.apply_symm_apply, fundamentalWeight_pairing]

/-- For the three outer nodes of `D_4` (Liu v3, Lemma 11.1, p. 146). -/
theorem liuGenerates_D4 {ht : (DynkinType.D 4).Valid}
    (e : PinnedSimplyConnectedOfType U hred _ ht) : LiuGenerates G U (selectedWeights e outerD4) :=
  liuGenerates_of_sup_eq_top e (sup_eq_top_D4 ht)

/-- For the two end nodes of `E_6` exchanged by the diagram automorphism. -/
theorem liuGenerates_E6 {ht : DynkinType.E6.Valid}
    (e : PinnedSimplyConnectedOfType U hred _ ht) : LiuGenerates G U (selectedWeights e endsE6) :=
  liuGenerates_of_sup_eq_top e (sup_eq_top_E6 ht)

/-- For the minuscule node of `E_7`. -/
theorem liuGenerates_E7 {ht : DynkinType.E7.Valid}
    (e : PinnedSimplyConnectedOfType U hred _ ht) :
    LiuGenerates G U (selectedWeights e minusculeE7) :=
  liuGenerates_of_sup_eq_top e (sup_eq_top_E7 ht)

include e in
/-- `X^*(Z(G)) = X^*(T_G)/Q` is finite: `det(A) • X ⊆ Q` for the Cartan matrix `A` of `t`. -/
theorem finite_actualCenterCharacters_of_rootDatumEquiv : Finite (ActualCenterCharacters U) := by
  let f : (ULift.{u} (Fin r) →₀ ℤ) →+ Additive (ActualCenterCharacters U) :=
    AddMonoidHom.mk' (fun x ↦ Additive.ofMul (QuotientGroup.mk (Multiplicative.ofAdd x)))
      fun _ _ ↦ rfl
  have hf : Function.Surjective f := fun z ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (actualRootLattice U) z.toMul
    exact ⟨x.toAdd, hx⟩
  have : Module.Finite ℤ (Additive (ActualCenterCharacters U)) :=
    Module.Finite.of_surjective f.toIntLinearMap hf
  have hd := (DynkinType.isFiniteType_cartanMatrix t).det_ne_zero
  have hT : Module.IsTorsion ℤ (Additive (ActualCenterCharacters U)) := by
    intro z
    obtain ⟨x, rfl⟩ := hf z
    refine ⟨⟨t.cartanMatrix.det, mem_nonZeroDivisors_of_ne_zero hd⟩, ?_⟩
    change t.cartanMatrix.det • f x = 0
    rw [← map_zsmul]
    change (QuotientGroup.mk (Multiplicative.ofAdd (t.cartanMatrix.det • x)) :
      ActualCenterCharacters U) = 1
    rw [QuotientGroup.eq_one_iff, mem_actualRootLattice_iff e, map_zsmul]
    exact det_smul_mem_rootLattice t ht _
  have := Module.finite_of_fg_torsion _ hT
  exact Finite.of_equiv _ Additive.toMul

include e in
/-- **`G` is semisimple.** A reductive `G` whose root datum is the simply connected root datum of
a Dynkin type has finite center (`finite_actualCenterCharacters_of_rootDatumEquiv`), hence is
semisimple (Tau Ceti's criterion, any characteristic). -/
theorem semisimple_of_rootDatumEquiv :
    semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G) := by
  have := finite_actualCenterCharacters_of_rootDatumEquiv e
  have : Fintype (ActualCenterCharacters U) := Fintype.ofFinite _
  exact hred.semisimple_of_moduleFinite_centerCoordinate
    (Module.Finite.equiv (_root_.CommHopfAlgCat.ofIso (actualCenterCoordinateIso U hred)).symm.toLinearEquiv)

end
end LiuV3

#print axioms LiuV3.weightEquiv_liuWeights
#print axioms LiuV3.liuGenerates_of_sup_eq_top
#print axioms LiuV3.sup_eq_top_of_liuGenerates
#print axioms LiuV3.liuGenerates_iff
#print axioms LiuV3.pairing_selectedWeights
#print axioms LiuV3.liuGenerates_D4
#print axioms LiuV3.liuGenerates_E6
#print axioms LiuV3.liuGenerates_E7
#print axioms LiuV3.semisimple_of_rootDatumEquiv
