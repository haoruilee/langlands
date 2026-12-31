/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1PerfectTorus
import Functoriality.LiuV3.Lemma11_1Geometry

/-! # Liu v3, Lemma 11.1(1), p. 147, without assuming `D(G) = G`

The proof of Lemma 11.1(1) uses that the paper's split simple group `G` is *perfect*: its
scheme-theoretic derived group `D(G)` is `G`. Here this is proved for every semisimple `G` with a
split maximal torus, over every field (any characteristic, finite fields included):

* `coroots_detect_of_semisimple`: if `⟨χ, α^∨⟩ = 0` for all roots `α`, then `χ = 0` (the center
  `D(X/Q)` is finite, so `nχ ∈ Q` for some `n > 0`, and the root form is nondegenerate on `Q`).
* `derivedDefiningIdeal_eq_bot_of_semisimple`: `D(G) = G`. The derived group contains all root
  groups (`Lemma11_1PerfectRoot`), hence `T` (`Lemma11_1PerfectTorus`), hence is `G` by upstream
  generation (`TauCeti.SplitMaximalTorus.RootGroups.eq_bot_of_le_ker`).
* `lemma11_1_part1_of_semisimple`: `LiuV3.lemma11_1_part1` without the hypothesis `hperf`. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality Functoriality.SplitMaximalTorus
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G] {r : ℕ}

/-- For semisimple `G`, the coroots detect characters: `⟨χ, α^∨⟩ = 0` for every root `α` forces
`χ = 0`. -/
theorem coroots_detect_of_semisimple
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (U : SplitMaximalTorus k G r) (χ : ULift.{u} (Fin r) →₀ ℤ)
    (hχ : ∀ i, (rootDatum hG.reductive U).toLinearMap χ ((rootDatum hG.reductive U).coroot i) = 0) :
    χ = 0 := by
  set P := rootDatum hG.reductive U
  have : Fintype (Derivation.nontrivialAdjointWeights U.coordinateMap.hom) :=
    (Derivation.finite_nontrivialAdjointWeights U.coordinateMap.hom).fintype
  -- `X/Q` is finite, since the center `D(X/Q)` is finite
  have hfin : Finite (ActualCenterCharacters U) := by
    let e := actualCenterCoordinateIso U hG.reductive
    have : Module.Finite k (centerAlgebra G) := hG.moduleFinite_centerCoordinate
    have : Module.Finite k (MonoidAlgebra k (ActualCenterCharacters U)) :=
      Module.Finite.of_surjective e.hom.hom.toLinearMap fun y ↦
        ⟨e.inv.hom y, congrArg (fun f ↦ _root_.CommHopfAlgCat.Hom.hom f y) e.inv_hom_id⟩
    exact Module.Finite.finite_basis (MonoidAlgebra.basis _ k)
  -- so `nχ ∈ Q` for `n = |X/Q| > 0`
  set n := Nat.card (ActualCenterCharacters U)
  have hn : n ≠ 0 := Nat.card_ne_zero.2 ⟨inferInstance, hfin⟩
  have hQ : Multiplicative.ofAdd χ ^ n ∈ actualRootLattice U :=
    (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact pow_card_eq_one')
  have hspan : n • χ ∈ P.rootSpan ℤ := by
    rw [actualRootLattice, ← range_ofAdd_rootDatum_root hG.reductive U] at hQ
    refine Subgroup.closure_induction (p := fun x _ ↦ x.toAdd ∈ P.rootSpan ℤ) ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · exact zero_mem _
    · exact fun _ _ _ _ hx hy ↦ add_mem hx hy
    · exact fun _ _ hx ↦ neg_mem hx
  -- the root form is nondegenerate on `Q`
  have h0 : n • χ = 0 := by
    refine Submodule.disjoint_def.mp P.disjoint_rootSpan_ker_rootForm _ hspan
      (LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ ?_))
    rw [P.rootForm_apply_apply]
    simp [hχ]
  exact (smul_eq_zero.1 h0).resolve_left (by exact_mod_cast hn)

/-- **A semisimple group with a split maximal torus is perfect**: `D(G) = G` as group schemes,
over every field. -/
theorem derivedDefiningIdeal_eq_bot_of_semisimple
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (U : SplitMaximalTorus k G r) : derivedDefiningIdeal (R := k) G = ⊥ := by
  have hH := hG.reductive
  have : Fintype (Derivation.nontrivialAdjointWeights U.coordinateMap.hom) :=
    (Derivation.finite_nontrivialAdjointWeights U.coordinateMap.hom).fintype
  obtain ⟨D⟩ := nonempty_rootGroups hH U
  obtain ⟨b⟩ := (rootDatum hH U).nonempty_base_int
  have hroot (i) := derivedDefiningIdeal_le_ker_rootHom D i
  refine D.eq_bot_of_le_ker hH b
    (le_definingIdeal_of_rootHom D hroot (coroots_detect_of_semisimple hG U)) fun i _ ↦
      ⟨fun f hf ↦ hroot i f hf, fun f hf ↦ hroot _ f hf⟩

variable {m : ℕ} {ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)}

/-- **Liu v3, Lemma 11.1(1), p. 147** (without coroot primitivity; rank of `T_J` unspecified),
for a semisimple `G` with split maximal torus `U` and characters `ϖ_i` generating
`X^*(Z(G))`. Unlike `lemma11_1_part1`, perfectness of `G` is not assumed: it is proved in every
characteristic by `derivedDefiningIdeal_eq_bot_of_semisimple`. -/
theorem lemma11_1_part1_of_semisimple (U : SplitMaximalTorus k G r)
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (hgen : LiuGenerates G U ϖ) : Lemma11_1Part1 G U hG.reductive ϖ :=
  lemma11_1_part1 hG hgen (derivedDefiningIdeal_eq_bot_of_semisimple hG U)

end
end LiuV3

#print axioms LiuV3.coroots_detect_of_semisimple
#print axioms LiuV3.derivedDefiningIdeal_eq_bot_of_semisimple
#print axioms LiuV3.lemma11_1_part1_of_semisimple
