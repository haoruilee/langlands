/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1Lattice

/-!
# Liu v3, Lemma 11.1, p. 146-148: the numbers in types `D₄`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂`

Finite computations for `Functoriality.LiuV3.Lemma11_1Lattice`, in the node numbering of
`TauCeti.DynkinType.cartanMatrix` (indices start at `0`). For `D 4` this is Mathlib's
`CartanMatrix.D 4`, whose central node is the index `2` and whose outer nodes are `0, 1, 3`;
for `E₆`, `E₇` and `E₈` it is Bourbaki's numbering, so the end nodes of `E₆` exchanged by the
diagram involution are the indices `0, 5` and the minuscule node of `E₇` is the index `6`.

`2ρ^∨` is computed from `twoRhoCheck_eq_of_mulVec`: it is the unique solution of
`⟨α_i, x⟩ = 2`, and the solution is checked by `decide`.
-/

namespace LiuV3.Lemma11_1Lattice

open TauCeti Matrix

variable {t : DynkinType} (ht : t.Valid)

/-- The paper's sets `m` generate `X*(Z(G))`: a criterion. If for every node `j` some integral
combination of simple roots plus `∑ e_k ϖ_{ν k}` equals `ϖ_j`, then `Q + ⟨ϖ_{ν k}⟩ = X*(T_G)`. -/
theorem sup_eq_top_of_matrix {κ : Type*} [Fintype κ] [DecidableEq κ] {ν : κ → Fin t.rank}
    (C : Matrix (Fin t.rank) (Fin t.rank) ℤ) (E : Matrix (Fin t.rank) κ ℤ)
    (h : C * t.cartanMatrix + E * Matrix.of (fun k j ↦ if j = ν k then (1 : ℤ) else 0) = 1) :
    rootLattice t ht ⊔ (weightMap t ν).range = ⊤ := by
  rw [eq_top_iff]
  intro μ _
  have hj : ∀ j, (Pi.single j 1 : Fin t.rank → ℤ) ∈ rootLattice t ht ⊔ (weightMap t ν).range := by
    intro j
    refine AddSubgroup.mem_sup.2 ⟨C j ᵥ* t.cartanMatrix, ?_, weightMap t ν (E j), ⟨_, rfl⟩, ?_⟩
    · rw [vecMul_eq_sum]
      exact AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _
        (simpleRoot_eq t ht i ▸ simpleRoot_mem t ht i) _
    · funext l
      have := congrFun₂ h j l
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] at this
      simp only [Pi.add_apply, vecMul, dotProduct, weightMap_apply, Finset.sum_apply,
        Pi.smul_apply, fundamentalWeight, Pi.single_apply, smul_eq_mul]
      simpa [eq_comm] using this
  rw [← Finset.univ_sum_single μ]
  refine AddSubgroup.sum_mem _ fun j _ ↦ ?_
  rw [show Pi.single j (μ j) = (μ j) • (Pi.single j 1 : Fin t.rank → ℤ) by
    ext l; simp [Pi.single_apply]]
  exact AddSubgroup.zsmul_mem _ (hj j) (μ j)

/-! ### `D₄` with the three outer nodes -/

/-- The three outer nodes of `D₄`. -/
def outerD4 : Fin 3 → Fin 4 := ![0, 1, 3]

/-- Coefficients of `2ρ^∨` in type `D₄`: `6` at the outer nodes, `10` at the central node. -/
theorem twoRhoCheck_D4 (ht : (DynkinType.D 4).Valid) : twoRhoCheck _ ht = ![6, 6, 10, 6] :=
  twoRhoCheck_eq_of_mulVec _ ht (by decide)

theorem ceilRho_D4 (ht : (DynkinType.D 4).Valid) (k : Fin 3) : ceilRho _ ht outerD4 k = 3 := by
  fin_cases k <;> simp [ceilRho, twoRhoCheck_D4, outerD4]

/-- In type `D₄` the three outer nodes generate `X*(Z(G))`. -/
theorem sup_eq_top_D4 (ht : (DynkinType.D 4).Valid) :
    rootLattice _ ht ⊔ (weightMap _ outerD4).range = ⊤ :=
  sup_eq_top_of_matrix ht !![4, 3, 5, 3; 4, 4, 6, 4; 5, 5, 8, 5; 4, 4, 6, 4]
    !![-2, -1, -1; -2, -1, -2; -2, -2, -2; -2, -2, -1] (by decide)

/-- **Non-vacuity of `hτ` for `D₄`**: triality, which lies in `(D 4).diagramSymmetry`, permutes the
outer nodes, so the paper's `m` is `Δ`-stable and `deltaAct_characterBasis` applies. -/
theorem outerD4_triality :
    ∀ k, outerD4 ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) k) =
      trialityPermD4 (outerD4 k) := by
  decide

example (ht : (DynkinType.D 4).Valid) (x : Fin 4 ⊕ Fin 3) :=
  deltaAct_characterBasis (ht := ht) (ν := outerD4)
    DynkinType.trialityPermD4_mem_diagramSymmetry outerD4_triality x

/-! ### `E₆` with the two exchanged end nodes -/

/-- The two end nodes of `E₆` exchanged by the diagram involution (Bourbaki nodes `1` and `6`). -/
def endsE6 : Fin 2 → Fin 6 := ![0, 5]

/-- **Non-vacuity of `hτ` for `E₆`**: the diagram involution, which lies in `E6.diagramSymmetry`,
exchanges the two end nodes. -/
theorem endsE6_graphPerm : ∀ k, endsE6 (Equiv.swap 0 1 k) = graphPermE6 (endsE6 k) := by
  decide

example (ht : DynkinType.E6.Valid) (x : Fin 6 ⊕ Fin 2) :=
  deltaAct_characterBasis (ht := ht) (ν := endsE6)
    DynkinType.graphPermE6_mem_diagramSymmetry endsE6_graphPerm x

theorem twoRhoCheck_E6 (ht : DynkinType.E6.Valid) : twoRhoCheck _ ht = ![16, 22, 30, 42, 30, 16] :=
  twoRhoCheck_eq_of_mulVec _ ht (by decide)

theorem ceilRho_E6 (ht : DynkinType.E6.Valid) (k : Fin 2) : ceilRho _ ht endsE6 k = 8 := by
  fin_cases k <;> simp [ceilRho, twoRhoCheck_E6, endsE6]

theorem sup_eq_top_E6 (ht : DynkinType.E6.Valid) :
    rootLattice _ ht ⊔ (weightMap _ endsE6).range = ⊤ :=
  sup_eq_top_of_matrix ht
    !![4, 3, 5, 6, 4, 2; 5, 6, 8, 11, 8, 5; 5, 5, 8, 10, 7, 4; 6, 7, 10, 14, 10, 6;
      4, 4, 6, 8, 6, 3; 4, 4, 6, 8, 6, 4]
    !![-2, 0; -2, -2; -2, -1; -2, -2; -2, 0; -2, -1] (by decide)

/-! ### `E₇` with the minuscule node -/

/-- The minuscule node of `E₇` (Bourbaki node `7`). -/
def minusculeE7 : Fin 1 → Fin 7 := ![6]

theorem twoRhoCheck_E7 (ht : DynkinType.E7.Valid) :
    twoRhoCheck _ ht = ![34, 49, 66, 96, 75, 52, 27] :=
  twoRhoCheck_eq_of_mulVec _ ht (by decide)

theorem ceilRho_E7 (ht : DynkinType.E7.Valid) (k : Fin 1) : ceilRho _ ht minusculeE7 k = 14 := by
  fin_cases k
  simp [ceilRho, twoRhoCheck_E7, minusculeE7]

/-- In type `E₇`, `ζ` has the coordinate `1`: it is the identity cocharacter of the centre `𝔾ₘ`. -/
theorem zeta_E7 (ht : DynkinType.E7.Valid) : zeta _ ht minusculeE7 = fun _ ↦ 1 := by
  funext k
  fin_cases k
  simp [zeta, twoRhoCheck_E7, minusculeE7]

theorem sup_eq_top_E7 (ht : DynkinType.E7.Valid) :
    rootLattice _ ht ⊔ (weightMap _ minusculeE7).range = ⊤ :=
  sup_eq_top_of_matrix ht
    !![4, 5, 7, 10, 8, 6, 4; 3, 5, 6, 9, 7, 5, 3; 5, 7, 10, 14, 11, 8, 5; 6, 9, 12, 18, 14, 10, 6;
      4, 6, 8, 12, 10, 7, 4; 4, 6, 8, 12, 10, 8, 5; 2, 3, 4, 6, 5, 4, 3]
    !![-2; -1; -2; -2; -1; -2; -1] (by decide)

/-! ### `ρ^∨ ∈ X_*(T_G)` in types `D₄`, `E₆`, `E₈`, `F₄`, `G₂`, but not `E₇` -/

theorem twoRhoCheck_E8 (ht : DynkinType.E8.Valid) :
    twoRhoCheck _ ht = ![92, 136, 182, 270, 220, 168, 114, 58] :=
  twoRhoCheck_eq_of_mulVec _ ht (by decide)

theorem twoRhoCheck_F4 (ht : DynkinType.F4.Valid) : twoRhoCheck _ ht = ![22, 42, 30, 16] :=
  twoRhoCheck_eq_of_mulVec _ ht (by decide)

theorem twoRhoCheck_G2 (ht : DynkinType.G2.Valid) : twoRhoCheck _ ht = ![6, 10] :=
  twoRhoCheck_eq_of_mulVec _ ht (by decide)

/-- `ρ^∨ ∈ X_*(T_G)`, i.e. `2ρ^∨ = 2r` for some `r`, iff every coordinate of `2ρ^∨` is even. -/
theorem exists_two_smul_eq_iff {ι : Type*} (v : ι → ℤ) :
    (∃ r : ι → ℤ, (2 : ℤ) • r = v) ↔ ∀ j, Even (v j) := by
  constructor
  · rintro ⟨r, rfl⟩ j
    exact ⟨r j, by simp [two_mul]⟩
  · intro h
    choose r hr using h
    exact ⟨r, funext fun j ↦ by simp [hr j, two_mul]⟩

/-- **Liu v3, Lemma 11.1(3), p. 147: `ρ^∨ ∈ X_*(T_G)` in the types `D₄`, `E₆`, `E₈`, `F₄`, `G₂`.**
Hence `κ = ρ^∨` there (`kappa_eq_cocharOfG`). -/
theorem rhoCheck_mem :
    (∀ ht : (DynkinType.D 4).Valid, ∃ r, (2 : ℤ) • r = twoRhoCheck _ ht) ∧
    (∀ ht : DynkinType.E6.Valid, ∃ r, (2 : ℤ) • r = twoRhoCheck _ ht) ∧
    (∀ ht : DynkinType.E8.Valid, ∃ r, (2 : ℤ) • r = twoRhoCheck _ ht) ∧
    (∀ ht : DynkinType.F4.Valid, ∃ r, (2 : ℤ) • r = twoRhoCheck _ ht) ∧
    (∀ ht : DynkinType.G2.Valid, ∃ r, (2 : ℤ) • r = twoRhoCheck _ ht) := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun ht ↦ ?_, fun ht ↦ ?_, fun ht ↦ ?_⟩ <;>
    rw [exists_two_smul_eq_iff]
  · rw [twoRhoCheck_D4]; show ∀ j : Fin 4, Even ((![6, 6, 10, 6] : Fin 4 → ℤ) j); decide
  · rw [twoRhoCheck_E6]
    show ∀ j : Fin 6, Even ((![16, 22, 30, 42, 30, 16] : Fin 6 → ℤ) j); decide
  · rw [twoRhoCheck_E8]
    show ∀ j : Fin 8, Even ((![92, 136, 182, 270, 220, 168, 114, 58] : Fin 8 → ℤ) j); decide
  · rw [twoRhoCheck_F4]; show ∀ j : Fin 4, Even ((![22, 42, 30, 16] : Fin 4 → ℤ) j); decide
  · rw [twoRhoCheck_G2]; show ∀ j : Fin 2, Even ((![6, 10] : Fin 2 → ℤ) j); decide

/-- In type `E₇`, `ρ^∨ ∉ X_*(T_G)`, so `κ ≠ ρ^∨` (`two_smul_kappa_eq_iff`). -/
theorem rhoCheck_not_mem_E7 (ht : DynkinType.E7.Valid) :
    ¬ ∃ r, (2 : ℤ) • r = twoRhoCheck _ ht := by
  rw [exists_two_smul_eq_iff, twoRhoCheck_E7]
  show ¬ ∀ j : Fin 7, Even ((![34, 49, 66, 96, 75, 52, 27] : Fin 7 → ℤ) j)
  decide

end LiuV3.Lemma11_1Lattice

#print axioms LiuV3.Lemma11_1Lattice.sup_eq_top_of_matrix
#print axioms LiuV3.Lemma11_1Lattice.twoRhoCheck_D4
#print axioms LiuV3.Lemma11_1Lattice.ceilRho_D4
#print axioms LiuV3.Lemma11_1Lattice.sup_eq_top_D4
#print axioms LiuV3.Lemma11_1Lattice.twoRhoCheck_E6
#print axioms LiuV3.Lemma11_1Lattice.ceilRho_E6
#print axioms LiuV3.Lemma11_1Lattice.sup_eq_top_E6
#print axioms LiuV3.Lemma11_1Lattice.twoRhoCheck_E7
#print axioms LiuV3.Lemma11_1Lattice.ceilRho_E7
#print axioms LiuV3.Lemma11_1Lattice.zeta_E7
#print axioms LiuV3.Lemma11_1Lattice.sup_eq_top_E7
#print axioms LiuV3.Lemma11_1Lattice.exists_two_smul_eq_iff
#print axioms LiuV3.Lemma11_1Lattice.rhoCheck_mem
#print axioms LiuV3.Lemma11_1Lattice.outerD4_triality
#print axioms LiuV3.Lemma11_1Lattice.endsE6_graphPerm
#print axioms LiuV3.Lemma11_1Lattice.rhoCheck_not_mem_E7
