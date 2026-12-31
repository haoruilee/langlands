/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DualGroup
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism

/-! # Liu v3, Lemma 11.1, pp. 146–147: `Δ` acting on the root datum of `J` (lattice model)

A pinned automorphism of `G` with diagram permutation `σ` acts on `X^*(T_G)` (fundamental-weight
coordinates) by `ϖ_i ↦ ϖ_{σ i}`; this is the automorphism `DynkinType.diagramAut` of the simply
connected root datum. If `m` is `Δ`-stable, `Δ` acts on `𝔾ₘ^m` by the permutation `τ` of `m` with
`ν (τ k) = σ (ν k)`, and on `X^*(T_J) ⊆ X^*(T_G) × ℤ^m` by `deltaOn`.

Here `Δ` is a subgroup of the diagram symmetries of `t`, with a homomorphism `τ : Δ → Perm m`
compatible with `ν`. That data corresponds to a group of pinned automorphisms of `G` (by the
isomorphism theorem for pinned groups, not formalized here; seen through the automorphisms they
induce on the based root datum) together with the `Δ`-stability of `m` and the
permutation action on `𝔾ₘ^m`. This file is at the level of lattices and root data only; there is no
action on a group scheme.

* `deltaEquiv hσ hτ`: `deltaOn` as a linear automorphism of `X^*(T_J)`.
* `deltaAutJ hσ hτ`: `Δ` acts by automorphisms of the root datum `rootDatumJ` of `J`: it permutes
  the roots `(α, 0)` as `σ` permutes the roots of `G`, and the coroots accordingly.
* `deltaAutJHom`: the action `Δ →* Aut(rootDatumJ)`.
* `rootDatumAutCongr f`: an isomorphism of root data `f : P ≃ Q` conjugates `Aut Q` to `Aut P`. -/

namespace LiuV3
open TauCeti Module

section AutCongr
variable {ι ι' M M' N N' : Type*} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N]
  [AddCommGroup N'] {P : RootPairing ι ℤ M N} {Q : RootPairing ι' ℤ M' N'}

/-- An isomorphism of root pairings `f : P ≃ Q` transports automorphisms of `Q` to automorphisms
of `P`: `g ↦ f⁻¹ ∘ g ∘ f`. -/
noncomputable def rootDatumAutCongr (f : P.Equiv Q) : Q.Aut →* P.Aut where
  toFun g := RootPairing.Equiv.comp (RootPairing.Equiv.symm _ _ f) (RootPairing.Equiv.comp g f)
  map_one' := by
    apply RootPairing.Equiv.weightHom_injective
    ext x
    simp
  map_mul' g g' := by
    apply RootPairing.Equiv.weightHom_injective
    ext x
    simp

theorem rootDatumAutCongr_weightEquiv_apply (f : P.Equiv Q) (g : Q.Aut) (x : M) :
    (rootDatumAutCongr f g).weightEquiv x = f.weightEquiv.symm (g.weightEquiv (f.weightEquiv x)) := by
  simp [rootDatumAutCongr]

theorem rootDatumAutCongr_indexEquiv_apply (f : P.Equiv Q) (g : Q.Aut) (i : ι) :
    (rootDatumAutCongr f g).indexEquiv i = f.indexEquiv.symm (g.indexEquiv (f.indexEquiv i)) :=
  rfl

end AutCongr

namespace Lemma11_1Lattice

variable {t : DynkinType} {ht : t.Valid} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {ν : κ → Fin t.rank} {σ : Equiv.Perm (Fin t.rank)} {τ : Equiv.Perm κ}

theorem deltaOn_apply (hσ : σ ∈ t.diagramSymmetry) (hτ : ∀ k, ν (τ k) = σ (ν k))
    (x : characterLattice t ht ν) :
    (deltaOn hσ hτ x : (Fin t.rank → ℤ) × (κ → ℤ)) =
      ((x : (Fin t.rank → ℤ) × (κ → ℤ)).1 ∘ σ.symm, (x : (Fin t.rank → ℤ) × (κ → ℤ)).2 ∘ τ.symm) :=
  rfl

omit [Fintype κ] [DecidableEq κ] in
theorem inv_compat (hτ : ∀ k, ν (τ k) = σ (ν k)) (k : κ) : ν (τ⁻¹ k) = σ⁻¹ (ν k) := by
  rw [Equiv.Perm.eq_inv_iff_eq, ← hτ]
  simp

/-- `Δ` acting on `X^*(T_J)` as a linear automorphism (`deltaOn`). -/
noncomputable def deltaEquiv (hσ : σ ∈ t.diagramSymmetry) (hτ : ∀ k, ν (τ k) = σ (ν k)) :
    characterLattice t ht ν ≃ₗ[ℤ] characterLattice t ht ν :=
  AddEquiv.toIntLinearEquiv
    { toFun := deltaOn hσ hτ
      invFun := deltaOn (t.diagramSymmetry.inv_mem hσ) (inv_compat hτ)
      left_inv x := Subtype.ext (Prod.ext (funext fun j ↦ by simp [deltaOn_apply])
        (funext fun j ↦ by simp [deltaOn_apply]))
      right_inv x := Subtype.ext (Prod.ext (funext fun j ↦ by simp [deltaOn_apply])
        (funext fun j ↦ by simp [deltaOn_apply]))
      map_add' := map_add _ }

@[simp] theorem deltaEquiv_apply (hσ : σ ∈ t.diagramSymmetry) (hτ : ∀ k, ν (τ k) = σ (ν k))
    (x : characterLattice t ht ν) : deltaEquiv hσ hτ x = deltaOn hσ hτ x :=
  rfl

theorem deltaOn_rootJ (hσ : σ ∈ t.diagramSymmetry) (hτ : ∀ k, ν (τ k) = σ (ν k))
    (a : Fin t.numRoots) :
    deltaOn hσ hτ (rootJ t ht ν a) = rootJ t ht ν (DynkinType.diagramRootPerm ht hσ a) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (DynkinType.root_diagramRootPerm ht hσ a).symm
  · rfl

/-- **`Δ` acts on the root datum of `J`** (lattice model): `deltaOn` is an automorphism of
`rootDatumJ`, permuting the roots `(α, 0)` by `DynkinType.diagramRootPerm`, and the coroots
`cocharOfG α^∨` accordingly. -/
noncomputable def deltaAutJ (hσ : σ ∈ t.diagramSymmetry) (hτ : ∀ k, ν (τ k) = σ (ν k)) :
    (rootDatumJ t ht ν).Aut where
  weightMap := (deltaEquiv hσ hτ).toLinearMap
  coweightMap := (deltaEquiv hσ hτ).dualMap.toLinearMap
  indexEquiv := DynkinType.diagramRootPerm ht hσ
  weight_coweight_transpose := by
    ext y x
    rfl
  root_weightMap := by
    funext a
    exact deltaOn_rootJ hσ hτ a
  coroot_coweightMap := by
    funext b
    obtain ⟨a, rfl⟩ := (DynkinType.diagramRootPerm ht hσ).surjective b
    refine LinearMap.ext fun x ↦ ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    change cocharOfG t ht ν _ (deltaOn hσ hτ x) = cocharOfG t ht ν _ x
    rw [cocharOfG_apply, cocharOfG_apply, deltaOn_apply, DynkinType.coroot_diagramRootPerm]
    exact comp_equiv_dotProduct_comp_equiv (e := σ.symm) _ _
  bijective_weightMap := (deltaEquiv hσ hτ).bijective
  bijective_coweightMap := (deltaEquiv hσ hτ).dualMap.bijective

@[simp] theorem deltaAutJ_weightEquiv_apply (hσ : σ ∈ t.diagramSymmetry)
    (hτ : ∀ k, ν (τ k) = σ (ν k)) (x : characterLattice t ht ν) :
    (deltaAutJ hσ hτ).weightEquiv x = deltaOn hσ hτ x :=
  rfl

variable (Δ : Subgroup (Equiv.Perm (Fin t.rank))) (hΔ : Δ ≤ t.diagramSymmetry)
  (τΔ : Δ →* Equiv.Perm κ) (hτΔ : ∀ (δ : Δ) k, ν (τΔ δ k) = (δ : Equiv.Perm (Fin t.rank)) (ν k))

/-- **The action of a group `Δ` of pinned automorphisms on the root datum of `J`** (lattice
model). `Δ ≤ diagram symmetries of t`, and `τΔ` is its permutation action on the `Δ`-stable `m`. -/
noncomputable def deltaAutJHom : Δ →* (rootDatumJ t ht ν).Aut where
  toFun δ := deltaAutJ (hΔ δ.2) (hτΔ δ)
  map_one' := by
    apply RootPairing.Equiv.weightHom_injective
    refine LinearEquiv.ext fun x ↦ Subtype.ext ?_
    change (deltaOn (hΔ (1 : Δ).2) (hτΔ 1) x : (Fin t.rank → ℤ) × (κ → ℤ)) = x
    rw [deltaOn_apply]
    ext j
    · rfl
    · simp only [map_one]
      rfl
  map_mul' δ δ' := by
    apply RootPairing.Equiv.weightHom_injective
    refine LinearEquiv.ext fun x ↦ Subtype.ext ?_
    change (deltaOn (hΔ (δ * δ').2) (hτΔ (δ * δ')) x : (Fin t.rank → ℤ) × (κ → ℤ)) =
      deltaOn (hΔ δ.2) (hτΔ δ) (deltaOn (hΔ δ'.2) (hτΔ δ') x)
    rw [deltaOn_apply, deltaOn_apply, deltaOn_apply]
    ext j
    · rfl
    · simp only [map_mul]
      rfl

end Lemma11_1Lattice
end LiuV3

#print axioms LiuV3.rootDatumAutCongr
#print axioms LiuV3.Lemma11_1Lattice.deltaEquiv
#print axioms LiuV3.Lemma11_1Lattice.deltaOn_rootJ
#print axioms LiuV3.Lemma11_1Lattice.deltaAutJ
#print axioms LiuV3.Lemma11_1Lattice.deltaAutJHom
