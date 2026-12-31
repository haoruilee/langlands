/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1LatticeDual

/-!
# Liu v3, Lemma 11.1(1), p. 147: every coroot is primitive in `X_*(T_J)` (lattice model)

The last clause of Lemma 11.1(1), in the lattice model of `Functoriality.LiuV3.Lemma11_1Lattice`
(no group scheme is involved): for every coroot `β^∨` of the simply connected root datum of `G`,
its image `ι β^∨` in `X_*(T_J) = Hom(X*(T_J), ℤ)` is primitive.

The proof is the paper's. Every coroot is obtained from a simple coroot by reflections in simple
roots (Mathlib's `RootPairing.Base.induction_reflect`, the Weyl-conjugacy of every root to a simple
one), the simple coroots form a basis of `X_*(T_G)`, and the coreflections are automorphisms of
`X_*(T_G)`; so every coroot is primitive in `X_*(T_G)`. Since `X_*(T_J)/X_*(T_G)` is free
(`free_coker`, which uses the hypothesis `hm` that the `ϖ_{ν k}` generate `X*(Z(G))`) and `ι` is
injective, primitivity passes to `X_*(T_J)`.
-/

namespace LiuV3.Lemma11_1Lattice

open TauCeti

/-- `v` is primitive: it is not a nontrivial integer multiple, `n • y = v → n = ±1`. -/
def IsPrimitive {V : Type*} [AddCommGroup V] (v : V) : Prop :=
  ∀ (n : ℤ) (y : V), n • y = v → IsUnit n

theorem IsPrimitive.map {V W : Type*} [AddCommGroup V] [AddCommGroup W] {v : V}
    (hv : IsPrimitive v) (e : V ≃+ W) : IsPrimitive (e v) := fun n y h ↦
  hv n (e.symm y) (by rw [← map_zsmul, h, AddEquiv.symm_apply_apply])

theorem isPrimitive_single {r : ℕ} (i : Fin r) : IsPrimitive (Pi.single i 1 : Fin r → ℤ) := fun n y h ↦
  IsUnit.of_mul_eq_one (y i) (by simpa using congrFun h i)

variable (t : DynkinType) (ht : t.Valid)

/-- Every coroot is primitive in `X_*(T_G)` (`G` simply connected). -/
theorem isPrimitive_coroot (j : Fin t.numRoots) :
    IsPrimitive ((t.simplyConnectedRootDatum ht).coroot j) := by
  have := DynkinType.isReduced_simplyConnectedRootDatum t ht
  set P := t.simplyConnectedRootDatum ht
  refine (t.simplyConnectedBase ht).induction_reflect (p := fun j ↦ IsPrimitive (P.coroot j)) j (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    (fun i k hi _ ↦ ?_)
  · rw [RootPairing.coroot_reflectionPerm]
    exact hi.map (P.coreflection i).toAddEquiv
  · rw [DynkinType.mem_support_simplyConnectedBase] at hi
    rw [show i = t.simpleIndex ht ⟨i, hi⟩ from Fin.ext rfl, DynkinType.coroot_simpleIndex]
    exact isPrimitive_single _
  · rw [RootPairing.coroot_reflectionPerm]
    exact hi.map (P.coreflection k).toAddEquiv

variable {t ht} {κ : Type*} [Fintype κ] [DecidableEq κ] {ν : κ → Fin t.rank}

/-- Primitivity passes from `X_*(T_G)` to `X_*(T_J)`, because `ι` is injective with free
cokernel. -/
theorem isPrimitive_cocharOfG (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤)
    {v : Fin t.rank → ℤ} (hv : IsPrimitive v) : IsPrimitive (cocharOfG t ht ν v) := by
  intro n y h
  have := free_coker t ht ν hm
  have hq : n • Submodule.Quotient.mk (p := LinearMap.range (cocharOfG t ht ν)) y = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, h]
    exact LinearMap.mem_range_self _ v
  rcases smul_eq_zero.1 hq with rfl | hy
  · -- `n = 0` would force `v = 0`, which is not primitive.
    rw [zero_smul, eq_comm, ← map_zero (cocharOfG t ht ν)] at h
    have hv0 := cocharOfG_injective t ht ν h
    exact absurd (hv 2 0 (by rw [smul_zero, hv0])) (by decide)
  · obtain ⟨w, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
    rw [← map_zsmul] at h
    exact hv n w (cocharOfG_injective t ht ν h)

/-- **Liu v3, Lemma 11.1(1), p. 147: any coroot is primitive in `X_*(T_J)`** (lattice model). For
every coroot `β^∨` of `G`, its image in `X_*(T_J)` is not a nontrivial integer multiple. The
hypothesis `hm` is the paper's assumption that the `ϖ_{ν k}` generate `X*(Z(G))`. -/
theorem isPrimitive_cocharOfG_coroot (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤)
    (j : Fin t.numRoots) :
    IsPrimitive (cocharOfG t ht ν ((t.simplyConnectedRootDatum ht).coroot j)) :=
  isPrimitive_cocharOfG hm (isPrimitive_coroot t ht j)

end LiuV3.Lemma11_1Lattice

#print axioms LiuV3.Lemma11_1Lattice.isPrimitive_coroot
#print axioms LiuV3.Lemma11_1Lattice.isPrimitive_cocharOfG
#print axioms LiuV3.Lemma11_1Lattice.isPrimitive_cocharOfG_coroot
