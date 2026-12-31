/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1RootsJCorootActual
import Functoriality.LiuV3.Lemma11_1DualGroupRootData

/-!
# Liu v3, Lemma 11.1(4), p. 147-148: the morphism of actual root data `Ψ(J) → Ψ(G)` (ROOT-DATUM level)

> (4) [...] `Ĵ → Ĝ` is surjective. The kernel `A` of `Ĵ → Ĝ` is a central torus with character group
> `X_*(J/G)`, and `dim A = #m`.

**Direction.** The inclusion `G ⊂ J` gives a morphism of root data `f : Ψ(J, S) → Ψ(G, T_G)` in Mathlib's sense: on
characters it is restriction `X^*(S) → X^*(T_G)`, on cocharacters the inclusion `X_*(T_G) → X_*(S)`. The cocharacters
are the characters of the dual tori, so `f.coweightMap` is the map on characters of `T_Ĵ → T_Ĝ`, and upstream
`DualGroup.PinnedHom f Jd Gd` is a homomorphism `Ĵ → Ĝ`.

## Main definitions and results

* `baseJ`: the base of the lattice model `rootDatumJ` with simple roots `(α_i, 0)` and simple coroots
  `cocharOfG α_i^∨`, for a base of the simply connected root datum of `G`.
* `liuDualHom e ν hJ S hS : Ψ(J, S) → Ψ(G, T_G)`: the composite of `liuRootDatumEquivJ` (`Lemma11_1RootsJCorootActual.lean`)
  (`Ψ(J, S) ≃ rootDatumJ`), the lattice-model `rootDatumHom`, and `e⁻¹` (`e : Ψ(G, T_G) ≃ Ψ_sc(t)`).
* `liuDualHom_coweightMap_injective`: `X_*(T_G) → X_*(S)` is injective (so `T_Ĵ → T_Ĝ` is surjective).
* `liuDualHomCokerEquiv`, `liuDualHom_coker`: its cokernel is the lattice-model cokernel, `≃ X_*(J/G)`, free (in
  particular torsion-free) of rank `#m`; hypothesis `hm` is the paper's generation hypothesis in lattice form.
* `liuBaseG`, `liuBaseJ`, `liuBaseG_support`: bases of `Ψ(G, T_G)` (the pinning's) and `Ψ(J, S)` such that `f` maps
  the base to the base, as upstream `DualGroup.nonempty_pinnedHom` needs.

Hypotheses beyond the paper: none; `hJ`, `S`, `hS` (reductivity of `J`, a split maximal torus of rank `r + m` cut out
by `T_J`) are Lemma 11.1(1) (`Lemma11_1Part1`), and `k : Type` (universe 0) because upstream `DualGroup` is stated in
universe 0. The group-level application is `Lemma11_1DualGroupApplyDual.lean`.
-/

set_option linter.unusedSectionVars false

namespace LiuV3

open CategoryTheory TauCeti Lemma11_1Lattice Module

section Lattice

variable (t : DynkinType) (ht : t.Valid) {κ : Type*} [Fintype κ] [DecidableEq κ] (ν : κ → Fin t.rank)

/-- Elements of the additive closure of roots of `J` (lattice model) have second coordinate `0`. -/
private theorem snd_eq_zero_of_mem_closure {s : Set (Fin t.numRoots)} {x : characterLattice t ht ν}
    (hx : x ∈ AddSubmonoid.closure ((rootDatumJ t ht ν).root '' s)) :
    (x : (Fin t.rank → ℤ) × (κ → ℤ)).2 = 0 := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, -, rfl⟩ := hx
    rfl
  | zero => rfl
  | add x y _ _ hx hy =>
    change (x : (Fin t.rank → ℤ) × (κ → ℤ)).2 + (y : (Fin t.rank → ℤ) × (κ → ℤ)).2 = 0
    rw [hx, hy, add_zero]

/-- **A base of the root datum of `J`** (lattice model) with the same simple roots as a base `b` of the root datum of
`G`: the simple roots of `J` are the `(α_i, 0)` and its simple coroots the `cocharOfG α_i^∨`. -/
noncomputable def baseJ (b : (t.simplyConnectedRootDatum ht).Base) : (rootDatumJ t ht ν).Base where
  support := b.support
  linearIndepOn_root := LinearIndependent.of_comp (restrictToG t ht ν) b.linearIndepOn_root
  linearIndepOn_coroot :=
    b.linearIndepOn_coroot.map' (cocharOfG t ht ν) (LinearMap.ker_eq_bot.2 (cocharOfG_injective t ht ν))
  root_mem_or_neg_mem i := by
    have hmap : (AddSubmonoid.closure ((rootDatumJ t ht ν).root '' b.support)).map
        (restrictToG t ht ν).toAddMonoidHom =
        AddSubmonoid.closure ((t.simplyConnectedRootDatum ht).root '' b.support) := by
      rw [AddMonoidHom.map_mclosure, ← Set.image_comp]
      rfl
    have key {y : Fin t.rank → ℤ} (hy : y ∈ AddSubmonoid.closure ((t.simplyConnectedRootDatum ht).root '' b.support))
        {z : characterLattice t ht ν} (hz : restrictToG t ht ν z = y)
        (hz2 : (z : (Fin t.rank → ℤ) × (κ → ℤ)).2 = 0) :
        z ∈ AddSubmonoid.closure ((rootDatumJ t ht ν).root '' b.support) := by
      rw [← hmap] at hy
      obtain ⟨x, hx, hxy⟩ := hy
      have : x = z := Subtype.ext (Prod.ext (hxy.trans hz.symm)
        ((snd_eq_zero_of_mem_closure t ht ν hx).trans hz2.symm))
      exact this ▸ hx
    refine (b.root_mem_or_neg_mem i).imp (fun h ↦ key h rfl rfl) (fun h ↦ key h ?_ ?_)
    · rw [map_neg]
      rfl
    · change -(0 : κ → ℤ) = 0
      exact neg_zero
  coroot_mem_or_neg_mem i := by
    have hmap : AddSubmonoid.closure ((rootDatumJ t ht ν).coroot '' b.support) =
        (AddSubmonoid.closure ((t.simplyConnectedRootDatum ht).coroot '' b.support)).map
          (cocharOfG t ht ν).toAddMonoidHom := by
      rw [AddMonoidHom.map_mclosure, ← Set.image_comp]
      rfl
    rw [hmap]
    refine (b.coroot_mem_or_neg_mem i).imp (fun h ↦ AddSubmonoid.mem_map_of_mem _ h) (fun h ↦ ?_)
    have := AddSubmonoid.mem_map_of_mem (cocharOfG t ht ν).toAddMonoidHom h
    rwa [map_neg] at this

@[simp] theorem baseJ_support (b : (t.simplyConnectedRootDatum ht).Base) :
    (baseJ t ht ν b).support = b.support := rfl

end Lattice

section Actual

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

local notation "PJ" => Functoriality.SplitMaximalTorus.rootDatum hJ S
local notation "PG" => Functoriality.SplitMaximalTorus.rootDatum hred U
local notation "EJ" => liuRootDatumEquivJ e ν hJ S hS

/-- **The morphism of actual root data `f : Ψ(J, S) → Ψ(G, T_G)` induced by `G ⊂ J`**: the isomorphism
`Ψ(J, S) ≃ rootDatumJ` of `Lemma11_1RootsJCorootActual.lean`, the lattice-model morphism `rootDatumHom`, and the
inverse of the pinning `e : Ψ(G, T_G) ≃ Ψ_sc(t)`. On cocharacters it is `X_*(T_G) → X_*(S)`; on the dual side this is
the map `X^*(T_Ĝ) → X^*(T_Ĵ)` of `T_Ĵ → T_Ĝ`. -/
noncomputable def liuDualHom : (PJ).Hom (PG) :=
  RootPairing.Hom.comp (RootPairing.Equiv.symm _ _ e).toHom ((rootDatumHom t ht (κ := Fin m) ν).comp (EJ).toHom)

theorem liuDualHom_coweightMap :
    (liuDualHom e ν hJ S hS).coweightMap = (EJ).toHom.coweightMap ∘ₗ cocharOfG t ht ν ∘ₗ
      (RootPairing.Equiv.symm _ _ e).toHom.coweightMap := rfl

/-- **`T_Ĵ → T_Ĝ` is surjective** (actual root data): the map on cocharacters of `f` is injective. -/
theorem liuDualHom_coweightMap_injective : Function.Injective (liuDualHom e ν hJ S hS).coweightMap := by
  rw [liuDualHom_coweightMap, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (EJ).bijective_coweightMap.1.comp
    ((cocharOfG_injective t ht ν).comp (RootPairing.Equiv.symm _ _ e).bijective_coweightMap.1)

/-- The cokernel of `f` on cocharacters is the lattice-model cokernel `coker ι`. -/
noncomputable def liuDualHomCokerEquiv :
    (Dual ℤ (characterLattice t ht ν) ⧸ LinearMap.range (cocharOfG t ht ν)) ≃ₗ[ℤ]
      ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) :=
  Submodule.Quotient.equiv _ _ (EJ).coweightEquiv (by
    rw [liuDualHom_coweightMap, ← LinearMap.comp_assoc,
      LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.2 (RootPairing.Equiv.symm _ _ e).bijective_coweightMap.2), LinearMap.range_comp]
    rfl)

variable {e ν} in
/-- **The kernel of `T_Ĵ → T_Ĝ` has character group `X_*(J/G)`, free of rank `#m`** (actual root data). Here
`hm` is the lattice form of the paper's hypothesis that the `ϖ_i`, `i ∈ m`, generate `X^*(Z(G))`; it follows from
`LiuGenerates` (`sup_eq_top_of_liuGenerates`). -/
theorem liuDualHom_coker (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    Nonempty (((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) ≃ₗ[ℤ]
      Dual ℤ (quotientCharacters t ht ν)) ∧
    Module.Free ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) ∧
    Module.IsTorsionFree ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) ∧
    Module.finrank ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) = m := by
  have e₁ := liuDualHomCokerEquiv e ν hJ S hS
  have : Module.Free ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) :=
    have := free_coker t ht ν hm
    Module.Free.of_equiv e₁
  refine ⟨⟨e₁.symm.trans (cokerEquiv hm)⟩, this, inferInstance, ?_⟩
  rw [← e₁.finrank_eq, finrank_coker t ht ν hm, Fintype.card_fin]

/-- The base of `Ψ(G, T_G)` of the pinning: Tau Ceti's base of `Ψ_sc(t)`, transported by `e⁻¹`. -/
noncomputable def liuBaseG : (PG).Base := (t.simplyConnectedBase ht).map (RootPairing.Equiv.symm _ _ e)

/-- A base of `Ψ(J, S)`: the base `baseJ` of the lattice model (simple roots `(α_i, 0)`), transported to `Ψ(J, S)`. -/
noncomputable def liuBaseJ : (PJ).Base :=
  (baseJ t ht ν (t.simplyConnectedBase ht)).map (RootPairing.Equiv.symm _ _ (EJ))

/-- **`f` maps the base to the base**, the hypothesis of upstream `DualGroup.nonempty_pinnedHom`. -/
theorem liuBaseG_support :
    (liuBaseG e).support = (liuBaseJ e ν hJ S hS).support.map (liuDualHom e ν hJ S hS).indexEquiv.toEmbedding := by
  classical
  rw [Finset.map_eq_image, liuBaseG, liuBaseJ, RootPairing.Base.support_map_eq, RootPairing.Base.support_map_eq,
    baseJ_support, Finset.image_image]
  refine Finset.image_congr fun x _ ↦ ?_
  simp [liuDualHom]
  rfl

end Actual

end LiuV3

#print axioms LiuV3.baseJ
#print axioms LiuV3.liuDualHom
#print axioms LiuV3.liuDualHom_coweightMap_injective
#print axioms LiuV3.liuDualHomCokerEquiv
#print axioms LiuV3.liuDualHom_coker
#print axioms LiuV3.liuBaseG_support
