/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1LatticeDual

/-!
# Liu v3, Lemma 11.1(4), p. 147-148: the dual groups, at the level of ROOT DATA (lattice model)

> (4) The dual group `Ĵ` has a simply connected derived group, and `Ĵ → Ĝ` is surjective. The
> kernel `A` of `Ĵ → Ĝ` is a central torus with character group `X_*(J/G)`, and `dim A = #m`.

**Level.** Everything here is about root data, in the lattice model of
`Functoriality.LiuV3.Lemma11_1Lattice`. No complex group `Ĵ`, `Ĝ` and no homomorphism of groups
`Ĵ → Ĝ` is constructed (see the report: the upstream `DualGroup`/`PinnedHom` files are not
importable here, and upstream has no surjectivity result for pinned homomorphisms whose map on
cocharacters is injective).

* `rootDatumJ`: the root datum of `J` (lattice model). Its characters are `X*(T_J)`
  (`characterLattice`), its cocharacters `X_*(T_J) = Hom(X*(T_J), ℤ)`, its roots are the roots
  `(α, 0)` of `G` and its coroots the images `cocharOfG α^∨` of the coroots of `G`. The root
  datum of `Ĵ` is its dual `(rootDatumJ).flip`, and the one of `Ĝ` is the dual of the pinned
  simply connected root datum of `G`.
* `rootDatumHom`: the morphism of root data induced by `G ⊂ J`: restriction of characters
  `X*(T_J) → X*(T_G)`, and `ι = cocharOfG : X_*(T_G) → X_*(T_J)` on cocharacters. On the dual
  side `ι` is the map of character groups `X*(T_Ĝ) → X*(T_Ĵ)` of `T_Ĵ → T_Ĝ`.

The paper's proof, item by item (`lemma11_1_part4_rootDatum` collects them):
* "the coroots of `Ĵ` are the roots of `J`, the simple ones are part of a basis of `X*(T_J)`, so the
  derived group of `Ĵ` is simply connected": `isTorsionFree_quotient_corootSpan_dual`, the
  upstream criterion (`HasSimplyConnectedDerivedGroup` asks exactly for this quotient by the
  coroot span to be torsion-free) for the root datum of `Ĵ`.
* "`T_Ĵ → T_Ĝ` is given by `X_*(T_G) ⊂ X_*(T_J)`, whose cokernel `X_*(J/G)` is torsion free of rank
  `#m`": `coweightMap_injective`, and `cokerEquiv`, `free_coker`, `finrank_coker` of
  `Lemma11_1LatticeDual.lean` (`rootDatumHom_coweightMap` identifies the maps).
* "the roots of `Ĵ` are the coroots of `G`, so they are trivial on `A`": `dual_root_mem_range`,
  every root of the dual root datum lies in the image of `X*(T_Ĝ)`, i.e. is trivial on the kernel.

Not formalized: the passage from these lattice statements to the groups (a homomorphism of tori is
surjective iff its map on characters is injective, its kernel is a torus iff the cokernel is
torsion-free, `Ĵ → Ĝ` is surjective since it is surjective on maximal tori and on root groups).
-/

set_option linter.unusedSectionVars false

namespace LiuV3.Lemma11_1Lattice

open TauCeti Module

variable (t : DynkinType) (ht : t.Valid) {κ : Type*} [Fintype κ] [DecidableEq κ] (ν : κ → Fin t.rank)

instance : Module.Free ℤ (characterLattice t ht ν) := .of_basis (characterBasis t ht ν)

instance : Module.Finite ℤ (characterLattice t ht ν) := .of_basis (characterBasis t ht ν)

/-- Restriction of characters `X*(T_J) → X*(T_G)`, `(μ, e) ↦ μ`. -/
noncomputable def restrictToG : characterLattice t ht ν →ₗ[ℤ] (Fin t.rank → ℤ) :=
  (LinearMap.fst ℤ _ _).comp (characterLattice t ht ν).toIntSubmodule.subtype

@[simp] theorem restrictToG_apply (x : characterLattice t ht ν) :
    restrictToG t ht ν x = (x : (Fin t.rank → ℤ) × (κ → ℤ)).1 := rfl

theorem cocharOfG_apply' (l : Fin t.rank → ℤ) (x : characterLattice t ht ν) :
    cocharOfG t ht ν l x = (t.simplyConnectedRootDatum ht).toLinearMap (restrictToG t ht ν x) l := rfl

/-- A root `α` of `G`, as the character `(α, 0)` of `T_J`. -/
noncomputable def rootJ (j : Fin t.numRoots) : characterLattice t ht ν :=
  ⟨((t.simplyConnectedRootDatum ht).root j, 0), by
    change _ - weightMap t ν 0 ∈ rootLattice t ht
    rw [map_zero, sub_zero]
    exact Submodule.subset_span ⟨j, rfl⟩⟩

@[simp] theorem restrictToG_rootJ (j : Fin t.numRoots) :
    restrictToG t ht ν (rootJ t ht ν j) = (t.simplyConnectedRootDatum ht).root j := rfl

/-- **The root datum of `J`** (lattice model), Liu v3, Lemma 11.1(1),(4): characters `X*(T_J)`,
cocharacters `X_*(T_J)`, roots `(α, 0)` and coroots `cocharOfG α^∨` for the roots `α` of `G`. -/
noncomputable def rootDatumJ :
    RootDatum (Fin t.numRoots) (characterLattice t ht ν) (Dual ℤ (characterLattice t ht ν)) where
  toLinearMap := Dual.eval ℤ _
  root := ⟨rootJ t ht ν, fun i j h ↦
    (t.simplyConnectedRootDatum ht).root.injective (congrArg (restrictToG t ht ν) h)⟩
  coroot := ⟨fun j ↦ cocharOfG t ht ν ((t.simplyConnectedRootDatum ht).coroot j),
    (cocharOfG_injective t ht ν).comp (t.simplyConnectedRootDatum ht).coroot.injective⟩
  root_coroot_two j := (t.simplyConnectedRootDatum ht).root_coroot_two j
  reflectionPerm := (t.simplyConnectedRootDatum ht).reflectionPerm
  reflectionPerm_root i j := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (t.simplyConnectedRootDatum ht).reflectionPerm_root i j
    · change (0 : κ → ℤ) - (_ : ℤ) • (0 : κ → ℤ) = 0
      simp
  reflectionPerm_coroot i j := by
    change cocharOfG t ht ν _ - (t.simplyConnectedRootDatum ht).toLinearMap
      ((t.simplyConnectedRootDatum ht).root i) ((t.simplyConnectedRootDatum ht).coroot j) •
        cocharOfG t ht ν _ = cocharOfG t ht ν _
    rw [← map_smul, ← map_sub, (t.simplyConnectedRootDatum ht).reflectionPerm_coroot i j]

/-- **The morphism of root data induced by `G ⊂ J`** (lattice model): restriction of characters
`X*(T_J) → X*(T_G)`, and `ι = cocharOfG : X_*(T_G) → X_*(T_J)` on cocharacters. Seen on the dual
side, `ι` is the map `X*(T_Ĝ) → X*(T_Ĵ)` of `T_Ĵ → T_Ĝ` (Liu v3, Lemma 11.1(4), proof, p. 148). -/
noncomputable def rootDatumHom : (rootDatumJ t ht ν).Hom (t.simplyConnectedRootDatum ht) where
  weightMap := restrictToG t ht ν
  coweightMap := cocharOfG t ht ν
  indexEquiv := .refl _
  weight_coweight_transpose := by
    refine LinearMap.ext fun l ↦ LinearMap.ext fun x ↦ ?_
    simp [rootDatumJ, DynkinType.toLinearMap_simplyConnectedRootDatum_apply_apply]
  root_weightMap := rfl
  coroot_coweightMap := rfl

@[simp] theorem rootDatumHom_coweightMap :
    (rootDatumHom t ht ν).coweightMap = cocharOfG t ht ν := rfl

/-- The map from the root lattice `Q` of `G` to `X*(T_J)`, `q ↦ (q, 0)`. -/
private noncomputable def rootLatticeToJ : rootLattice t ht →ₗ[ℤ] characterLattice t ht ν where
  toFun q := ⟨((q : Fin t.rank → ℤ), 0), by
    change _ - weightMap t ν 0 ∈ rootLattice t ht
    simp⟩
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)

/-- The roots of `J` span the subgroup generated by the simple roots `(α_i, 0)`, which are the
basis vectors `characterBasis (inl i)` of Liu v3, Lemma 11.1(2). -/
theorem rootSpan_rootDatumJ :
    (rootDatumJ t ht ν).rootSpan ℤ = Submodule.span ℤ (characterBasis t ht ν '' Set.range Sum.inl) := by
  have hb (i : Fin t.rank) : rootLatticeToJ t ht ν (rootLatticeBasis t ht i) = characterBasis t ht ν (.inl i) :=
    Subtype.ext (by
      rw [coe_characterBasis_inl]
      simp [rootLatticeToJ, rootLatticeBasis])
  have himg : Submodule.span ℤ (characterBasis t ht ν '' Set.range Sum.inl) =
      LinearMap.range (rootLatticeToJ t ht ν) := by
    rw [LinearMap.range_eq_map, ← (rootLatticeBasis t ht).span_eq, Submodule.map_span, ← Set.range_comp,
      ← Set.range_comp]
    exact congrArg _ (congrArg Set.range (funext hb)).symm
  rw [himg]
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨⟨_, Submodule.subset_span ⟨j, rfl⟩⟩, rfl⟩
  · rw [← himg]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨t.simpleIndex ht i, Subtype.ext ?_⟩
    rw [coe_characterBasis_inl]
    rfl

/-- **Liu v3, Lemma 11.1(4), p. 148: the derived group of `Ĵ` is simply connected** (root-datum
level). For the root datum `(rootDatumJ).flip` of `Ĵ`, the quotient of the cocharacters of `T_Ĵ`
(i.e. `X*(T_J)`) by the coroot span (i.e. the span of the roots of `J`) is torsion-free. This is the
condition defining upstream `HasSimplyConnectedDerivedGroup`. Proof as in the paper: the simple
roots of `J` are part of the basis `characterBasis` of `X*(T_J)`. -/
theorem isTorsionFree_quotient_corootSpan_dual :
    Module.IsTorsionFree ℤ (characterLattice t ht ν ⧸ (rootDatumJ t ht ν).flip.corootSpan ℤ) := by
  have hspan : (rootDatumJ t ht ν).flip.corootSpan ℤ =
      Submodule.span ℤ (characterBasis t ht ν '' Set.range Sum.inl) := by
    rw [← rootSpan_rootDatumJ]
    rfl
  rw [hspan, Submodule.isTorsionFree_quotient_iff]
  intro c z hc hz
  rw [Module.Basis.mem_span_image] at hz ⊢
  rwa [map_smul, Finsupp.support_smul_eq hc.ne_zero] at hz

/-- **Liu v3, Lemma 11.1(4), p. 148: `T_Ĵ → T_Ĝ` is surjective** (root-datum level): its map on
characters `X*(T_Ĝ) = X_*(T_G) → X_*(T_J) = X*(T_Ĵ)` is injective. -/
theorem coweightMap_injective : Function.Injective (rootDatumHom t ht ν).coweightMap :=
  cocharOfG_injective t ht ν

/-- **Liu v3, Lemma 11.1(4), p. 148: the kernel `A` is central** (root-datum level): every root of
`Ĵ` (a coroot of `J`) lies in the image of `X*(T_Ĝ)`, so it is trivial on `A`. -/
theorem dual_root_mem_range (j : Fin t.numRoots) :
    (rootDatumJ t ht ν).flip.root j ∈ LinearMap.range (rootDatumHom t ht ν).coweightMap :=
  ⟨(t.simplyConnectedRootDatum ht).coroot j, rfl⟩

/-- **Liu v3, Lemma 11.1(4), p. 147-148, at the level of root data (lattice model).** For the
morphism of root data `f = rootDatumHom` of `G ⊂ J`, with `ι = f.coweightMap`:
* the derived group of `Ĵ` is simply connected: `X*(T_J) / ℤΦ(J)` is torsion-free, where `ℤΦ(J)`
  is the coroot span of the dual root datum;
* `T_Ĵ → T_Ĝ` is surjective: `ι` is injective;
* the kernel `A` has `X*(A) = coker ι ≃ X_*(J/G)`, free (`A` is a torus) of rank `#m`;
* `A` is central: the roots of `Ĵ` lie in the image of `ι`.
The hypothesis `hm` is the paper's: the `ϖ_i`, `i ∈ m`, generate `X*(Z(G)) = X*(T_G)/Q`. -/
theorem lemma11_1_part4_rootDatum (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    Module.IsTorsionFree ℤ (characterLattice t ht ν ⧸ (rootDatumJ t ht ν).flip.corootSpan ℤ) ∧
    Function.Injective (rootDatumHom t ht ν).coweightMap ∧
    Nonempty ((Dual ℤ (characterLattice t ht ν) ⧸ LinearMap.range (rootDatumHom t ht ν).coweightMap) ≃ₗ[ℤ]
      Dual ℤ (quotientCharacters t ht ν)) ∧
    Module.Free ℤ (Dual ℤ (characterLattice t ht ν) ⧸ LinearMap.range (rootDatumHom t ht ν).coweightMap) ∧
    Module.finrank ℤ (Dual ℤ (characterLattice t ht ν) ⧸ LinearMap.range (rootDatumHom t ht ν).coweightMap) =
      Fintype.card κ ∧
    ∀ j, (rootDatumJ t ht ν).flip.root j ∈ LinearMap.range (rootDatumHom t ht ν).coweightMap :=
  ⟨isTorsionFree_quotient_corootSpan_dual t ht ν, coweightMap_injective t ht ν, ⟨cokerEquiv hm⟩,
    free_coker t ht ν hm, finrank_coker t ht ν hm, dual_root_mem_range t ht ν⟩

end LiuV3.Lemma11_1Lattice

#print axioms LiuV3.Lemma11_1Lattice.rootDatumJ
#print axioms LiuV3.Lemma11_1Lattice.rootDatumHom
#print axioms LiuV3.Lemma11_1Lattice.rootSpan_rootDatumJ
#print axioms LiuV3.Lemma11_1Lattice.isTorsionFree_quotient_corootSpan_dual
#print axioms LiuV3.Lemma11_1Lattice.coweightMap_injective
#print axioms LiuV3.Lemma11_1Lattice.dual_root_mem_range
#print axioms LiuV3.Lemma11_1Lattice.lemma11_1_part4_rootDatum
