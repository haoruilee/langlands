/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.Dual.PinnedHom
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Exact
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import Functoriality.LiuV3.Lemma11_1DualGroupSurj
import Functoriality.Lemmas.PinnedHomomorphism
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Normal
import Functoriality.Dual.Center
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Kernel

/-!
# The kernel of `Ĝ → Ĥ` (Liu, Lemma 11.1(4)): torus level, and reduction of the group level

Lemma 11.1(4) of Liu (arXiv 2612.0205v3, pp. 147-148): "The kernel A of `Ĵ → Ĝ` is a central torus with character group
`X_*(J/G)`, and `dim A = #m`." In the notation of upstream `Functoriality/Dual/PinnedHom.lean` (`Ĝ := Ĵ`,
`Ĥ := Ĝ_Liu`), `e : PinnedHom f Gd Hd` is the pinned homomorphism `Ĝ → Ĥ`, `ψ := f.coweightMap : Y' → Y` is injective,
and `C := Y ⧸ range ψ` (for `G ⊂ J` this is `X_*(J/G)`). Surjectivity of `Ĝ → Ĥ` is
`LiuV3.PinnedHom.injective_coordHom` (file `Lemma11_1DualGroupSurj.lean`).

## Main results

* K1 (TORUS level, proved): `torus_isShortExact`: `1 → D(C) → T̂_G → T̂_H → 1` is exact.
  `finrank_coker_add`: `rank C + dim T̂_H = dim T̂_G`; `free_coker`: if `C` is torsion-free it is a lattice, so `D(C)`
  is a split torus of dimension `rank C`.
* K2 (GROUP level): `KernelLeTorus f Gd Hd` is the statement that the kernel of `Ĝ → Ĥ` lies in `T̂_G`. It is proved
  in `Lemma11_1DualGroupKernelDim.lean` and `Lemma11_1DualGroupKernelCentral.lean` (for torsion-free `C`). Reductions: `definingIdeal_le_of_isCentral` (a central subgroup lies in `T̂_G`) and
  `definingIdeal_le_of_multiplicativeType` (so does a normal subgroup of multiplicative type).
* Route (c), first step (GROUP level, proved, no hypothesis on `f`): `isCentral_torusCoker`: the image `T_C` of
  `D(C) → T̂_G → Ĝ` (coordinate map `torusCokerMap`) is CENTRAL in `Ĝ`; `kernelHopfIdeal_le_torusCoker`: `T_C` lies in
  the kernel of `Ĝ → Ĥ`. So K2 is equivalent to `K ⊆ T_C`, i.e. to `Ĝ/T_C → Ĥ` having trivial kernel.
* K3 (GROUP level, from the K2 statement for the given `e`): `isShortExact_of_le_kernel`:
  `1 → D(C) → Ĝ → Ĥ → 1` is exact, the first map being restriction to `T̂_G` followed by `Y → C`. With `free_coker`
  and `finrank_coker_add` the kernel is a split torus of dimension `rank Y - rank Y'`. K2 is discharged, and the
  kernel shown central, in `Lemma11_1DualGroupKernelCentral.lean` (`lemma11_1_part4_kernel` for Liu's `Ĵ → Ĝ`).
-/

open TauCeti CategoryTheory

namespace LiuV3.PinnedHom

open Functoriality Functoriality.DualGroup

variable {F : Type} [Field F] {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}
  (f : D.rootDatum.Hom D'.rootDatum)

/-- The quotient map `Y → C = coker (Y' → Y)`. -/
noncomputable abbrev cokerMap : Y →+ Y ⧸ LinearMap.range f.coweightMap :=
  (LinearMap.range f.coweightMap).mkQ.toAddMonoidHom

/-- The sequence `Y' → Y → C` is exact at `Y`, written multiplicatively. -/
theorem range_eq_ker_cokerMap :
    (f.coweightMap.toAddMonoidHom.toMultiplicative).range = (cokerMap f).toMultiplicative.ker := by
  refine Subgroup.ext fun y ↦ ?_
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    exact congrArg Multiplicative.ofAdd ((Submodule.Quotient.mk_eq_zero _).2 ⟨x.toAdd, rfl⟩)
  · intro h
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Multiplicative.toAdd h)
    exact ⟨.ofAdd x, congrArg Multiplicative.ofAdd hx⟩

/-- **K1: the kernel at the torus level.** If `Y' → Y` is injective, then `1 → D(C) → T̂_G → T̂_H → 1` is a short
exact sequence of diagonalizable groups over `ℂ` (coordinate maps `ℂ[Y'] → ℂ[Y] → ℂ[C]`). -/
theorem torus_isShortExact (hf : Function.Injective f.coweightMap) :
    CommHopfAlgCat.IsShortExact
      (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ f.coweightMap.toAddMonoidHom.toMultiplicative))
      (CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ (cokerMap f).toMultiplicative)) := by
  refine DiagonalizableGroup.isShortExact_mapDomainBialgHom ℂ _ _ hf
    (fun y ↦ by
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (LinearMap.range f.coweightMap) (Multiplicative.toAdd y)
      exact ⟨.ofAdd x, congrArg Multiplicative.ofAdd hx⟩) ?_
  exact range_eq_ker_cokerMap f

variable {Gd : DualGroup D} {Hd : DualGroup D'}

attribute [local instance] DualGroup.finiteType DualGroup.smooth

variable (Gd) in
/-- `Y` is a free `ℤ`-module of rank `Gd.rank`. -/
private theorem finrank_Y : Module.Finite ℤ Y ∧ Module.finrank ℤ Y = Gd.rank := by
  let e : Y ≃ₗ[ℤ] (ULift.{0} (Fin Gd.rank) →₀ ℤ) := Gd.charEquiv.toIntLinearEquiv
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_finsupp_self]
  simp

/-- **The cokernel has the expected rank.** If `Y' → Y` is injective, then
`rank coker (Y' → Y) + rank Y' = rank Y`, i.e. `rank coker = dim T̂_G - dim T̂_H`. -/
theorem finrank_coker_add (Gd : DualGroup D) (Hd : DualGroup D') (hf : Function.Injective f.coweightMap) :
    Module.finrank ℤ (Y ⧸ LinearMap.range f.coweightMap) + Hd.rank = Gd.rank := by
  obtain ⟨_, hY⟩ := finrank_Y Gd
  obtain ⟨_, hY'⟩ := finrank_Y Hd
  rw [← hY, ← hY', (LinearEquiv.ofInjective f.coweightMap hf).finrank_eq,
    Submodule.finrank_quotient_add_finrank]

/-- **The cokernel is a lattice.** If `coker (Y' → Y)` is torsion-free, it is a free `ℤ`-module of finite rank, so
`D(coker)` is a split torus of dimension `finrank ℤ coker`. -/
theorem free_coker (Gd : DualGroup D) (htf : Module.IsTorsionFree ℤ (Y ⧸ LinearMap.range f.coweightMap)) :
    Module.Free ℤ (Y ⧸ LinearMap.range f.coweightMap) ∧ Module.Finite ℤ (Y ⧸ LinearMap.range f.coweightMap) := by
  obtain ⟨_, -⟩ := finrank_Y Gd
  exact ⟨Module.free_of_finite_type_torsion_free', inferInstance⟩

variable (Gd Hd) in
/-- **Target K2** (a statement; proved for torsion-free `C` by `kernelLeTorus_of_normalCentralOfDimEq` and
`DualGroup.normalCentralOfDimEq`). If `Y' → Y` is
injective, the kernel `K` of every pinned homomorphism `Ĝ → Ĥ` is contained in the maximal torus `T̂_G`. Hopf ideals
reverse inclusions: `K ⊆ T̂_G` is `I(T̂_G) ⊇ I(K)`, i.e. `definingIdeal ≤ kernelHopfIdeal`. -/
def KernelLeTorus : Prop :=
  Function.Injective f.coweightMap → ∀ e : PinnedHom f Gd Hd,
    Gd.pinning.torus.definingIdeal ≤ TauCeti.CommHopfAlgCat.kernelHopfIdeal e.coordHom

/-- The restriction to the maximal torus as a morphism of Hopf algebras. -/
noncomputable abbrev torusHom (Gd : DualGroup D) :
    Gd.coord ⟶ _root_.CommHopfAlgCat.of ℂ (MonoidAlgebra ℂ (Multiplicative Y)) :=
  _root_.CommHopfAlgCat.ofHom Gd.torusRestriction

theorem torusHom_surjective (Gd : DualGroup D) : Function.Surjective (torusHom Gd).hom :=
  (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective ℂ
    (AddEquiv.toMultiplicative Gd.charEquiv.symm).surjective).comp Gd.pinning.torus.surjective

theorem torusHom_eq_zero_iff (Gd : DualGroup D) (x : Gd.coord) :
    (torusHom Gd).hom x = 0 ↔ x ∈ Gd.pinning.torus.definingIdeal := by
  rw [SplitMaximalTorus.mem_definingIdeal]
  refine ⟨fun h ↦ MonoidAlgebra.mapDomainBialgHom_injective_of_injective ℂ
    (AddEquiv.toMultiplicative Gd.charEquiv.symm).injective (h.trans (map_zero _).symm), fun h ↦ ?_⟩
  change MonoidAlgebra.mapDomainBialgHom ℂ _ (Gd.pinning.torus.coordinateMap.hom x) = 0
  rw [h, map_zero]

/-- **K3, conditional on target K2.** Let `Y' → Y` be injective, and suppose that the kernel of `Ĝ → Ĥ` lies in the
maximal torus `T̂_G` (target `KernelLeTorus`). Then `1 → D(coker (Y' → Y)) → Ĝ → Ĥ → 1` is exact: the restriction
to `T̂_G` followed by `Y → coker` is a closed immersion of `D(coker)` onto the kernel of `Ĝ → Ĥ`. -/
theorem isShortExact_of_le_kernel (e : PinnedHom f Gd Hd) (hf : Function.Injective f.coweightMap)
    (hK : Gd.pinning.torus.definingIdeal ≤ TauCeti.CommHopfAlgCat.kernelHopfIdeal e.coordHom) :
    CommHopfAlgCat.IsShortExact e.coordHom
      (torusHom Gd ≫ _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ (cokerMap f).toMultiplicative)) := by
  have hex := torus_isShortExact f hf
  have hsq : e.coordHom ≫ torusHom Gd = torusHom Hd ≫
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ f.coweightMap.toAddMonoidHom.toMultiplicative) := by
    refine _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun a ↦ ?_)
    exact e.torusRestriction_coordHom a
  have hmap : (TauCeti.CommHopfAlgCat.kernelHopfIdeal e.coordHom).map (torusHom Gd).hom =
      TauCeti.CommHopfAlgCat.kernelHopfIdeal (_root_.CommHopfAlgCat.ofHom
        (MonoidAlgebra.mapDomainBialgHom ℂ f.coweightMap.toAddMonoidHom.toMultiplicative)) := by
    rw [← TauCeti.CommHopfAlgCat.kernelHopfIdeal_comp, hsq, TauCeti.CommHopfAlgCat.kernelHopfIdeal_comp,
      TauCeti.CommHopfAlgCat.kernelHopfIdeal_eq_augmentation_of_surjective _ (torusHom_surjective Hd),
      ← TauCeti.CommHopfAlgCat.kernelHopfIdeal_def]
  refine ⟨faithfullyFlat_coordHom e hf, ?_, ?_⟩
  · exact hex.surjective.comp (torusHom_surjective Gd)
  · ext x
    have h1 : x ∈ RingHom.ker (torusHom Gd ≫ _root_.CommHopfAlgCat.ofHom
        (MonoidAlgebra.mapDomainBialgHom ℂ (cokerMap f).toMultiplicative)).hom.toAlgHom.toRingHom ↔
        (torusHom Gd).hom x ∈ Ideal.map ((torusHom Gd).hom : Gd.coord →+* _)
          (TauCeti.CommHopfAlgCat.kernelHopfIdeal e.coordHom).toIdeal := by
      rw [← HopfIdeal.map_toIdeal, hmap, ← hex.ker_eq]
      rfl
    rw [h1]
    constructor
    · intro hx
      obtain ⟨k, hk, hkx⟩ := (Ideal.mem_map_iff_of_surjective _ (torusHom_surjective Gd)).1 hx
      have hd : x - k ∈ Gd.pinning.torus.definingIdeal := by
        rw [← torusHom_eq_zero_iff, map_sub]
        exact sub_eq_zero.2 hkx.symm
      rw [← sub_add_cancel x k]
      exact add_mem (hK hd) hk
    · exact fun hx ↦ Ideal.mem_map_of_mem _ hx

attribute [local instance] Derivation.adjointComodule in
/-- **Reduction of K2 to centrality.** A central closed subgroup of a dual group lies in its maximal torus. -/
theorem definingIdeal_le_of_isCentral (Gd : DualGroup D) {I : HopfIdeal ℂ Gd.coord} (hI : I.IsCentral) :
    Gd.pinning.torus.definingIdeal ≤ I := by
  have hA := Gd.pinning.reductive.reductiveCommHopfAlgProperty
  obtain ⟨χ, hχ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Derivation.finite_nontrivialAdjointWeights Gd.pinning.torus.coordinateMap.hom)
    fun h ↦ (Derivation.mem_nontrivialAdjointWeights.mp h).1 rfl
  rw [← Gd.pinning.torus.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hA hχ,
    BialgHom.leviDefiningHopfIdeal_eq_centralizerHopfIdeal]
  exact centralizerHopfIdeal_le_of_isCentral _ hI

/-- **Reduction of K2 to multiplicative type.** A normal closed subgroup of multiplicative type of a dual group lies
in its maximal torus. So target K2 follows once the kernel of `Ĝ → Ĥ` is known to be of multiplicative type. -/
theorem definingIdeal_le_of_multiplicativeType (Gd : DualGroup D) {I : HopfIdeal ℂ Gd.coord} (hn : I.IsNormal)
    (hM : multiplicativeTypeCommHopfAlgProperty ℂ
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of ℂ Gd.coord) I)) :
    Gd.pinning.torus.definingIdeal ≤ I :=
  definingIdeal_le_of_isCentral Gd (HopfIdeal.IsNormal.isCentral_of_multiplicativeType
    (H := FiniteTypeCommHopfAlgCat.of ℂ Gd.coord) hn
    Gd.pinning.reductive.reductiveCommHopfAlgProperty.geometricallyConnected hM)

/-! ### Route (c), first step: the torus `T_C = D(C)` inside `Ĝ` is central and lies in the kernel -/

variable (Gd) in
/-- The character map `X^*(T̂_G) ≅ Y → C` in the coordinates of the pinning. -/
noncomputable abbrev cokerCharacter :
    Multiplicative (ULift.{0} (Fin Gd.rank) →₀ ℤ) →* Multiplicative (Y ⧸ LinearMap.range f.coweightMap) :=
  (cokerMap f).toMultiplicative.comp (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom

variable (Gd) in
/-- The coordinate map `ℂ[Ĝ] → ℂ[C]` of the closed immersion `D(C) → T̂_G → Ĝ`. -/
noncomputable abbrev torusCokerMap :
    Gd.coord →ₐc[ℂ] MonoidAlgebra ℂ (Multiplicative (Y ⧸ LinearMap.range f.coweightMap)) :=
  (MonoidAlgebra.mapDomainBialgHom ℂ (cokerCharacter f Gd)).comp Gd.pinning.torus.coordinateMap.hom

theorem torusCokerMap_surjective : Function.Surjective (torusCokerMap f Gd) :=
  (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective ℂ (fun y ↦ by
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (LinearMap.range f.coweightMap) (Multiplicative.toAdd y)
    exact ⟨.ofAdd (Gd.charEquiv x), by simp [cokerMap]; exact (congrArg Multiplicative.ofAdd hx).trans (ofAdd_toAdd y)⟩)).comp Gd.pinning.torus.surjective

/-- **`T_C` is central.** The image of `D(C) → T̂_G → Ĝ` is a central subgroup of `Ĝ`: the roots of `Ĝ` are the coroots
of `D`, and these lie in the image of `Y' → Y` because `f` maps coroots to coroots. No hypothesis on `f` is needed. -/
theorem isCentral_torusCoker :
    (HopfIdeal.kerOfSurjective (torusCokerMap f Gd) (torusCokerMap_surjective f)).IsCentral := by
  have := Gd.pinning.reductive.reductiveCommHopfAlgProperty.geometricallyConnected.connectedSpace
  rw [← BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentral,
    BialgHom.centralizerHopfIdeal_mapDomainBialgHom_comp_eq_bot_iff]
  intro x hx
  have h1 : x ∈ Gd.centerCharacter.ker := Gd.ker_centerCharacter ▸ Subgroup.subset_closure hx
  rw [MonoidHom.mem_ker, centerCharacter_apply, ofAdd_eq_one, Submodule.Quotient.mk_eq_zero] at h1
  have h2 : D.rootDatum.corootSpan ℤ ≤ LinearMap.range f.coweightMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨D'.rootDatum.coroot (f.indexEquiv i), by rw [f.coroot_coweightMap_apply, Equiv.symm_apply_apply]⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  change Multiplicative.ofAdd (Submodule.Quotient.mk _) = 1
  rw [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
  exact h2 h1

/-- **`T_C` lies in the kernel of `Ĝ → Ĥ`.** In Hopf ideals: `I(K) ≤ I(T_C)`. -/
theorem kernelHopfIdeal_le_torusCoker (e : PinnedHom f Gd Hd) :
    TauCeti.CommHopfAlgCat.kernelHopfIdeal e.coordHom ≤
      HopfIdeal.kerOfSurjective (torusCokerMap f Gd) (torusCokerMap_surjective f) := by
  rw [← HopfIdeal.toIdeal_le_toIdeal, TauCeti.CommHopfAlgCat.kernelHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
  intro a ha
  have ha' : Coalgebra.counit (R := ℂ) a = 0 := (HopfIdeal.mem_augmentation _ _).1 ha
  have key (x : Gd.coord) : torusCokerMap f Gd x =
      MonoidAlgebra.mapDomainBialgHom ℂ (cokerMap f).toMultiplicative (Gd.torusRestriction x) := by
    rw [torusRestriction, BialgHom.comp_apply, BialgHom.comp_apply,
      MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
  have hm := TauCeti.CommHopfAlgCat.mem_kernelHopfIdeal_of_mem_augmentation
    (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom ℂ f.coweightMap.toAddMonoidHom.toMultiplicative))
    (x := Hd.torusRestriction a) (by rw [CoalgHomClass.counit_comp_apply]; exact ha')
  have hm' := (DiagonalizableGroup.kernelHopfIdeal_mapDomainBialgHom_toIdeal_of_range_eq_ker ℂ _ _
    (range_eq_ker_cokerMap f)).le hm
  rw [RingHom.mem_ker, ← MonoidAlgebra.mapDomainBialgHom_toRingHom] at hm'
  change torusCokerMap f Gd (e.coordHom.hom a) = 0
  rw [key, e.torusRestriction_coordHom]
  exact hm'

end LiuV3.PinnedHom

#print axioms LiuV3.PinnedHom.torus_isShortExact
#print axioms LiuV3.PinnedHom.finrank_coker_add
#print axioms LiuV3.PinnedHom.free_coker
#print axioms LiuV3.PinnedHom.definingIdeal_le_of_isCentral
#print axioms LiuV3.PinnedHom.definingIdeal_le_of_multiplicativeType
#print axioms LiuV3.PinnedHom.isShortExact_of_le_kernel
#print axioms LiuV3.PinnedHom.isCentral_torusCoker
#print axioms LiuV3.PinnedHom.kernelHopfIdeal_le_torusCoker
