/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.Dual.PinnedHom
import Functoriality.Lemmas.PinnedHomomorphism
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Surjectivity
import Functoriality.Dual.Construction
import Functoriality.Dual.PinnedIsoExistence
import Functoriality.Group.ZExtension.RootDatum
import Functoriality.Lemmas.TorusLieAlgebra
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Dominant
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# Pinned homomorphisms over an injective map of cocharacters are surjective (Liu, Lemma 11.1(4))

Lemma 11.1(4) of Liu (arXiv 2612.0205v3, pp. 147-148) says that `Ĵ → Ĝ` is surjective and that its kernel is a central
torus. In the notation of upstream `Functoriality/Dual/PinnedHom.lean`, let `f : D.rootDatum.Hom D'.rootDatum` map the
base to the base, and let `e : PinnedHom f Gd Hd` be the pinned homomorphism `Ĝ → Ĥ` (coordinate map
`e.coordHom : ℂ[Ĥ] → ℂ[Ĝ]`). Upstream treats the case where `f.coweightMap : Y' → Y` is surjective
(`PinnedHom.surjective_coordHom`, a closed immersion). This file treats the case where `f.coweightMap` is
**injective**, the case of Lemma 11.1(4) (there `Ĝ := Ĵ`, `Ĥ := Ĝ_Liu`). All statements are at the GROUP level.

## Main results

* `LiuV3.IsPinnedBy.injective_of_injective`: for pinned groups over an algebraically closed field of characteristic
  zero and an injective `ψ`, the homomorphism `G → G'` is surjective (injective on coordinate rings). This is the
  counterpart of upstream `IsPinnedBy.surjective_of_surjective`.
* `LiuV3.PinnedHom.injective_coordHom`, `LiuV3.PinnedHom.faithfullyFlat_coordHom`: if `f.coweightMap` is injective,
  the pinned homomorphism `Ĝ → Ĥ` is surjective, i.e. `ℂ[Ĥ] → ℂ[Ĝ]` is injective, hence faithfully flat.

No hypothesis beyond the paper is used for surjectivity: the torsion-freeness of the cokernel is not needed for it
(it is needed for the kernel to be connected). The kernel statement ("central torus with character group
`coker (Y' → Y)`") is NOT proved here; see `Functoriality/LiuV3/Lemma11_1DualGroupKernel.lean` for its torus-level part and the
reduction of the group-level part.
-/

open TauCeti CategoryTheory

universe u

namespace LiuV3.IsPinnedBy

open Functoriality

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A A' : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k A] [Algebra.FiniteType k A'] {r s : ℕ}
  {S : Type*} [Finite S] {T : SplitMaximalTorus k A r} {B : HopfIdeal k A}
  {a : S → ULift.{u} (Fin r) →₀ ℤ} {c : S → (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ}
  {e : S → Module.Dual k (Bialgebra.CotangentSpace k A)} {T' : SplitMaximalTorus k A' s} {B' : HopfIdeal k A'}
  {a' : S → ULift.{u} (Fin s) →₀ ℤ} {c' : S → (ULift.{u} (Fin s) →₀ ℤ) →+ ℤ}
  {e' : S → Module.Dual k (Bialgebra.CotangentSpace k A')}
  {ψ : (ULift.{u} (Fin s) →₀ ℤ) →+ (ULift.{u} (Fin r) →₀ ℤ)}

/-- **Surjections of pinned groups.** Let `ψ` be an INJECTIVE homomorphism between the characters of the maximal tori of
two pinned groups `G'` and `G` that maps simple roots to simple roots and is compatible with the simple coroots. Then the
homomorphism `G → G'` of `IsPinnedBy.exists_hom` that belongs to `ψ` is surjective: its map `E` of coordinate rings is
injective. This is the counterpart of upstream `IsPinnedBy.surjective_of_surjective`.

*Proof.* The image of the differential contains the derived algebra of `Lie G'` (`IsPinnedBy.exists_hom`), and it
contains `Lie T'`, because `T → T'` is surjective (`ψ` is injective) and so is its differential. As
`Lie G' = Lie T' + [Lie G', Lie G']`, the differential is surjective, and in characteristic zero a homomorphism to a
connected group with surjective differential is surjective. -/
theorem injective_of_injective (h : IsPinnedBy T B a c e) (h' : IsPinnedBy T' B' a' c' e')
    (ha : ∀ i, ψ (a' i) = a i) (hc : ∀ i χ, c i (ψ χ) = c' i χ) (hψ : Function.Injective ψ) {E : A' ⟶ A}
    (hET : T.coordinateMap.hom.comp E.hom =
      (MonoidAlgebra.mapDomainBialgHom k ψ.toMultiplicative).comp T'.coordinateMap.hom)
    (hEe : ∀ i, Derivation.dualCotangentMap E.hom (e i) = e' i) : Function.Injective E.hom := by
  obtain ⟨E₀, hE₀T, -, hE₀e, hE₀d, -⟩ := h.exists_hom h' ha hc
  obtain rfl : E = E₀ := h.hom_ext (hET.trans hE₀T.symm) fun i ↦ (hEe i).trans (hE₀e i).symm
  refine TauCeti.CommHopfAlgCat.injective_of_surjective_differential (D := k)
    h'.reductive.geometricallyConnected E.hom fun D' ↦ ?_
  let m : _root_.CommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin s) →₀ ℤ))) ⟶
      _root_.CommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
    _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k ψ.toMultiplicative)
  obtain ⟨d', hd'⟩ := exists_sub_torusLie_mem_derivedSeries h'.reductive T'
    (Derivation.cotangentDualLieEquiv.symm D')
  obtain ⟨y, hy⟩ := hE₀d _ hd'
  obtain ⟨d, hd⟩ := _root_.CommHopfAlgCat.Hom.derivationCompLieHom_surjective_of_injective m
    (MonoidAlgebra.mapDomainBialgHom_injective_of_injective k hψ) k d'
  refine ⟨Derivation.cotangentDualLieEquiv y + derivationCompLieHom (B := k) T.coordinateMap.hom d, ?_⟩
  have h1 : derivationCompLieHom (B := k) E.hom (Derivation.cotangentDualLieEquiv y) =
      Derivation.cotangentDualLieEquiv (Derivation.dualCotangentMap E.hom y) := by
    rw [derivationCompLieHom_apply, Derivation.cotangentDualLieEquiv_apply, Derivation.cotangentDualLieEquiv_apply,
      Derivation.cotangentLinearEquiv_dualCotangentMap]
  have h2 : derivationCompLieHom (B := k) E.hom (derivationCompLieHom (B := k) T.coordinateMap.hom d) =
      Derivation.cotangentDualLieEquiv (torusLie T' d') := by
    rw [cotangentDualLieEquiv_torusLie, ← hd, ← LieHom.comp_apply, ← derivationCompLieHom_comp, hET,
      derivationCompLieHom_comp, LieHom.comp_apply]
    rfl
  rw [map_add, h1, h2, hy, ← map_add, sub_add_cancel, LieEquiv.apply_symm_apply]

end LiuV3.IsPinnedBy

namespace LiuV3.PinnedHom

open Functoriality Functoriality.DualGroup

variable {F : Type} [Field F] {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'}
  {f : D.rootDatum.Hom D'.rootDatum} {Gd : DualGroup D} {Hd : DualGroup D'}

attribute [local instance] DualGroup.finiteType DualGroup.smooth

/-! ### The pinned homomorphism of dual groups

The five private helpers `charMap`, `comp_coordinateMap_eq_charMap`, `charMap_charEquiv_coroot`,
`root'_comp_charMap` and `supportEquiv` below are copies of private declarations of upstream
`Functoriality/Dual/PinnedHom.lean`, which are not exported. -/

variable (f Gd Hd) in
/-- The map on characters of the maximal tori, in the coordinates of the pinnings (copy of an upstream private
declaration). -/
private noncomputable abbrev charMap : (ULift.{0} (Fin Hd.rank) →₀ ℤ) →+ (ULift.{0} (Fin Gd.rank) →₀ ℤ) :=
  Gd.charEquiv.toAddMonoidHom.comp (f.coweightMap.toAddMonoidHom.comp Hd.charEquiv.symm.toAddMonoidHom)

private theorem comp_coordinateMap_eq_charMap {E : Hd.coord ⟶ Gd.coord}
    (h : ∀ a, Gd.torusRestriction (E.hom a) =
      MonoidAlgebra.mapDomainBialgHom ℂ f.coweightMap.toAddMonoidHom.toMultiplicative (Hd.torusRestriction a)) :
    Gd.pinning.torus.coordinateMap.hom.comp E.hom =
      (MonoidAlgebra.mapDomainBialgHom ℂ (charMap f Gd Hd).toMultiplicative).comp
        Hd.pinning.torus.coordinateMap.hom := by
  have h' (a : Hd.coord) : MonoidAlgebra.mapDomainBialgHom ℂ f.coweightMap.toAddMonoidHom.toMultiplicative
      (Hd.torusRestriction a) =
        MonoidAlgebra.mapDomainBialgHom ℂ (AddEquiv.toMultiplicative Gd.charEquiv.symm).toMonoidHom
          (MonoidAlgebra.mapDomainBialgHom ℂ (charMap f Gd Hd).toMultiplicative
            (Hd.pinning.torus.coordinateMap.hom a)) := by
    rw [torusRestriction, BialgHom.comp_apply, MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom,
      MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    exact congrArg (fun f ↦ MonoidAlgebra.mapDomainBialgHom ℂ f _) (MonoidHom.ext fun x ↦
      congrArg Multiplicative.ofAdd (Gd.charEquiv.symm_apply_apply _).symm)
  simp only [h'] at h
  refine BialgHom.ext fun a ↦ MonoidAlgebra.mapDomainBialgHom_injective_of_injective ℂ ?_ (h a)
  exact (AddEquiv.toMultiplicative Gd.charEquiv.symm).injective

private theorem charMap_charEquiv_coroot (i : ι) :
    charMap f Gd Hd (Hd.charEquiv (D'.rootDatum.coroot (f.indexEquiv i))) = Gd.charEquiv (D.rootDatum.coroot i) := by
  change Gd.charEquiv (f.coweightMap (Hd.charEquiv.symm (Hd.charEquiv _))) = _
  rw [Hd.charEquiv.symm_apply_apply, f.coroot_coweightMap_apply, Equiv.symm_apply_apply]

private theorem root'_comp_charMap (i : ι) (χ : ULift.{0} (Fin Hd.rank) →₀ ℤ) :
    (D.rootDatum.root' i).toAddMonoidHom.comp Gd.charEquiv.symm.toAddMonoidHom (charMap f Gd Hd χ) =
      (D'.rootDatum.root' (f.indexEquiv i)).toAddMonoidHom.comp Hd.charEquiv.symm.toAddMonoidHom χ := by
  change D.rootDatum.root' i (Gd.charEquiv.symm (Gd.charEquiv (f.coweightMap (Hd.charEquiv.symm χ)))) = _
  rw [Gd.charEquiv.symm_apply_apply, RootPairing.root', ← Functoriality.rootHom_toLinearMap_weightMap,
    f.root_weightMap_apply]
  rfl

private def supportEquiv (hb : D'.base.support = D.base.support.map f.indexEquiv.toEmbedding) :
    D.base.support ≃ D'.base.support :=
  f.indexEquiv.subtypeEquiv fun i ↦ by rw [hb, Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- **Surjectivity of `Ĝ → Ĥ` (group level, Liu Lemma 11.1(4), "`Ĵ → Ĝ` is surjective").** If the map
`f.coweightMap : Y' → Y` is injective, then the pinned homomorphism `Ĝ → Ĥ` over `f` is surjective: its coordinate map
`ℂ[Ĥ] → ℂ[Ĝ]` is injective. Over `ℂ` (characteristic zero) this is faithful flatness of `Ĝ → Ĥ`. -/
theorem injective_coordHom (e : PinnedHom f Gd Hd) (hf : Function.Injective f.coweightMap) :
    Function.Injective e.coordHom.hom :=
  LiuV3.IsPinnedBy.injective_of_injective Gd.isPinnedBy (Hd.isPinnedBy.comp_equiv (supportEquiv e.support_eq))
    (fun i ↦ charMap_charEquiv_coroot i.1) (fun i ↦ root'_comp_charMap i.1)
    (Gd.charEquiv.injective.comp (hf.comp Hd.charEquiv.symm.injective))
    (comp_coordinateMap_eq_charMap e.torusRestriction_coordHom)
    fun i ↦ e.dualCotangentMap_rootVector i.2 (e.indexEquiv_mem_support i.2)

/-- **Faithful flatness of `Ĝ → Ĥ` (group level).** If `f.coweightMap : Y' → Y` is injective, then the pinned
homomorphism `Ĝ → Ĥ` is a faithfully flat quotient map: `ℂ[Ĥ] → ℂ[Ĝ]` is faithfully flat. -/
theorem faithfullyFlat_coordHom (e : PinnedHom f Gd Hd) (hf : Function.Injective f.coweightMap) :
    e.coordHom.hom.toAlgHom.toRingHom.FaithfullyFlat :=
  _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_injective e.coordHom (injective_coordHom e hf)

end LiuV3.PinnedHom

#print axioms LiuV3.IsPinnedBy.injective_of_injective
#print axioms LiuV3.PinnedHom.injective_coordHom
#print axioms LiuV3.PinnedHom.faithfullyFlat_coordHom
