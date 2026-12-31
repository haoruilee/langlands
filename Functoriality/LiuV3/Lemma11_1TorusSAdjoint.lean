/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1TorusS

/-! # Liu v3, Lemma 11.1(2), p. 147: `S` maps isomorphically to the maximal torus of `G_ad`

> [...] The simple roots also form a basis of the character group of the maximal torus of `G_ad`,
> so `S` maps isomorphically to the maximal torus of `G_ad`.   (proof of Lemma 11.1(2), p. 147)

The maximal torus of `G_ad = G/Z(G)` is the image of `T_G`, i.e. `T_ad := T_G/Z(G)` (`Z(G) ⊂ T_G`).
Here `T_ad` is the actual quotient group scheme: `O(T_ad)` is the Hopf algebra of
`Z(G)`-coinvariant functions on `T_G` (`liuTadAlgebra`), `Z(G) ⊂ T_G` being the closed subgroup
scheme cut out by the restriction `O(T_G) → O(Z(G))` (`liuZTorusIdeal`).

* `liuTadIso`: `O(T_ad) ≅ k[Q]`, `Q` the actual root lattice of `G`, compatibly with `T_G → T_ad`.
* `liuTJToTad`: the homomorphism `T_J → T_ad`, `[(t, z)] ↦ [t]` (`liuTJToTad_comp`).
* `liuSAdjointIso`: **the composite `S ⊂ T_J → T_ad` is an isomorphism** of group schemes
  (`liuSAdjointIso_hom`), and on characters it is `Q → X^*(S)`, `q ↦ (q, 0)|_S`
  (`liuSAdjointIso_hom_character`).

That `T_ad` is a closed subgroup scheme of `G_ad = G/Z(G)`, namely the scheme-theoretic image of
`T_G`, is `liuTadToGad_surjective` (`Lemma11_1TorusSAdjointEmbedding.lean`).
That `T_ad` is a split maximal torus of `G_ad` is `liuTad_splitMaximal`
(`Lemma11_1TorusSMaximal.lean`). -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)}

local notation "D" => maximalTorusCoordinate (k := k) (r := r)

instance : Coalgebra.IsCocomm k D :=
  inferInstanceAs (Coalgebra.IsCocomm k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))

variable (U hred) in
theorem actualCenterTorusRestriction_surjective :
    Function.Surjective (actualCenterTorusRestriction U hred).hom :=
  (ConcreteCategory.bijective_of_isIso (actualCenterCoordinateIso U hred).inv).2.comp
    (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k (QuotientGroup.mk'_surjective _))

variable (U hred) in
/-- The Hopf ideal of `Z(G) ⊂ T_G`: the kernel of the restriction `O(T_G) → O(Z(G))`. -/
def liuZTorusIdeal : HopfIdeal k D :=
  HopfIdeal.kerOfSurjective _ (actualCenterTorusRestriction_surjective U hred)

variable (U hred) in
/-- `O(T_ad)`, `T_ad := T_G/Z(G)`: the `Z(G)`-coinvariant functions on `T_G`. -/
def liuTadAlgebra : _root_.CommHopfAlgCat.{u} k :=
  TauCeti.CommHopfAlgCat.coinvariants (HopfIdeal.isNormal_of_isCocomm (liuZTorusIdeal U hred))

variable (U hred) in
/-- The quotient map `T_G → T_ad` (on coordinate algebras). -/
abbrev liuTadProjection : liuTadAlgebra U hred ⟶ D :=
  TauCeti.CommHopfAlgCat.coinvariantsι (HopfIdeal.isNormal_of_isCocomm (liuZTorusIdeal U hred))

variable (U) in
/-- `k[Q] → O(T_G)`, i.e. `T_G → D(Q)`. -/
abbrev liuRootLatticeMap :
    _root_.CommHopfAlgCat.of k (MonoidAlgebra k (actualRootLattice U)) ⟶ D :=
  _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k (actualRootLattice U).subtype)

theorem liuRootLatticeMap_exact :
    TauCeti.CommHopfAlgCat.IsShortExact (liuRootLatticeMap U)
      (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k
        (QuotientGroup.mk' (actualRootLattice U)))) :=
  DiagonalizableGroup.isShortExact_mapDomainBialgHom k _ _ Subtype.val_injective
    (QuotientGroup.mk'_surjective _) (by rw [Subgroup.range_subtype, QuotientGroup.ker_mk'])

theorem kernelHopfIdeal_liuRootLatticeMap :
    TauCeti.CommHopfAlgCat.kernelHopfIdeal (liuRootLatticeMap U) = liuZTorusIdeal U hred := by
  rw [DiagonalizableGroup.kernelHopfIdeal_mapDomainBialgHom_of_range_eq_ker k _
    (QuotientGroup.mk' (actualRootLattice U)) (QuotientGroup.mk'_surjective _) (by rw [Subgroup.range_subtype, QuotientGroup.ker_mk'])]
  ext x
  rw [liuZTorusIdeal, HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_kerOfSurjective]
  change _ ↔ (actualCenterCoordinateIso U hred).inv.hom _ = 0
  rw [← map_zero (actualCenterCoordinateIso U hred).inv.hom,
    (ConcreteCategory.bijective_of_isIso (actualCenterCoordinateIso U hred).inv).1.eq_iff]
  rfl

variable (U hred) in
/-- **`O(T_ad) ≅ k[Q]`**: the characters of `T_ad = T_G/Z(G)` are the root lattice `Q`. -/
def liuTadIso : liuTadAlgebra U hred ≅ _root_.CommHopfAlgCat.of k (MonoidAlgebra k (actualRootLattice U)) :=
  quotientIsoOfSameKernel (liuTadProjection U hred) (liuRootLatticeMap U)
    (TauCeti.CommHopfAlgCat.faithfullyFlat_coinvariantsι _) liuRootLatticeMap_exact.faithfullyFlat
    ((TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι _).trans
      kernelHopfIdeal_liuRootLatticeMap.symm)

/-- `liuTadIso` is compatible with `T_G → T_ad` and `T_G → D(Q)`. -/
theorem liuTadIso_hom_comp : (liuTadIso U hred).hom ≫ liuRootLatticeMap U = liuTadProjection U hred :=
  quotientIsoOfSameKernel_hom_comp _ _ _ _ _

variable {m : ℕ} {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)

local notation "TJ" => liuTJ G U hred (selectedWeights e ν)
local notation "LJ" => ActualEnlargementCharacters U (liuWeights (selectedWeights e ν))

/-- `Q → L`, `q ↦ (q, 0)`: the characters of `T_J` pulled back from `T_ad`. -/
def liuRootToL : actualRootLattice U →* LJ :=
  ((MonoidHom.inl _ _).comp (actualRootLattice U).subtype).codRestrict _ fun q ↦ by
    change actualGraphCharacterRestriction U _ _ = 1
    simp [actualGraphCharacterRestriction, (QuotientGroup.eq_one_iff _).2 q.2]

theorem liuRootCharacter_eq (q : actualRootLattice U) :
    liuRootCharacter e ν q =
      Additive.ofMul ((liuTorusCharactersEquiv G U hred _).symm (liuRootToL e ν q)) := rfl

/-- **The homomorphism `T_J → T_ad`**, `[(t, z)] ↦ [t]` (on coordinate algebras;
`liuTJToTad_comp`). -/
def liuTJToTad : liuTadAlgebra U hred ⟶ TJ :=
  (liuTadIso U hred).hom ≫
    _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k (liuRootToL e ν)) ≫
    (liuTJIso e ν).inv

/-- `T_G × G_m^m → T_J → T_ad` is `(t, z) ↦ [t]`, the projection to `T_G` followed by
`T_G → T_ad`. This characterizes `liuTJToTad` (`liuTJPullback_injective`). -/
theorem liuTJToTad_comp :
    liuTJToTad e ν ≫ centralEnlargementTorusProjection G (liuTorus m) (liuGraph G U hred _) U =
      liuTadProjection U hred ≫
        _root_.CommHopfAlgCat.ofHom (TauCeti.Bialgebra.TensorProduct.includeLeft (R := k)) := by
  have hE : (liuTJIso e ν).inv ≫
      centralEnlargementTorusProjection G (liuTorus m) (liuGraph G U hred _) U =
        actualAnnihilatorCoordinateMap U (liuWeights (selectedWeights e ν)) := by
    rw [Iso.inv_comp_eq]
    exact (actualEnlargementTorusCharacterIso_comp U hred _).symm
  rw [liuTJToTad, ← liuTadIso_hom_comp, Category.assoc, Category.assoc, Category.assoc, hE]
  congr 1
  apply _root_.CommHopfAlgCat.hom_ext
  apply MonoidAlgebra.bialgHom_ext
  · intro q
    simp only [actualAnnihilatorCoordinateMap, actualProductCharacterIso,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, _root_.CommHopfAlgCat.hom_ofHom,
      _root_.CommHopfAlgCat.isoMk_hom, MonoidAlgebra.mapDomainBialgHom_single,
      BialgEquiv.toBialgHom_eq_ofClass, BialgHom.coe_ofClass,
      MonoidAlgebra.prodTensorBialgEquiv_single, TauCeti.Bialgebra.TensorProduct.includeLeft_apply]
    rfl
  · exact Subsingleton.elim _ _

local notation "XJ" => Additive (LiuTorusCharacters G U hred (selectedWeights e ν))

/-- The character `q ∈ Q` of `T_ad`: the function on `T_ad` pulling back to `q` on `T_G`
(`liuTadProjection_liuTadCharacter`). -/
abbrev liuTadCharacter (q : actualRootLattice U) : liuTadAlgebra U hred :=
  (liuTadIso U hred).inv.hom (MonoidAlgebra.single q 1)

theorem liuTadProjection_liuTadCharacter (q : actualRootLattice U) :
    (liuTadProjection U hred).hom (liuTadCharacter (hred := hred) q) =
      MonoidAlgebra.single (q : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) 1 := by
  rw [← liuTadIso_hom_comp, _root_.CommHopfAlgCat.comp_apply]
  rw [show (liuTadIso U hred).hom.hom (liuTadCharacter (hred := hred) q) =
    MonoidAlgebra.single q 1 from
      congrArg (fun f ↦ _root_.CommHopfAlgCat.Hom.hom f (MonoidAlgebra.single q 1))
        (liuTadIso U hred).inv_hom_id]
  exact MonoidAlgebra.mapDomainBialgHom_single _ _ _

/-- `Q → ℤ^{rank}`: `q ↦` the simple-root coordinates of `(q, 0)|_S`. -/
def liuAdjointChar : actualRootLattice U →* Multiplicative (ULift.{u} (Fin t.rank) →₀ ℤ) :=
  (liuSRootChar e ν).comp (liuRootToL e ν)

/-- `Q ≅ X^*(S)`, `q ↦ (q, 0)|_S` (`bijective_liuAdjointMap`), in simple-root coordinates. -/
theorem liuAdjointChar_bijective : Function.Bijective (liuAdjointChar e ν) := by
  have h : ⇑(liuAdjointChar e ν) = (fun x ↦ Multiplicative.ofAdd (Finsupp.domCongr Equiv.ulift.symm
      ((liuCharacterBasisS e ν).repr x))) ∘
      (fun q ↦ ((liuRootCharacter e ν q : XJ) : XJ ⧸ liuChiSpan e ν)) := by
    funext q; rfl
  rw [h]
  exact (Multiplicative.ofAdd.bijective.comp ((Finsupp.domCongr Equiv.ulift.symm).bijective.comp
    (liuCharacterBasisS e ν).repr.bijective)).comp (bijective_liuAdjointMap e ν)

/-- **Liu v3, Lemma 11.1(2), p. 147: `S` maps isomorphically to the maximal torus `T_ad` of
`G_ad`.** An isomorphism `O(T_ad) ≅ O(S)`, which is the comorphism of the composite
`S ⊂ T_J → T_ad` (`liuSAdjointIso_hom`). -/
def liuSAdjointIso : liuTadAlgebra U hred ≅ liuS e ν :=
  liuTadIso U hred ≪≫
    _root_.CommHopfAlgCat.isoMk (BialgEquiv.ofBijective
      (MonoidAlgebra.mapDomainBialgHom k (liuAdjointChar e ν))
      ⟨TauCeti.MonoidAlgebra.mapDomainBialgHom_injective_of_injective k
        (liuAdjointChar_bijective e ν).1,
       MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
        (liuAdjointChar_bijective e ν).2⟩) ≪≫
    (liuSSimpleRootIso e ν).symm

/-- The character `q` of `T_ad` restricts on `S` to `(q, 0)|_S`. -/
theorem liuSAdjointIso_hom_character (q : actualRootLattice U) :
    (liuSAdjointIso e ν).hom.hom (liuTadCharacter (hred := hred) q) =
      (_root_.CommHopfAlgCat.mkQuotient TJ (liuSIdeal e ν)).hom
        (liuRootCharacter e ν q).toMul.val := by
  have h : (liuSAdjointIso e ν).hom.hom (liuTadCharacter (hred := hred) q) =
      (liuSSimpleRootIso e ν).inv.hom (MonoidAlgebra.single (liuAdjointChar e ν q) 1) := by
    change (liuSSimpleRootIso e ν).inv.hom (MonoidAlgebra.mapDomainBialgHom k (liuAdjointChar e ν)
      ((liuTadIso U hred).hom.hom (liuTadCharacter (hred := hred) q))) = _
    rw [show (liuTadIso U hred).hom.hom (liuTadCharacter (hred := hred) q) =
      MonoidAlgebra.single q 1 from
        congrArg (fun f ↦ _root_.CommHopfAlgCat.Hom.hom f (MonoidAlgebra.single q 1))
          (liuTadIso U hred).inv_hom_id]
    exact congrArg (liuSSimpleRootIso e ν).inv.hom (MonoidAlgebra.mapDomainBialgHom_single _ _ _)
  rw [h]
  exact liuSSimpleRootIso_inv_coord e ν (liuRootCharacter e ν q)

/-- The character `q` of `T_ad` pulls back to the character `(q, 0)` of `T_J`. -/
theorem liuTJToTad_liuTadCharacter (q : actualRootLattice U) :
    (liuTJToTad e ν).hom (liuTadCharacter (hred := hred) q) = (liuRootCharacter e ν q).toMul.val := by
  change (liuTJIso e ν).inv.hom (MonoidAlgebra.mapDomainBialgHom k (liuRootToL e ν)
    ((liuTadIso U hred).hom.hom (liuTadCharacter (hred := hred) q))) = _
  rw [show (liuTadIso U hred).hom.hom (liuTadCharacter (hred := hred) q) =
    MonoidAlgebra.single q 1 from
      congrArg (fun f ↦ _root_.CommHopfAlgCat.Hom.hom f (MonoidAlgebra.single q 1))
        (liuTadIso U hred).inv_hom_id, MonoidAlgebra.mapDomainBialgHom_single,
    ← (liuTorusCharactersEquiv G U hred _).apply_symm_apply (liuRootToL e ν q), liuTJIso_inv_single]
  rfl

/-- **The isomorphism `S ≅ T_ad` is the composite `S ⊂ T_J → T_ad`.** -/
theorem liuSAdjointIso_hom :
    (liuSAdjointIso e ν).hom =
      liuTJToTad e ν ≫ _root_.CommHopfAlgCat.mkQuotient TJ (liuSIdeal e ν) := by
  rw [← cancel_epi (liuTadIso U hred).inv]
  apply _root_.CommHopfAlgCat.hom_ext
  apply MonoidAlgebra.bialgHom_ext
  · intro q
    rw [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, liuSAdjointIso_hom_character,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, _root_.CommHopfAlgCat.hom_comp,
      BialgHom.comp_apply, liuTJToTad_liuTadCharacter]
  · exact Subsingleton.elim _ _

end
end LiuV3

#print axioms LiuV3.actualCenterTorusRestriction_surjective
#print axioms LiuV3.liuZTorusIdeal
#print axioms LiuV3.liuTadAlgebra
#print axioms LiuV3.liuTadProjection
#print axioms LiuV3.liuRootLatticeMap
#print axioms LiuV3.liuRootLatticeMap_exact
#print axioms LiuV3.kernelHopfIdeal_liuRootLatticeMap
#print axioms LiuV3.liuTadIso
#print axioms LiuV3.liuTadIso_hom_comp
#print axioms LiuV3.liuRootToL
#print axioms LiuV3.liuRootCharacter_eq
#print axioms LiuV3.liuTJToTad
#print axioms LiuV3.liuTJToTad_comp
#print axioms LiuV3.liuTadCharacter
#print axioms LiuV3.liuTadProjection_liuTadCharacter
#print axioms LiuV3.liuAdjointChar
#print axioms LiuV3.liuAdjointChar_bijective
#print axioms LiuV3.liuSAdjointIso
#print axioms LiuV3.liuSAdjointIso_hom_character
#print axioms LiuV3.liuTJToTad_liuTadCharacter
#print axioms LiuV3.liuSAdjointIso_hom
