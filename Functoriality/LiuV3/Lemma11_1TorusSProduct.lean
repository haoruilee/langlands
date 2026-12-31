/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1TorusS

/-! # Liu v3, Lemma 11.1(2), p. 147: `T_J = S × G_m^m` as group schemes

> [...] The center `G_m^m` is the common kernel of the simple roots and `χ_i` restricts to `ε_i`
> on `G_m^m`. Thus `T_J = S × G_m^m` [...]   (proof of Lemma 11.1(2), p. 147)

* `liuCenterRestriction`: the inclusion of the centre `G_m^m ⊂ T_J` (on coordinate algebras); it is
  the restriction of the inclusion `G_m^m → J` (`liuTorusInclusion_comp_liuCenterRestriction`).
* `liuChiMap_comp_liuCenterRestriction`: `χ_j` restricts to `ε_j` on `G_m^m`, i.e. the composite
  `G_m^m ⊂ T_J → G_m^m` of the centre inclusion and `χ` is the identity.
* `liuTJProductIso`: `O(T_J) ≅ O(S) ⊗ O(G_m^m)` as Hopf algebras, and it is the comorphism of the
  multiplication `S × G_m^m → T_J`, `(s, z) ↦ s z` (`liuTJProductIso_hom_apply`): `f ↦
  (f|_S ⊗ f|_{G_m^m}) ∘ Δ`. So multiplication `S × G_m^m → T_J` is an isomorphism of group
  schemes, compatibly with the inclusions of `S` and of the centre `G_m^m`. -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)

local notation "TJ" => liuTJ G U hred (selectedWeights e ν)
local notation "XJ" => Additive (LiuTorusCharacters G U hred (selectedWeights e ν))
local notation "LJ" => ActualEnlargementCharacters U (liuWeights (selectedWeights e ν))

variable (G U hred) in
/-- **The inclusion of the centre `G_m^m ⊂ T_J`**: `G_m^m → T_G × G_m^m → T_J`, `z ↦ [(1, z)]`
(on coordinate algebras). -/
def liuCenterRestriction (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)) :
    liuTJ G U hred ϖ ⟶ liuTorus (k := k) m :=
  centralEnlargementTorusProjection G (liuTorus m) (liuGraph G U hred ϖ) U ≫
    _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectRight (R := k))

/-- The centre inclusion `G_m^m ⊂ T_J` followed by `T_J ⊂ J` is the inclusion `G_m^m → J`, whose
image is the centre of `J` (`Lemma11_1Part1.center`). -/
theorem liuTorusInclusion_comp_liuCenterRestriction (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)) :
    centralEnlargementTorusInclusion G (liuTorus m) (liuGraph G U hred ϖ) U ≫
      liuCenterRestriction G U hred ϖ = liuJRight G U hred ϖ := by
  rw [liuCenterRestriction, ← Category.assoc, centralEnlargementTorus_factor,
    centralEnlargementTorusRestriction, Category.assoc]
  congr 1
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro x y
  change Bialgebra.TensorProduct.projectRight (R := k)
    (U.coordinateMap.hom x ⊗ₜ y) = Bialgebra.TensorProduct.projectRight (R := k) (x ⊗ₜ y)
  simp

/-- A character `a` of `T_J` restricts on the centre `G_m^m` to its `ℤ^m`-weight. -/
theorem liuCenterRestriction_val (a : LiuTorusCharacters G U hred (selectedWeights e ν)) :
    (liuCenterRestriction G U hred _).hom a.val =
      MonoidAlgebra.single (liuTorusCharactersEquiv G U hred _ a).1.2 1 := by
  change Bialgebra.TensorProduct.projectRight (R := k) (liuTJPullback G U hred _ a.val) = _
  rw [pullback_liuTorusCharactersEquiv, prodCharacter]
  simp

/-- The `ℤ^m`-weight of `∑ w_j χ_j` is `w`. -/
theorem liuCharacterWeights_liuChiAdd (w : ULift.{u} (Fin m) →₀ ℤ) :
    (liuTorusCharactersEquiv G U hred _ (liuChiAdd e ν w).toMul).1.2 = Multiplicative.ofAdd w := by
  have h : (AddMonoidHom.snd _ _).comp ((liuCharacterWeights G U hred _).comp (liuChiAdd e ν)) =
      AddMonoidHom.id _ := by
    ext j
    simp [liuChiAdd, liuCharacterWeights_basis_inr]
  exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun h w)

/-- **`χ_j` restricts to `ε_j` on the centre `G_m^m`**: `G_m^m ⊂ T_J --χ--> G_m^m` is the
identity. -/
theorem liuChiMap_comp_liuCenterRestriction :
    liuChiMap e ν ≫ liuCenterRestriction G U hred _ = 𝟙 (liuTorus (k := k) m) := by
  apply _root_.CommHopfAlgCat.hom_ext
  apply MonoidAlgebra.bialgHom_ext
  · intro w
    change (liuCenterRestriction G U hred _).hom ((liuChiMap e ν).hom (MonoidAlgebra.single w 1)) = _
    rw [liuChiMap_single, liuCenterRestriction_val, liuCharacterWeights_liuChiAdd]
    rfl
  · exact Subsingleton.elim _ _

/-- The characters of `S × G_m^m` in the coordinates of `liuSSimpleRootIso`: `a ↦` (simple-root
coordinates of `a|_S`, `ℤ^m`-weight of `a`). -/
def liuSplitChar : LJ →* Multiplicative (ULift.{u} (Fin t.rank) →₀ ℤ) ×
    Multiplicative (ULift.{u} (Fin m) →₀ ℤ) :=
  (liuSRootChar e ν).prod ((MonoidHom.snd _ _).comp (Subgroup.subtype _))

/-- `X^*(T_J) ≅ X^*(S) × ℤ^m` (`liuRestrictionEquiv`), in the coordinates of `liuSplitChar`. -/
theorem liuSplitChar_bijective : Function.Bijective (liuSplitChar e ν) := by
  let F : (XJ ⧸ liuChiSpan e ν) × (Fin m → ℤ) → Multiplicative (ULift.{u} (Fin t.rank) →₀ ℤ) ×
      Multiplicative (ULift.{u} (Fin m) →₀ ℤ) := fun q ↦
    (Multiplicative.ofAdd (Finsupp.domCongr Equiv.ulift.symm ((liuCharacterBasisS e ν).repr q.1)),
      Multiplicative.ofAdd ((liuCoordEquiv m).symm q.2))
  have hF : Function.Bijective F :=
    (Multiplicative.ofAdd.bijective.comp ((Finsupp.domCongr Equiv.ulift.symm).bijective.comp
      (liuCharacterBasisS e ν).repr.bijective)).prodMap
      (Multiplicative.ofAdd.bijective.comp (liuCoordEquiv m).symm.bijective)
  have h : ⇑(liuSplitChar e ν) = F ∘ liuRestrictionEquiv e ν ∘ Additive.ofMul ∘
      (liuTorusCharactersEquiv G U hred _).symm := by
    funext p
    simp only [Function.comp_apply, liuRestrictionEquiv_apply, F, AddEquiv.symm_apply_apply]
    refine Prod.ext rfl ?_
    simp [liuSplitChar, liuCharacterWeights]
  rw [h]
  exact hF.comp ((liuRestrictionEquiv e ν).bijective.comp
    (Additive.ofMul.bijective.comp (MulEquiv.bijective _)))

variable (k) in
/-- `O(G_m^a × G_m^b) ≅ O(G_m^a) ⊗ O(G_m^b)`. -/
def liuProductTensorIso (a b : ℕ) :
    _root_.CommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin a) →₀ ℤ) ×
      Multiplicative (ULift.{u} (Fin b) →₀ ℤ))) ≅
    _root_.CommHopfAlgCat.of k (liuTorus (k := k) a ⊗[k] liuTorus (k := k) b) :=
  _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.prodTensorBialgEquiv k)

omit [Algebra.FiniteType k G] in
theorem liuProductTensorIso_hom_single {a b : ℕ} (p : Multiplicative (ULift.{u} (Fin a) →₀ ℤ) ×
    Multiplicative (ULift.{u} (Fin b) →₀ ℤ)) :
    (liuProductTensorIso k a b).hom.hom (MonoidAlgebra.single p 1) =
      MonoidAlgebra.single p.1 1 ⊗ₜ[k] MonoidAlgebra.single p.2 1 :=
  MonoidAlgebra.prodTensorBialgEquiv_single k p 1

/-- **Liu v3, Lemma 11.1(2), p. 147: `T_J = S × G_m^m`**, as Hopf algebras
`O(T_J) ≅ O(S) ⊗ O(G_m^m)`. It is the comorphism of the multiplication `S × G_m^m → T_J`
(`liuTJProductIso_hom_apply`). -/
def liuTJProductIso : TJ ≅ _root_.CommHopfAlgCat.of k (liuS e ν ⊗[k] liuTorus (k := k) m) :=
  liuTJIso e ν ≪≫
    _root_.CommHopfAlgCat.isoMk (BialgEquiv.ofBijective
      (MonoidAlgebra.mapDomainBialgHom k (liuSplitChar e ν))
      ⟨TauCeti.MonoidAlgebra.mapDomainBialgHom_injective_of_injective k
        (liuSplitChar_bijective e ν).1,
       MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k (liuSplitChar_bijective e ν).2⟩) ≪≫
    liuProductTensorIso k t.rank m ≪≫
    _root_.CommHopfAlgCat.tensorProductCongr (liuSSimpleRootIso e ν).symm (Iso.refl _)

theorem liuTJProductIso_hom_val (a : LiuTorusCharacters G U hred (selectedWeights e ν)) :
    (liuTJProductIso e ν).hom.hom a.val =
      (_root_.CommHopfAlgCat.mkQuotient TJ (liuSIdeal e ν)).hom a.val ⊗ₜ
        (liuCenterRestriction G U hred _).hom a.val := by
  have h : (liuTJProductIso e ν).hom.hom a.val =
      (_root_.CommHopfAlgCat.tensorProductCongr (liuSSimpleRootIso e ν).symm (Iso.refl _)).hom.hom
        ((liuProductTensorIso k t.rank m).hom.hom (MonoidAlgebra.mapDomainBialgHom k
          (liuSplitChar e ν) ((liuTJIso e ν).hom.hom a.val))) := rfl
  rw [h, liuTJIso_hom_val, MonoidAlgebra.mapDomainBialgHom_single]
  rw [liuProductTensorIso_hom_single, _root_.CommHopfAlgCat.tensorProductCongr_hom_hom,
    Bialgebra.TensorProduct.map_tmul, liuCenterRestriction_val]
  congr 1
  have := liuSSimpleRootIso_inv_coord e ν (Additive.ofMul a)
  simp only [toMul_ofMul] at this
  rw [← this]
  simp [liuSplitChar, liuSRootChar]

/-- **The isomorphism `T_J = S × G_m^m` is multiplication**: `liuTJProductIso` sends `f ∈ O(T_J)`
to `(f|_S ⊗ f|_{G_m^m}) (Δ f)`, the pullback of `f` along `S × G_m^m → T_J`, `(s, z) ↦ s z`. -/
theorem liuTJProductIso_hom_apply (x : TJ) :
    (liuTJProductIso e ν).hom.hom x =
      TensorProduct.map (_root_.CommHopfAlgCat.mkQuotient TJ (liuSIdeal e ν)).hom.toLinearMap
        (liuCenterRestriction G U hred _).hom.toLinearMap (Coalgebra.comul (R := k) x) := by
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (liuTJIso e ν).inv).2 x
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | single p c =>
    have hp : MonoidAlgebra.single p c = c • MonoidAlgebra.single p (1 : k) := by
      rw [MonoidAlgebra.smul_single', mul_one]
    obtain ⟨a, rfl⟩ := (liuTorusCharactersEquiv G U hred _).surjective p
    rw [hp, map_smul, map_smul, map_smul, map_smul, liuTJIso_inv_single, liuTJProductIso_hom_val,
      a.isGroupLikeElem_val.comul_eq_tmul_self, TensorProduct.map_tmul]
    rfl

end
end LiuV3

#print axioms LiuV3.liuCenterRestriction
#print axioms LiuV3.liuTorusInclusion_comp_liuCenterRestriction
#print axioms LiuV3.liuCenterRestriction_val
#print axioms LiuV3.liuCharacterWeights_liuChiAdd
#print axioms LiuV3.liuChiMap_comp_liuCenterRestriction
#print axioms LiuV3.liuSplitChar
#print axioms LiuV3.liuSplitChar_bijective
#print axioms LiuV3.liuProductTensorIso
#print axioms LiuV3.liuProductTensorIso_hom_single
#print axioms LiuV3.liuTJProductIso
#print axioms LiuV3.liuTJProductIso_hom_val
#print axioms LiuV3.liuTJProductIso_hom_apply
