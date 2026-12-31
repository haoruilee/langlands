/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1TorusSAdjoint

/-! # Liu v3, Lemma 11.1(2), p. 147: `T_ad = T_G/Z(G)` is the image of `T_G` in `G_ad`

`G_ad := G/Z(G)` is the represented quotient by the scheme-theoretic centre
(`FiniteTypeCommHopfAlgCat.centerQuotient`, the Hopf algebra of `Z(G)`-coinvariant functions).

* `liuTadToGad`: the homomorphism `T_ad → G_ad` induced by `T_G ⊂ G` (on coordinate algebras);
  `liuTadToGad_comp`: `T_G → T_ad → G_ad` is `T_G ⊂ G → G_ad`.
* `liuTadToGad_surjective`: **`T_ad → G_ad` is a closed immersion** (trivial scheme-theoretic
  kernel, `kernelHopfIdeal_liuTadToGad`). So `T_ad` is the scheme-theoretic image of `T_G` in
  `G_ad`, which is the paper's maximal torus of `G_ad`; and `S ≅ T_ad` (`liuSAdjointIso`) says
  that `S ⊂ T_J → T_ad ⊂ G_ad` is an isomorphism onto it.

Maximality of `T_ad` (`IsMaximalTorus`, via `SplitMaximalTorus`) is `liuTad_splitMaximal` in
`Lemma11_1TorusSMaximal.lean`. The comparison with
`J → J/Z(J)` is in `Lemma11_1TorusSAdjointJ.lean` and `Lemma11_1TorusSMaximalKernel.lean`. -/
namespace LiuV3
open CategoryTheory TauCeti
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)}

local notation "D" => maximalTorusCoordinate (k := k) (r := r)

variable (G) in
/-- `O(G_ad)`, `G_ad = G/Z(G)`. -/
abbrev liuGadAlgebra : _root_.CommHopfAlgCat.{u} k :=
  (FiniteTypeCommHopfAlgCat.centerQuotient (FiniteTypeCommHopfAlgCat.of k G)).obj

variable (G) in
/-- The quotient map `G → G_ad` (on coordinate algebras). -/
abbrev liuGadProjection : liuGadAlgebra G ⟶ G :=
  FiniteTypeCommHopfAlgCat.centerQuotientι (FiniteTypeCommHopfAlgCat.of k G)

/-- `Z(G) = Z(G) ∩ T_G`: the centre of `G` is the inverse image of `Z(G) ⊂ T_G` under `T_G ⊂ G`. -/
theorem centerDefiningIdeal_eq_comap :
    TauCeti.CommHopfAlgCat.centerDefiningIdeal G =
      (liuZTorusIdeal U hred).comapOfSurjective U.coordinateMap.hom U.surjective := by
  ext x
  rw [HopfIdeal.mem_comapOfSurjective, liuZTorusIdeal, HopfIdeal.mem_kerOfSurjective,
    ← _root_.CommHopfAlgCat.comp_apply, actualCenterTorusRestriction_comp,
    _root_.CommHopfAlgCat.mkQuotient_eq_zero_iff]

/-- The kernel of `T_G ⊂ G → G_ad` is `Z(G)`. -/
theorem kernelHopfIdeal_liuGadProjection_comp :
    TauCeti.CommHopfAlgCat.kernelHopfIdeal (liuGadProjection G ≫ U.coordinateMap) =
      liuZTorusIdeal U hred := by
  rw [TauCeti.CommHopfAlgCat.kernelHopfIdeal_comp,
    FiniteTypeCommHopfAlgCat.kernelHopfIdeal_centerQuotientι_eq]
  change (TauCeti.CommHopfAlgCat.centerDefiningIdeal G).map U.coordinateMap.hom = _
  rw [centerDefiningIdeal_eq_comap (hred := hred)]
  exact HopfIdeal.map_comapOfSurjective _ _ _

variable (U hred) in
/-- **The homomorphism `T_ad = T_G/Z(G) → G_ad = G/Z(G)`** induced by `T_G ⊂ G`. -/
def liuTadToGad : liuGadAlgebra G ⟶ liuTadAlgebra U hred :=
  TauCeti.CommHopfAlgCat.liftCoinvariants (HopfIdeal.isNormal_of_isCocomm (liuZTorusIdeal U hred))
    (liuGadProjection G ≫ U.coordinateMap) (kernelHopfIdeal_liuGadProjection_comp (hred := hred)).le

/-- `T_G → T_ad → G_ad` is `T_G ⊂ G → G_ad`. -/
theorem liuTadToGad_comp :
    liuTadToGad U hred ≫ liuTadProjection U hred = liuGadProjection G ≫ U.coordinateMap :=
  TauCeti.CommHopfAlgCat.liftCoinvariants_comp_coinvariantsι
    (HopfIdeal.isNormal_of_isCocomm (liuZTorusIdeal U hred)) _ _

/-- `T_ad → G_ad` has trivial scheme-theoretic kernel. -/
theorem kernelHopfIdeal_liuTadToGad :
    TauCeti.CommHopfAlgCat.kernelHopfIdeal (liuTadToGad U hred) =
      HopfIdeal.augmentation k (liuTadAlgebra U hred) := by
  apply HopfIdeal.map_injective_of_faithfullyFlat (liuTadProjection U hred).hom
    (TauCeti.CommHopfAlgCat.faithfullyFlat_coinvariantsι _)
  change (TauCeti.CommHopfAlgCat.kernelHopfIdeal (liuTadToGad U hred)).map
      (liuTadProjection U hred).hom =
    (TauCeti.CommHopfAlgCat.kernelHopfIdeal (liuTadProjection U hred))
  rw [← TauCeti.CommHopfAlgCat.kernelHopfIdeal_comp, liuTadToGad_comp,
    kernelHopfIdeal_liuGadProjection_comp (hred := hred)]
  exact (TauCeti.CommHopfAlgCat.kernelHopfIdeal_coinvariantsι _).symm

/-- **`T_ad → G_ad` is a closed immersion**: `T_ad = T_G/Z(G)` is a closed subgroup scheme of
`G_ad`, the scheme-theoretic image of `T_G`. -/
theorem liuTadToGad_surjective : Function.Surjective (liuTadToGad U hred).hom :=
  _root_.CommHopfAlgCat.Hom.surjective_of_kernelHopfIdeal_eq_augmentation _
    kernelHopfIdeal_liuTadToGad

end
end LiuV3

#print axioms LiuV3.liuGadAlgebra
#print axioms LiuV3.liuGadProjection
#print axioms LiuV3.centerDefiningIdeal_eq_comap
#print axioms LiuV3.kernelHopfIdeal_liuGadProjection_comp
#print axioms LiuV3.liuTadToGad
#print axioms LiuV3.liuTadToGad_comp
#print axioms LiuV3.kernelHopfIdeal_liuTadToGad
#print axioms LiuV3.liuTadToGad_surjective
