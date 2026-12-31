/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1TorusSAdjointEmbedding

/-! # Liu v3, Lemma 11.1(2), p. 147: `S ⊂ T_J ⊂ J → G_ad` maps `S` isomorphically onto `T_ad`

* `liuJToGad`: the homomorphism `J = (G × G_m^m)/Z(G) → G_ad = G/Z(G)`, `[(g, z)] ↦ [g]`
  (`liuJToGad_comp`).
* `liuJToGad_comp_torusInclusion`: on `T_J` it is `T_J → T_ad ⊂ G_ad`.
* `liuS_toGad`: **the composite `S ⊂ T_J ⊂ J → G_ad` is the closed immersion `T_ad ⊂ G_ad`
  composed with the isomorphism `S ≅ T_ad`**; in particular it is a closed immersion
  (`liuS_toGad_surjective`) whose image is `T_ad = T_G/Z(G)`, the image of `T_G` in `G_ad`.

`J → G_ad` is the natural map; `J/Z(J) ≅ G_ad` is `liuJCenterQuotientIso`
(`Lemma11_1TorusSMaximalKernel.lean`). -/
namespace LiuV3
open CategoryTheory TauCeti
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}

variable (U hred) in
/-- **The homomorphism `J → G_ad`, `[(g, z)] ↦ [g]`** (on coordinate algebras): `G × G_m^m → G →
G_ad` kills the graph of `Z(G)`. -/
def liuJToGad (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)) : liuGadAlgebra G ⟶ liuJ G U hred ϖ :=
  TauCeti.CommHopfAlgCat.liftCoinvariants
    (centralGraphIdeal_isCentral G (liuTorus m) (liuGraph G U hred ϖ)).isNormal
    (liuGadProjection G ≫ _root_.CommHopfAlgCat.ofHom
      (TauCeti.Bialgebra.TensorProduct.includeLeft (R := k)))
    (by
      rw [TauCeti.CommHopfAlgCat.kernelHopfIdeal_comp,
        FiniteTypeCommHopfAlgCat.kernelHopfIdeal_centerQuotientι_eq, HopfIdeal.map_le_iff]
      intro x hx
      rw [centralGraphIdeal, HopfIdeal.mem_kerOfSurjective]
      change (centralGraphMap G (liuTorus m) (liuGraph G U hred ϖ)).hom (x ⊗ₜ[k] 1) = 0
      rw [centralGraphMap, _root_.CommHopfAlgCat.tensorProductDesc_apply_tmul, map_one, mul_one,
        _root_.CommHopfAlgCat.mkQuotient_eq_zero_iff]
      exact hx)

/-- `G × G_m^m → J → G_ad` is `(g, z) ↦ [g]`. -/
theorem liuJToGad_comp (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)) :
    liuJToGad U hred ϖ ≫ centralEnlargementProjection G (liuTorus m) (liuGraph G U hred ϖ) =
      liuGadProjection G ≫ _root_.CommHopfAlgCat.ofHom
        (TauCeti.Bialgebra.TensorProduct.includeLeft (R := k)) :=
  TauCeti.CommHopfAlgCat.liftCoinvariants_comp_coinvariantsι _ _ _

variable {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)

/-- **`T_J ⊂ J → G_ad` is `T_J → T_ad ⊂ G_ad`.** -/
theorem liuJToGad_comp_torusInclusion :
    liuJToGad U hred _ ≫ centralEnlargementTorusInclusion G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U =
      liuTadToGad U hred ≫ liuTJToTad e ν := by
  have : Mono (centralEnlargementTorusProjection G (liuTorus m)
      (liuGraph G U hred (selectedWeights e ν)) U) :=
    ConcreteCategory.mono_of_injective _ (liuTJPullback_injective G U hred _)
  rw [← cancel_mono (centralEnlargementTorusProjection G (liuTorus m)
    (liuGraph G U hred (selectedWeights e ν)) U), Category.assoc, Category.assoc,
    centralEnlargementTorus_factor, liuTJToTad_comp, ← Category.assoc, liuTadToGad_comp,
    centralEnlargementTorusRestriction, ← Category.assoc, liuJToGad_comp, Category.assoc,
    Category.assoc]
  congr 1

/-- **Liu v3, Lemma 11.1(2), p. 147: `S` maps isomorphically to the maximal torus of `G_ad`.**
The composite `S ⊂ T_J ⊂ J → G_ad` (on coordinate algebras) factors as the closed immersion
`T_ad ⊂ G_ad` followed by the isomorphism `S ≅ T_ad` of `liuSAdjointIso`. -/
theorem liuS_toGad :
    liuJToGad U hred _ ≫ centralEnlargementTorusInclusion G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U ≫
        _root_.CommHopfAlgCat.mkQuotient _ (liuSIdeal e ν) =
      liuTadToGad U hred ≫ (liuSAdjointIso e ν).hom := by
  rw [← Category.assoc, liuJToGad_comp_torusInclusion, Category.assoc, liuSAdjointIso_hom]

/-- `S ⊂ T_J ⊂ J → G_ad` is a closed immersion (with image `T_ad`). -/
theorem liuS_toGad_surjective :
    Function.Surjective (liuJToGad U hred _ ≫ centralEnlargementTorusInclusion G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U ≫
        _root_.CommHopfAlgCat.mkQuotient _ (liuSIdeal e ν)).hom := by
  rw [liuS_toGad, _root_.CommHopfAlgCat.hom_comp]
  exact (ConcreteCategory.bijective_of_isIso (liuSAdjointIso e ν).hom).2.comp
    liuTadToGad_surjective

end
end LiuV3

#print axioms LiuV3.liuJToGad
#print axioms LiuV3.liuJToGad_comp
#print axioms LiuV3.liuJToGad_comp_torusInclusion
#print axioms LiuV3.liuS_toGad
#print axioms LiuV3.liuS_toGad_surjective
