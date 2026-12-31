/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1ActualAssembly
import Functoriality.LiuV3.Lemma11_1TorusSProduct
import Functoriality.LiuV3.Lemma11_1TorusSMaximalKernel
import Functoriality.LiuV3.Lemma11_1TorusSMaximal

/-! # Liu v3, Lemma 11.1(2), p. 147, with `S` an actual group scheme

`Lemma11_1TorusSActual` strengthens the `S`-clauses of `Lemma11_1Actual` (where `X^*(S)` was
*defined* as `X^*(T_J)/⟨χ_j⟩`) to statements about the closed subgroup scheme
`S = ⋂_j ker χ_j ⊂ T_J` (`liuS`, `Lemma11_1TorusS.lean`), the actual tori `G_m^m`, `G_m^{rank}`,
`T_ad = T_G/Z(G)` and the actual group `G_ad = G/Z(G)`. All are Hopf-algebra statements
(coordinate rings, arrows reversed).

**Relation to `Lemma11_1Actual`.** Its caveat ("`S` is not constructed as a group scheme; `X^*(S)`
is defined as `X^*(T_J)/⟨χ_j⟩`; `S ≅ T_{G_ad}` is stated as `Q ≅ X^*(S)`") is addressed here:
the fields `S_ideal`, `simpleRoots`, `product`, `adjoint`, `adjoint_embedding`, `toGad`,
`centerQuotient` and `maximal` are the group-scheme statements.

**`Δ`.** The `Δ`-compatibility of `T_J = S × G_m^m`, including the `Δ`-stability of the ideal of
`S`, is in `Lemma11_1DeltaActual.lean` and `Lemma11_1DeltaTorusS.lean` (`lemma11_1_delta` in
`Lemma11_1Main.lean`).

Maximality of `T_ad` (`maximal`) is in Tau Ceti's sense (`SplitMaximalTorus`, maximal in geometric
fibres), the notion used throughout. -/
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

/-- Lemma 11.1(1)–(3) (`Lemma11_1Actual`) together with the group-scheme form of the clauses of
(2) about `S := ⋂_{j ∈ m} ker χ_j`, `χ_j = (ϖ_j − n_j α_j, ε_j)`. -/
structure Lemma11_1TorusSActual : Prop where
  /-- (1)–(3) at the level of characters. -/
  actual : Lemma11_1Actual e ν
  /-- `S` is the closed subgroup scheme of `T_J` cut out by the `χ_j − 1`. -/
  S_ideal : (liuSIdeal e ν).toIdeal =
    Ideal.span (Set.range fun j : Fin m ↦ (liuCharacterBasis e ν (.inr j)).toMul.val - 1)
  /-- The simple roots identify `S` with `G_m^{rank}`: `s ↦ (α_i(s))_i` is an isomorphism. -/
  simpleRoots : ∃ φ : liuS e ν ≅ liuTorus (k := k) t.rank, ∀ i,
    φ.inv.hom (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single ⟨i⟩ 1)) 1) =
      (_root_.CommHopfAlgCat.mkQuotient TJ (liuSIdeal e ν)).hom
        (liuCharacterBasis e ν (.inl i)).toMul.val
  /-- The centre `G_m^m ⊂ T_J` is the restriction of `G_m^m → J`, and `χ|_{G_m^m} = id`. -/
  center : centralEnlargementTorusInclusion G (liuTorus m)
      (liuGraph G U hred (selectedWeights e ν)) U ≫ liuCenterRestriction G U hred _ =
        liuJRight G U hred _ ∧
    liuChiMap e ν ≫ liuCenterRestriction G U hred _ = 𝟙 (liuTorus (k := k) m)
  /-- `T_J = S × G_m^m`: multiplication `S × G_m^m → T_J` is an isomorphism. -/
  product : ∃ Φ : TJ ≅ _root_.CommHopfAlgCat.of k (liuS e ν ⊗[k] liuTorus (k := k) m), ∀ x,
    Φ.hom.hom x = TensorProduct.map
      (_root_.CommHopfAlgCat.mkQuotient TJ (liuSIdeal e ν)).hom.toLinearMap
      (liuCenterRestriction G U hred _).hom.toLinearMap (Coalgebra.comul (R := k) x)
  /-- `S ⊂ T_J → T_ad` is an isomorphism, with character map `q ↦ (q, 0)|_S`. -/
  adjoint : ∃ ψ : liuTadAlgebra U hred ≅ liuS e ν,
    ψ.hom = liuTJToTad e ν ≫ _root_.CommHopfAlgCat.mkQuotient TJ (liuSIdeal e ν) ∧
    ∀ q, ψ.hom.hom (liuTadCharacter (hred := hred) q) =
      (_root_.CommHopfAlgCat.mkQuotient TJ (liuSIdeal e ν)).hom (liuRootCharacter e ν q).toMul.val
  /-- `T_ad ⊂ G_ad` is a closed immersion, and `T_J ⊂ J → G_ad` is `T_J → T_ad ⊂ G_ad`. -/
  adjoint_embedding : Function.Surjective (liuTadToGad U hred).hom ∧
    liuJToGad U hred _ ≫ centralEnlargementTorusInclusion G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U = liuTadToGad U hred ≫ liuTJToTad e ν
  /-- `S ⊂ T_J ⊂ J → G_ad` is the closed immersion `S ≅ T_ad ⊂ G_ad` (image `T_ad`). -/
  toGad : liuJToGad U hred _ ≫ centralEnlargementTorusInclusion G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U ≫
        _root_.CommHopfAlgCat.mkQuotient _ (liuSIdeal e ν) =
      liuTadToGad U hred ≫ (liuSAdjointIso e ν).hom ∧
    Function.Surjective (liuJToGad U hred _ ≫ centralEnlargementTorusInclusion G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U ≫
        _root_.CommHopfAlgCat.mkQuotient _ (liuSIdeal e ν)).hom
  /-- `J/Z(J) ≅ G_ad`: the kernel of `J → G_ad` is the centre `Z(J)`, and `J → G_ad` factors
  as `J → J/Z(J) ≅ G_ad`. -/
  centerQuotient : TauCeti.CommHopfAlgCat.kernelHopfIdeal (liuJToGad U hred (selectedWeights e ν)) =
      TauCeti.CommHopfAlgCat.centerDefiningIdeal (liuJ G U hred (selectedWeights e ν)) ∧
    ∃ φ : (FiniteTypeCommHopfAlgCat.centerQuotient
        (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred (selectedWeights e ν)))).obj ≅
          liuGadAlgebra G,
      φ.hom ≫ liuJToGad U hred _ = FiniteTypeCommHopfAlgCat.centerQuotientι _
  /-- `T_ad ⊂ G_ad` is a split maximal torus of `G_ad`, of rank `rank t`. -/
  maximal : ∃ S : SplitMaximalTorus k (liuGadAlgebra G) t.rank,
    S.definingIdeal = HopfIdeal.kerOfSurjective (liuTadToGad U hred).hom liuTadToGad_surjective

/-- **Liu v3, Lemma 11.1(1)–(3), with `S` and `G_ad` as actual group schemes**, under the
paper's generation hypothesis `hgen` (used for `actual` and `centerQuotient`). -/
theorem lemma11_1_torusS_actual (hgen : LiuGenerates G U (selectedWeights e ν)) :
    Lemma11_1TorusSActual e ν :=
  have hm := sup_eq_top_of_liuGenerates e hgen
  { actual := lemma11_1_actual e ν hgen
    S_ideal := liuSIdeal_toIdeal e ν
    simpleRoots := ⟨liuSSimpleRootIso e ν, liuSSimpleRootIso_inv_single e ν⟩
    center := ⟨liuTorusInclusion_comp_liuCenterRestriction _, liuChiMap_comp_liuCenterRestriction e ν⟩
    product := ⟨liuTJProductIso e ν, liuTJProductIso_hom_apply e ν⟩
    adjoint := ⟨liuSAdjointIso e ν, liuSAdjointIso_hom e ν, liuSAdjointIso_hom_character e ν⟩
    adjoint_embedding := ⟨liuTadToGad_surjective, liuJToGad_comp_torusInclusion e ν⟩
    toGad := ⟨liuS_toGad e ν, liuS_toGad_surjective e ν⟩
    centerQuotient := ⟨kernelHopfIdeal_liuJToGad_eq_center e ν hm,
      liuJCenterQuotientIso e ν hm, liuJCenterQuotientIso_hom_comp e ν hm⟩
    maximal := liuTad_splitMaximal e ν }

end
end LiuV3

#print axioms LiuV3.lemma11_1_torusS_actual
