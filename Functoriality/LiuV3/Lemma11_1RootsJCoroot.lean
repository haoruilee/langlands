/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1RootsJBase
import Functoriality.LiuV3.Lemma11_1Rank
import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.BaseChange

/-! # Liu v3, Lemma 11.1(1), p. 147: the coroots of `J` vanish on the characters of `J/G`

For `w ∈ ℤ^m` with `∑ w_i ϖ_i ∈ Q`, the character `(0, w)` of `G × G_m^m` is trivial on the graph
of `Z(G)`, so it is a character `χ_w` of `J` (a group-like element of `O(J)`, `liuJCharacter`).
Characters of `J` are class functions, so every point of `J` over `k̄` normalizing `S` fixes their
restrictions to `S`; in particular the reflections of the root datum of `(J, S)` fix them, and
`⟨χ_w|_S, α_J^∨⟩ = 0` for every coroot (`toLinearMap_coroot_liuJCharacter`). -/
namespace LiuV3
open CategoryTheory TauCeti Derivation
open scoped TensorProduct
universe u
noncomputable section

section GroupLike
variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [CommRing B] [Bialgebra k A]
  [Bialgebra k B]

/-- An element whose image under an injective bialgebra map is group-like is group-like. -/
theorem isGroupLikeElem_of_injective (f : A →ₐc[k] B) (hf : Function.Injective f) {x : A}
    (h : IsGroupLikeElem k (f x)) : IsGroupLikeElem k x where
  counit_eq_one := by rw [← CoalgHomClass.counit_comp_apply f, h.counit_eq_one]
  comul_eq_tmul_self := by
    apply TensorProduct.map_injective_of_flat_flat (f : A →ₗ[k] B) (f : A →ₗ[k] B) hf hf
    rw [TensorProduct.map_tmul]
    rw [CoalgHomClass.map_comp_comul_apply f x, h.comul_eq_tmul_self]
    rfl

end GroupLike

section ClassFunction
variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **Characters are class functions**: a group-like element of a commutative Hopf algebra is
invariant under conjugation. -/
theorem mem_classFunctions_of_isGroupLikeElem {f : H} (hf : IsGroupLikeElem k f) :
    f ∈ HopfAlgebra.classFunctions k H := by
  rw [HopfAlgebra.mem_classFunctions_iff_forall]
  intro A _ _ g x
  have hmul (a b : WithConv (H →ₐ[k] A)) : (a * b).ofConv f = a.ofConv f * b.ofConv f := by
    rw [AlgHom.convMul_apply, hf.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul]
  have hone : (g * g⁻¹).ofConv f = 1 := by
    rw [mul_inv_cancel, AlgHom.convOne_apply, hf.counit_eq_one, map_one]
  rw [hmul, hmul, mul_right_comm, ← hmul g g⁻¹, hone, one_mul]

end ClassFunction

variable {k : Type u} [Field k] (G : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k G]
  {r : ℕ} (U : SplitMaximalTorus k G r)
  (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  {m : ℕ} (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ))

/-- The weights `w ∈ ℤ^m` with `∑ w_i ϖ_i ∈ Q`: `(0, w)` is a character of `J = (G × G_m^m)/Z(G)`. -/
def liuJWeights : Subgroup (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) :=
  (actualRootLattice U).comap (liuWeights ϖ)

/-- `(0, w) ∈ L` for `w ∈ liuJWeights`. -/
theorem one_mk_mem_actualEnlargementCharacters {w : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)}
    (hw : w ∈ liuJWeights G U ϖ) :
    ((1 : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)), w) ∈ ActualEnlargementCharacters U (liuWeights ϖ) := by
  change actualGraphCharacterRestriction U (liuWeights ϖ) (1, w) = 1
  simp only [actualGraphCharacterRestriction, mul_apply, MonoidHom.coe_comp,
    Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, invMonoidHom_apply, map_one, one_mul,
    inv_eq_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hw

omit [Algebra.FiniteType k G] in
/-- `1 ⊗ t^w` is a character of `G × G_m^m`. -/
theorem isGroupLikeElem_one_tmul_single (w : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) :
    IsGroupLikeElem k ((1 : G) ⊗ₜ[k] (MonoidAlgebra.single w 1 : MonoidAlgebra k _) :
      productAlgebra G (liuTorus m)) where
  counit_eq_one := by
    simp
  comul_eq_tmul_self := by
    rw [TensorProduct.comul_tmul, Bialgebra.comul_one, MonoidAlgebra.comul_single]
    rfl

/-- `1 ⊗ t^w` is a coinvariant of the graph of `Z(G)`, i.e. a function on `J`. -/
theorem one_tmul_mem_coinvariants {w : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)}
    (hw : w ∈ liuJWeights G U ϖ) :
    ((1 : G) ⊗ₜ[k] (MonoidAlgebra.single w 1 : MonoidAlgebra k _) : productAlgebra G (liuTorus m)) ∈
      (centralGraphIdeal G (liuTorus m) (liuGraph G U hred ϖ)).coinvariants := by
  have hχ : (liuGraph G U hred ϖ).hom (MonoidAlgebra.single w 1) = 1 := by
    change (actualCenterCoordinateIso U hred).inv.hom (MonoidAlgebra.mapDomainBialgHom k
      (invMonoidHom.comp ((QuotientGroup.mk' (actualRootLattice U)).comp (liuWeights ϖ)))
      (MonoidAlgebra.single w 1)) = 1
    rw [MonoidAlgebra.mapDomainBialgHom_single]
    have : (invMonoidHom.comp ((QuotientGroup.mk' (actualRootLattice U)).comp (liuWeights ϖ))) w = 1 := by
      simp only [MonoidHom.coe_comp, Function.comp_apply, invMonoidHom_apply, QuotientGroup.mk'_apply,
        inv_eq_one, QuotientGroup.eq_one_iff]
      exact hw
    rw [this, ← MonoidAlgebra.one_def, map_one]
  rw [HopfIdeal.mem_coinvariants_iff]
  rw [(isGroupLikeElem_one_tmul_single G w).comul_eq_tmul_self, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  congr 1
  rw [Ideal.Quotient.mkₐ_eq_mk, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  refine (HopfIdeal.mem_kerOfSurjective (centralGraphMap G (liuTorus m) (liuGraph G U hred ϖ)).hom
    (centralGraphMap_surjective _ _ _)).2 ?_
  rw [map_sub, map_one, centralGraphMap, _root_.CommHopfAlgCat.tensorProductDesc_apply_tmul, map_one,
    one_mul, hχ, sub_self]

/-- **The character `(0, w)` of `J`**, for `∑ w_i ϖ_i ∈ Q`: the function `1 ⊗ t^w` on `G × G_m^m`,
which is invariant under the graph of `Z(G)`. -/
def liuJCharacter {w : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)} (hw : w ∈ liuJWeights G U ϖ) :
    liuJ G U hred ϖ :=
  ⟨_, one_tmul_mem_coinvariants G U hred ϖ hw⟩

theorem projection_liuJCharacter {w : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)}
    (hw : w ∈ liuJWeights G U ϖ) :
    (centralEnlargementProjection G (liuTorus m) (liuGraph G U hred ϖ)).hom
      (liuJCharacter G U hred ϖ hw) = (1 : G) ⊗ₜ[k] (MonoidAlgebra.single w 1 : MonoidAlgebra k _) :=
  rfl

theorem isGroupLikeElem_liuJCharacter {w : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)}
    (hw : w ∈ liuJWeights G U ϖ) : IsGroupLikeElem k (liuJCharacter G U hred ϖ hw) :=
  isGroupLikeElem_of_injective _ (centralEnlargement_exact G (liuTorus m) (liuGraph G U hred ϖ)).faithfullyFlat.injective
    (by rw [projection_liuJCharacter]; exact isGroupLikeElem_one_tmul_single G w)

/-- `χ_w` restricted to `T_J` is the character `(0, w) ∈ L`. -/
theorem liuSigma_liuJCharacter {w : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)}
    (hw : w ∈ liuJWeights G U ϖ) :
    liuSigma G U hred ϖ (liuJCharacter G U hred ϖ hw) =
      MonoidAlgebra.single ⟨(1, w), one_mk_mem_actualEnlargementCharacters G U ϖ hw⟩ 1 := by
  apply MonoidAlgebra.mapDomain_injective (Subgroup.subtype_injective
    (ActualEnlargementCharacters U (liuWeights ϖ)))
  have h := DFunLike.congr_fun (liuPiE_comp_projection G U hred ϖ) (liuJCharacter G U hred ϖ hw)
  rw [BialgHom.comp_apply, BialgHom.comp_apply, projection_liuJCharacter] at h
  change MonoidAlgebra.mapDomainBialgHom k _ (liuSigma G U hred ϖ (liuJCharacter G U hred ϖ hw)) =
    MonoidAlgebra.mapDomainBialgHom k _ _
  rw [← h, MonoidAlgebra.mapDomainBialgHom_single]
  change (MonoidAlgebra.prodTensorBialgEquiv k (G := Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
    (H := Multiplicative (ULift.{u} (Fin m) →₀ ℤ))).symm
    (U.coordinateMap.hom 1 ⊗ₜ[k] MonoidAlgebra.single w 1) = _
  rw [map_one, MonoidAlgebra.one_def, MonoidAlgebra.prodTensorBialgEquiv_symm_single_tmul_single,
    mul_one]
  rfl

end

section Weyl
variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {n : ℕ}
  (S : SplitMaximalTorus k H n)

/-- **Points normalizing `S` fix the restrictions of characters.** If a character `f` of `H`
restricts to `χ` on `S`, every element of the Weyl group of `S` over `k̄` fixes `χ`: `1 ⊗ f` is a
class function of `k̄ ⊗ H`, so conjugation by points of `H` over `k̄` fixes it. -/
theorem apply_eq_of_mem_weylGroup_baseChange {f : H} (hf : IsGroupLikeElem k f)
    {χ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    (hχ : S.coordinateMap.hom f = MonoidAlgebra.single χ 1)
    {w : MulAut (Multiplicative (ULift.{u} (Fin n) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup (S.baseChange (AlgebraicClosure k)).coordinateMap.hom
      (S.baseChange (AlgebraicClosure k)).surjective) : w χ = χ := by
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ _).1 hw
  have h := DFunLike.congr_fun hg ((1 : AlgebraicClosure k) ⊗ₜ[k] f)
  have hcl := HopfAlgebra.tmul_mem_classFunctions_baseChange (R := k) (S := AlgebraicClosure k) (1 : AlgebraicClosure k)
    (mem_classFunctions_of_isGroupLikeElem hf)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, HopfAlgebra.pointConjugationAlgHom_apply_of_mem_classFunctions hcl] at h
  change (S.baseChange (AlgebraicClosure k)).coordinateMap.hom (1 ⊗ₜ f) =
    MonoidAlgebra.domCongr _ _ w ((S.baseChange (AlgebraicClosure k)).coordinateMap.hom (1 ⊗ₜ f)) at h
  rw [SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul, hχ, MonoidAlgebra.mapAlgHom_single,
    map_one, MonoidAlgebra.domCongr_single] at h
  exact ((MonoidAlgebra.single_left_injective (one_ne_zero (α := AlgebraicClosure k))) h).symm

variable (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))

/-- **The coroots vanish on characters of the group.** If a character of `H` restricts to `χ` on
`S`, then `⟨χ, α^∨⟩ = 0` for every coroot `α^∨` of `(H, S)`: the reflection `s_α` is induced by a
point normalizing `S` over `k̄`, so it fixes `χ`, and `s_α χ = χ - ⟨χ, α^∨⟩ α`. -/
theorem toLinearMap_coroot_eq_zero_of_isGroupLikeElem {f : H} (hf : IsGroupLikeElem k f)
    {χ : Multiplicative (ULift.{u} (Fin n) →₀ ℤ)}
    (hχ : S.coordinateMap.hom f = MonoidAlgebra.single χ 1)
    (i : Derivation.nontrivialAdjointWeights S.coordinateMap.hom) :
    (Functoriality.SplitMaximalTorus.rootDatum hH S).toLinearMap (Multiplicative.toAdd χ)
      ((Functoriality.SplitMaximalTorus.rootDatum hH S).coroot i) = 0 := by
  set P := Functoriality.SplitMaximalTorus.rootDatum hH S
  have hw := apply_eq_of_mem_weylGroup_baseChange S hf hχ
    (Functoriality.SplitMaximalTorus.toMulAut_reflection_rootDatum_mem_weylGroup_baseChange hH S i)
  have h : P.reflection i (Multiplicative.toAdd χ) = Multiplicative.toAdd χ := by
    have := congrArg Multiplicative.toAdd hw
    rw [← RootPairing.Equiv.reflection_weightEquiv, ← RootPairing.Equiv.weightHom_apply,
      RootPairing.Equiv.weightHom_apply_eq_smul]
    exact this
  rw [RootPairing.reflection_apply, sub_eq_self] at h
  exact (smul_eq_zero.1 h).resolve_right (P.ne_zero i)

end Weyl
section LiuJ
variable {k : Type u} [Field k] (G : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k G]
  {r : ℕ} (U : SplitMaximalTorus k G r)
  (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  {m : ℕ} (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ))
  {n : ℕ} (S : SplitMaximalTorus k (liuJ G U hred ϖ) n)
  (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m) (liuGraph G U hred ϖ) U)

/-- The character `χ_w` of `J` restricts to `S` as the image of `(0, w)` under `liuSCharEquiv`. -/
theorem coordinateMap_liuJCharacter {w : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)}
    (hw : w ∈ liuJWeights G U ϖ) :
    S.coordinateMap.hom (liuJCharacter G U hred ϖ hw) = MonoidAlgebra.single
      (liuSCharEquiv G U hred ϖ S hS ⟨(1, w), one_mk_mem_actualEnlargementCharacters G U ϖ hw⟩) 1 := by
  rw [coordinateMap_eq_mapDomain_liuSigma G U hred ϖ S hS, BialgHom.comp_apply,
    liuSigma_liuJCharacter, MonoidAlgebra.mapDomainBialgHom_single]
  rfl

variable (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred ϖ)))

/-- **`⟨(0, w), α_J^∨⟩ = 0`** for every coroot `α_J^∨` of `(J, S)` and every `w ∈ ℤ^m` with
`∑ w_i ϖ_i ∈ Q`. -/
theorem toLinearMap_coroot_liuJCharacter {w : Multiplicative (ULift.{u} (Fin m) →₀ ℤ)}
    (hw : w ∈ liuJWeights G U ϖ) (i : Derivation.nontrivialAdjointWeights S.coordinateMap.hom) :
    (Functoriality.SplitMaximalTorus.rootDatum hJ S).toLinearMap (Multiplicative.toAdd
      (liuSCharEquiv G U hred ϖ S hS ⟨(1, w), one_mk_mem_actualEnlargementCharacters G U ϖ hw⟩))
      ((Functoriality.SplitMaximalTorus.rootDatum hJ S).coroot i) = 0 :=
  toLinearMap_coroot_eq_zero_of_isGroupLikeElem S hJ (isGroupLikeElem_liuJCharacter G U hred ϖ hw)
    (coordinateMap_liuJCharacter G U hred ϖ S hS hw) i

end LiuJ
end LiuV3

#print axioms LiuV3.isGroupLikeElem_of_injective
#print axioms LiuV3.mem_classFunctions_of_isGroupLikeElem
#print axioms LiuV3.one_tmul_mem_coinvariants
#print axioms LiuV3.liuJCharacter
#print axioms LiuV3.isGroupLikeElem_liuJCharacter
#print axioms LiuV3.liuSigma_liuJCharacter
#print axioms LiuV3.apply_eq_of_mem_weylGroup_baseChange
#print axioms LiuV3.toLinearMap_coroot_eq_zero_of_isGroupLikeElem
#print axioms LiuV3.coordinateMap_liuJCharacter
#print axioms LiuV3.toLinearMap_coroot_liuJCharacter
