/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1RootsJ
import Functoriality.LiuV3.ActualTorusRank

/-! # Liu v3, Lemma 11.1(1), p. 147: the weights of `T_J` on `Lie J` are exactly the `(α, 0)`

Let `S` be a split maximal torus of `J` cut out by the ideal of `T_J` (as in
`Lemma11_1Part1.split`). Its character lattice `ℤ^{r+m}` is identified with `L = X^*(T_J)` by the
unique isomorphism compatible with the restriction maps from `O(J)` (`liuSCharEquiv`,
`coordinateMap_eq_mapDomain_liuSigma`). The weights of `T_J` on `Lie J` are exactly the `(α, 0)`,
`α` a root of `(G, T_G)` (`nontrivialAdjointWeights_liuSigma`). The inclusion `⊇` is
`exists_mem_nontrivialAdjointWeights_liuSigma`; equality follows by counting:
`dim J = (r + m) + #Φ(J, S)` (`ringKrullDim_eq_add_ncard_nontrivialAdjointWeights`, `J` reductive)
and `dim J = dim (G × G_m^m) = r + #Φ(G, T_G) + m` (`G × G_m^m → J` is an isogeny). -/
namespace LiuV3
open CategoryTheory TauCeti Derivation
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k] (G : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k G]
  {r : ℕ} (U : SplitMaximalTorus k G r)
  (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  {m : ℕ} (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ))
  {n : ℕ} (S : SplitMaximalTorus k (liuJ G U hred ϖ) n)
  (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m) (liuGraph G U hred ϖ) U)

local notation "L" => ActualEnlargementCharacters U (liuWeights ϖ)

include hS in
/-- `T_J` and `S` are the same closed subgroup of `J`: `σ` and the coordinate map of `S` have the
same kernel. -/
theorem liuSigma_eq_zero_iff (x : liuJ G U hred ϖ) :
    liuSigma G U hred ϖ x = 0 ↔ S.coordinateMap.hom x = 0 := by
  set iso := actualEnlargementTorusCharacterIso U hred (liuWeights ϖ)
  rw [← SplitMaximalTorus.mem_definingIdeal, hS, HopfIdeal.mem_kerOfSurjective]
  change iso.hom.hom ((centralEnlargementTorusInclusion G (liuTorus m) (liuGraph G U hred ϖ) U).hom x) = 0 ↔ _
  constructor
  · intro h
    have := congrArg iso.inv.hom h
    rw [map_zero] at this
    exact (DFunLike.congr_fun (congrArg _root_.CommHopfAlgCat.Hom.hom iso.hom_inv_id) _).symm.trans this
  · intro h
    rw [h]
    exact map_zero iso.hom.hom

local notation "D" => maximalTorusCoordinate (k := k) (r := n)

include hS in
private theorem exists_comp_liuSigma :
    ∃ ψ : MonoidAlgebra k L →ₐc[k] D, ∀ x, ψ (liuSigma G U hred ϖ x) = S.coordinateMap.hom x :=
  Functoriality.exists_bialgHom_forall_eq (liuSigma_surjective G U hred ϖ) S.coordinateMap.hom
    fun x hx ↦ (liuSigma_eq_zero_iff G U hred ϖ S hS x).1 hx

include hS in
private theorem exists_comp_coordinateMap :
    ∃ ψ : D →ₐc[k] MonoidAlgebra k L, ∀ x, ψ (S.coordinateMap.hom x) = liuSigma G U hred ϖ x :=
  Functoriality.exists_bialgHom_forall_eq S.surjective (liuSigma G U hred ϖ)
    fun x hx ↦ (liuSigma_eq_zero_iff G U hred ϖ S hS x).2 hx

/-- **`X^*(T_J) = L ≃ ℤ^n = X^*(S)`**, the isomorphism of character groups induced by the unique
isomorphism `O(T_J) ≅ O(S)` compatible with restriction from `O(J)`
(`coordinateMap_eq_mapDomain_liuSigma`). -/
def liuSCharEquiv : L ≃* Multiplicative (ULift.{u} (Fin n) →₀ ℤ) :=
  let ψ := (exists_comp_liuSigma G U hred ϖ S hS).choose
  let ψ' := (exists_comp_coordinateMap G U hred ϖ S hS).choose
  have hψ := (exists_comp_liuSigma G U hred ϖ S hS).choose_spec
  have hψ' := (exists_comp_coordinateMap G U hred ϖ S hS).choose_spec
  have h1 : ψ'.comp ψ = BialgHom.id k _ := BialgHom.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := liuSigma_surjective G U hred ϖ y
    rw [BialgHom.comp_apply, hψ, hψ', BialgHom.id_apply]
  have h2 : ψ.comp ψ' = BialgHom.id k _ := BialgHom.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := S.surjective y
    rw [BialgHom.comp_apply, hψ', hψ, BialgHom.id_apply]
  MonoidHom.toMulEquiv (MonoidAlgebra.mapDomainBialgHomPreimage k ψ)
    (MonoidAlgebra.mapDomainBialgHomPreimage k ψ')
    (by rw [← MonoidAlgebra.mapDomainBialgHomPreimage_comp, h1,
      MonoidAlgebra.mapDomainBialgHomPreimage_id])
    (by rw [← MonoidAlgebra.mapDomainBialgHomPreimage_comp, h2,
      MonoidAlgebra.mapDomainBialgHomPreimage_id])

/-- **The coordinate map of `S` is restriction to `T_J` followed by `liuSCharEquiv`.** -/
theorem coordinateMap_eq_mapDomain_liuSigma :
    S.coordinateMap.hom = (MonoidAlgebra.mapDomainBialgHom k
      (liuSCharEquiv G U hred ϖ S hS).toMonoidHom).comp (liuSigma G U hred ϖ) := by
  refine BialgHom.ext fun x ↦ ?_
  rw [BialgHom.comp_apply]
  change _ = MonoidAlgebra.mapDomainBialgHom k (MonoidAlgebra.mapDomainBialgHomPreimage k
    (exists_comp_liuSigma G U hred ϖ S hS).choose) _
  rw [MonoidAlgebra.mapDomainBialgHom_mapDomainBialgHomPreimage,
    (exists_comp_liuSigma G U hred ϖ S hS).choose_spec]

/-- The roots of `(J, S)` are the images of the weights of `T_J` on `Lie J`. -/
theorem nontrivialAdjointWeights_coordinateMap_eq_image :
    nontrivialAdjointWeights S.coordinateMap.hom =
      liuSCharEquiv G U hred ϖ S hS '' nontrivialAdjointWeights (liuSigma G U hred ϖ) := by
  rw [coordinateMap_eq_mapDomain_liuSigma G U hred ϖ S hS]
  exact Functoriality.nontrivialAdjointWeights_mapDomain (e := (liuSCharEquiv G U hred ϖ S hS).toMonoidHom)
    _ (liuSCharEquiv G U hred ϖ S hS).injective

/-- **`#Φ(T_J, Lie J) = #Φ(G, T_G)`**, by dimension: `dim J = (r + m) + #Φ(J, S)` and
`dim J = dim G + m = r + #Φ(G, T_G) + m`. -/
theorem ncard_nontrivialAdjointWeights_liuSigma
    (hss : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred ϖ)))
    (S : SplitMaximalTorus k (liuJ G U hred ϖ) (r + m))
    (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m) (liuGraph G U hred ϖ) U) :
    (nontrivialAdjointWeights (liuSigma G U hred ϖ)).ncard =
      (nontrivialAdjointWeights U.coordinateMap.hom).ncard := by
  have : Algebra.FiniteType k (productAlgebra G (liuTorus (k := k) m)) :=
    FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k _
  have hJdim := Functoriality.ringKrullDim_eq_add_ncard_nontrivialAdjointWeights hJ S
  have hGdim := Functoriality.ringKrullDim_eq_add_ncard_nontrivialAdjointWeights hred U
  have hiso := (centralEnlargement_isCentralIsogeny G (liuTorus m) (liuGraph G U hred ϖ)
    hss).isIsogeny.ringKrullDim_eq
  have hprod : ringKrullDim (productAlgebra G (liuTorus (k := k) m)) =
      ringKrullDim G + ringKrullDim (liuTorus (k := k) m) :=
    TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType (k := k) G _
  have hT : ringKrullDim (liuTorus (k := k) m) = m := splitTorusCoordinate_krullDim m
  rw [nontrivialAdjointWeights_coordinateMap_eq_image G U hred ϖ S hS,
    Set.ncard_image_of_injective _ (liuSCharEquiv G U hred ϖ S hS).injective] at hJdim
  rw [hiso, hGdim, hT, hJdim] at hprod
  have h : ((r + m + (nontrivialAdjointWeights (liuSigma G U hred ϖ)).ncard : ℕ) : WithBot ℕ∞) =
      ((r + (nontrivialAdjointWeights U.coordinateMap.hom).ncard + m : ℕ) : WithBot ℕ∞) := by
    push_cast
    exact hprod
  have h' : r + m + (nontrivialAdjointWeights (liuSigma G U hred ϖ)).ncard =
      r + (nontrivialAdjointWeights U.coordinateMap.hom).ncard + m := by exact_mod_cast h
  omega

/-- **Liu v3, Lemma 11.1(1), p. 147: the weights of `T_J` on `Lie J` are exactly the `(α, 0)`, `α` a
root of `(G, T_G)`**, in every characteristic (`G` semisimple, `J` reductive with the split maximal
torus `S` cut out by `T_J`). -/
theorem nontrivialAdjointWeights_liuSigma
    (hss : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred ϖ)))
    (S : SplitMaximalTorus k (liuJ G U hred ϖ) (r + m))
    (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m) (liuGraph G U hred ϖ) U) :
    nontrivialAdjointWeights (liuSigma G U hred ϖ) =
      {l : L | l.1.2 = 1 ∧ l.1.1 ∈ nontrivialAdjointWeights U.coordinateMap.hom} := by
  set A := {l : L | l.1.2 = 1 ∧ l.1.1 ∈ nontrivialAdjointWeights U.coordinateMap.hom}
  have hA : A ⊆ nontrivialAdjointWeights (liuSigma G U hred ϖ) := by
    rintro l ⟨h2, h1⟩
    obtain ⟨l', hl', he⟩ := exists_mem_nontrivialAdjointWeights_liuSigma G U hred ϖ hss h1
    have : l' = l := Subtype.ext (he.trans (Prod.ext rfl h2.symm))
    exact this ▸ hl'
  have himage : (fun l : L ↦ l.1.1) '' A = nontrivialAdjointWeights U.coordinateMap.hom := by
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun l hl ↦ hl.2) fun α hα ↦ ?_
    obtain ⟨l, -, he⟩ := exists_mem_nontrivialAdjointWeights_liuSigma G U hred ϖ hss hα
    exact ⟨l, ⟨congrArg Prod.snd he, (congrArg Prod.fst he).symm ▸ hα⟩, congrArg Prod.fst he⟩
  have hinj : Set.InjOn (fun l : L ↦ l.1.1) A := fun l hl l' hl' h ↦
    Subtype.ext (Prod.ext h (hl.1.trans hl'.1.symm))
  have hcard : A.ncard = (nontrivialAdjointWeights U.coordinateMap.hom).ncard := by
    rw [← himage, hinj.ncard_image]
  exact (Set.eq_of_subset_of_ncard_le hA
    (by rw [ncard_nontrivialAdjointWeights_liuSigma G U hred ϖ hss hJ S hS, hcard])
    (finite_nontrivialAdjointWeights _)).symm

end
end LiuV3

#print axioms LiuV3.liuSigma_eq_zero_iff
#print axioms LiuV3.liuSCharEquiv
#print axioms LiuV3.coordinateMap_eq_mapDomain_liuSigma
#print axioms LiuV3.nontrivialAdjointWeights_coordinateMap_eq_image
#print axioms LiuV3.ncard_nontrivialAdjointWeights_liuSigma
#print axioms LiuV3.nontrivialAdjointWeights_liuSigma
