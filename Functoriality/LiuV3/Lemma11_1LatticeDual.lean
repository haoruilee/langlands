/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1Lattice

/-!
# Liu v3, Lemma 11.1(4), p. 147-148: the dual side, at the level of lattices

For a torus, `X*(T̂) = X_*(T)`. So the map `T_Ĵ → T_Ĝ` of dual tori has the character map
`ι : X_*(T_G) → X_*(T_J)` (`cocharOfG`), and its kernel `A` has `X*(A) = coker ι`. This file
proves, in the lattice model of `Functoriality.LiuV3.Lemma11_1Lattice`:

* the lattice input for "the derived group of `Ĵ` is simply connected": the simple roots
  `(α_i, 0)` of `J` (the simple coroots of `Ĵ`) are part of a basis of `X*(T_J) = X_*(T_Ĵ)`. This is
  `characterBasis` / `coe_characterBasis_inl`; the conclusion about `Ĵ_der` is not formalized;
* `ι` is injective (`cocharOfG_injective`);
* if the `ϖ_{ν k}` generate `X*(Z(G))` (hypothesis `hm`), then `coker ι ≃ Hom(X*(J/G), ℤ) =
  X_*(J/G)` (`cokerEquiv`), where `X*(J/G) = ker(X*(T_J) → X*(T_G))` (`quotientCharacters`);
* `X*(J/G)` has rank `#m` (`finrank_quotientCharacters`), and `coker ι` is free of rank `#m`
  (`free_coker`, `finrank_coker`).

Not formalized here: that `coker ι` torsion-free implies `T_Ĵ → T_Ĝ` surjective with torus kernel,
the identification of the dual groups themselves, and centrality of `A` (the roots of `Ĵ`, i.e. the
coroots `cocharOfG (Pi.single j 1)` of `G`, lie in the image of `ι` by definition).
-/

set_option linter.unusedSectionVars false

namespace LiuV3.Lemma11_1Lattice

open TauCeti Matrix

variable (t : DynkinType) (ht : t.Valid) {κ : Type*} [Fintype κ] [DecidableEq κ] (ν : κ → Fin t.rank)

/-- `ι : X_*(T_G) → X_*(T_J)` is injective. -/
theorem cocharOfG_injective : Function.Injective (cocharOfG t ht ν) := by
  intro l l' h
  have : t.cartanMatrix *ᵥ (l - l') = 0 := funext fun i ↦ by
    have := LinearMap.congr_fun h (characterBasis t ht ν (.inl i))
    simp only [cocharOfG_apply, coe_characterBasis_inl, simpleRoot_eq] at this
    simp [mulVec, this]
  exact sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (DynkinType.isFiniteType_cartanMatrix t).det_ne_zero this)

/-- `X*(J/G) = X*(T_J/T_G)`: the characters of `T_J` that are trivial on `T_G`. -/
noncomputable def quotientCharacters : AddSubgroup (characterLattice t ht ν) :=
  ((AddMonoidHom.fst _ _).comp (characterLattice t ht ν).subtype).ker

/-- Restriction `X_*(T_J) → X_*(J/G) = Hom(X*(J/G), ℤ)`. -/
noncomputable def restrictQuotient :
    Module.Dual ℤ (characterLattice t ht ν) →ₗ[ℤ] Module.Dual ℤ (quotientCharacters t ht ν) :=
  ((quotientCharacters t ht ν).subtype.toIntLinearMap).dualMap

variable {t ht ν}

/-- A section of `X*(T_J) → X*(T_G)`, which is surjective under `hm`. -/
private theorem exists_section (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    ∃ s : (Fin t.rank → ℤ) →+ characterLattice t ht ν,
      ∀ μ, (s μ : (Fin t.rank → ℤ) × (κ → ℤ)).1 = μ := by
  have hy : ∀ j, ∃ y : characterLattice t ht ν,
      (y : (Fin t.rank → ℤ) × (κ → ℤ)).1 = Pi.single j 1 := fun j ↦ by
    obtain ⟨q, hq, w, ⟨e, rfl⟩, h⟩ :=
      AddSubgroup.mem_sup.1 (hm ▸ AddSubgroup.mem_top (Pi.single j 1 : Fin t.rank → ℤ))
    exact ⟨⟨(Pi.single j 1, e), by
      show (Pi.single j 1 : Fin t.rank → ℤ) - weightMap t ν e ∈ rootLattice t ht
      rwa [← h, add_sub_cancel_right]⟩, rfl⟩
  choose y hy using hy
  refine ⟨(Fintype.linearCombination ℤ fun j ↦ y j).toAddMonoidHom, fun μ ↦ ?_⟩
  simp only [LinearMap.toAddMonoidHom_coe, Fintype.linearCombination_apply,
    AddSubmonoidClass.coe_finsetSum, Prod.fst_sum]
  funext l
  simp [Finset.sum_apply, hy, Pi.single_apply]

/-- Projection `X*(T_J) → X*(J/G)`, `x ↦ x - s(x|_{T_G})`, for a section `s`. -/
private noncomputable def proj (s : (Fin t.rank → ℤ) →+ characterLattice t ht ν)
    (hs : ∀ μ, (s μ : (Fin t.rank → ℤ) × (κ → ℤ)).1 = μ) :
    characterLattice t ht ν →+ quotientCharacters t ht ν :=
  (AddMonoidHom.id _ - s.comp ((AddMonoidHom.fst _ _).comp (characterLattice t ht ν).subtype)).codRestrict
    _ fun x ↦ by
      change ((x - s (x : (Fin t.rank → ℤ) × (κ → ℤ)).1 : characterLattice t ht ν) :
        (Fin t.rank → ℤ) × (κ → ℤ)).1 = 0
      simp [hs]

private theorem coe_proj (s : (Fin t.rank → ℤ) →+ characterLattice t ht ν)
    (hs : ∀ μ, (s μ : (Fin t.rank → ℤ) × (κ → ℤ)).1 = μ) (x : characterLattice t ht ν) :
    (proj s hs x : characterLattice t ht ν) = x - s (x : (Fin t.rank → ℤ) × (κ → ℤ)).1 :=
  rfl

theorem mem_quotientCharacters {x : characterLattice t ht ν} :
    x ∈ quotientCharacters t ht ν ↔ (x : (Fin t.rank → ℤ) × (κ → ℤ)).1 = 0 :=
  Iff.rfl

/-- **Exactness in the middle**: `ker(X_*(T_J) → X_*(J/G)) = ι(X_*(T_G))`. -/
theorem ker_restrictQuotient (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    LinearMap.ker (restrictQuotient t ht ν) = LinearMap.range (cocharOfG t ht ν) := by
  obtain ⟨s, hs⟩ := exists_section hm
  ext ψ
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    refine ⟨fun j ↦ ψ (s (Pi.single j 1)), LinearMap.ext fun x ↦ ?_⟩
    have h0 : ψ (proj s hs x) = 0 := LinearMap.congr_fun h (proj s hs x)
    rw [coe_proj, map_sub, sub_eq_zero] at h0
    change cocharOfG t ht ν _ x = _
    rw [h0, cocharOfG_apply, ← Finset.univ_sum_single (x : (Fin t.rank → ℤ) × (κ → ℤ)).1]
    simp only [map_sum, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (Pi.single j ((x : (Fin t.rank → ℤ) × (κ → ℤ)).1 j) : Fin t.rank → ℤ) =
      ((x : (Fin t.rank → ℤ) × (κ → ℤ)).1 j) • Pi.single j 1 by ext; simp [Pi.single_apply],
      map_zsmul, map_zsmul, smul_eq_mul]
    simp [Pi.single_apply]
  · rintro ⟨l, rfl⟩
    ext ⟨x, hx⟩
    simp [restrictQuotient, (mem_quotientCharacters).1 hx]

/-- **Surjectivity on the right**: every cocharacter of `J/G` lifts to `T_J`. -/
theorem restrictQuotient_surjective (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    Function.Surjective (restrictQuotient t ht ν) := by
  obtain ⟨s, hs⟩ := exists_section hm
  intro φ
  refine ⟨φ ∘ₗ (proj s hs).toIntLinearMap, LinearMap.ext fun ⟨x, hx⟩ ↦ ?_⟩
  change φ (proj s hs x) = φ ⟨x, hx⟩
  congr 1
  apply Subtype.ext
  rw [coe_proj, (mem_quotientCharacters).1 hx, map_zero, sub_zero]

/-- Lattice model only. **Liu v3, Lemma 11.1(4), p. 148: `X*(A) = X_*(J/G)`.** The character group
`X*(A) = coker(X_*(T_G) → X_*(T_J))` of the kernel `A` of `T_Ĵ → T_Ĝ` is isomorphic to
`X_*(J/G) = Hom(X*(J/G), ℤ)`, by restriction. -/
noncomputable def cokerEquiv (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    (Module.Dual ℤ (characterLattice t ht ν) ⧸ LinearMap.range (cocharOfG t ht ν)) ≃ₗ[ℤ]
      Module.Dual ℤ (quotientCharacters t ht ν) :=
  (Submodule.quotEquivOfEq _ _ (ker_restrictQuotient hm).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (restrictQuotient_surjective hm))

variable (t ht ν)

/-- `det(A) • X*(T_G) ⊆ Q`: the root lattice has finite index. -/
theorem det_smul_mem_rootLattice (μ : Fin t.rank → ℤ) :
    t.cartanMatrix.det • μ ∈ rootLattice t ht := by
  have : t.cartanMatrix.det • μ = (μ ᵥ* t.cartanMatrix.adjugate) ᵥ* t.cartanMatrix := by
    rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
  rw [this, vecMul_eq_sum]
  exact AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.zsmul_mem _
    (simpleRoot_eq t ht i ▸ simpleRoot_mem t ht i) _

/-- `X*(J/G) ≃ {e ∈ ℤ^m | ∑ e_k ϖ_{ν k} ∈ Q}`, by the second coordinate. -/
noncomputable def quotientCharactersEquiv :
    quotientCharacters t ht ν ≃+ ((rootLattice t ht).comap (weightMap t ν)) where
  toFun x := ⟨((x : characterLattice t ht ν) : (Fin t.rank → ℤ) × (κ → ℤ)).2, by
    have h1 : ((x : characterLattice t ht ν) : (Fin t.rank → ℤ) × (κ → ℤ)).1 -
        weightMap t ν ((x : characterLattice t ht ν) : (Fin t.rank → ℤ) × (κ → ℤ)).2 ∈
          rootLattice t ht := ((x : characterLattice t ht ν)).2
    have h2 : (((x : characterLattice t ht ν) : (Fin t.rank → ℤ) × (κ → ℤ))).1 = 0 := x.2
    rw [h2, zero_sub] at h1
    exact (rootLattice t ht).neg_mem_iff.1 h1⟩
  invFun e := ⟨⟨(0, e), by
    show (0 : Fin t.rank → ℤ) - weightMap t ν e ∈ rootLattice t ht
    rw [zero_sub]
    exact (rootLattice t ht).neg_mem e.2⟩, rfl⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext (x.2 : _).symm rfl
  right_inv e := rfl
  map_add' _ _ := rfl

/-- Lattice model only. **Liu v3, Lemma 11.1(4), p. 148: `dim A = #m`.** The lattice `X*(J/G)` has rank `#m`; hence so
does its dual `X_*(J/G) ≃ X*(A)` (`finrank_dual_quotientCharacters`). -/
theorem finrank_quotientCharacters :
    Module.finrank ℤ (quotientCharacters t ht ν) = Fintype.card κ := by
  set K' := ((rootLattice t ht).comap (weightMap t ν)).toIntSubmodule
  have e : quotientCharacters t ht ν ≃ₗ[ℤ] K' := (quotientCharactersEquiv t ht ν).toIntLinearEquiv
  rw [e.finrank_eq]
  apply le_antisymm
  · exact (Submodule.finrank_le K').trans (by simp)
  · have hdet := (DynkinType.isFiniteType_cartanMatrix t).det_ne_zero
    let v : κ → K' := fun k ↦ ⟨t.cartanMatrix.det • Pi.single k 1, by
      change weightMap t ν _ ∈ rootLattice t ht
      rw [map_zsmul]
      exact det_smul_mem_rootLattice t ht _⟩
    have hv : LinearIndependent ℤ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have := congrArg (fun x : K' ↦ (x : κ → ℤ) k) hg
      simp [v, Finset.sum_apply, Pi.single_apply] at this
      exact this.resolve_right hdet
    exact hv.fintype_card_le_finrank

/-- `X*(J/G)` as a `ℤ`-submodule of `ℤ^m`. -/
private noncomputable def quotientCharactersLinearEquiv :
    quotientCharacters t ht ν ≃ₗ[ℤ] ((rootLattice t ht).comap (weightMap t ν)).toIntSubmodule :=
  (quotientCharactersEquiv t ht ν).toIntLinearEquiv

instance : Module.Free ℤ (quotientCharacters t ht ν) :=
  Module.Free.of_equiv (quotientCharactersLinearEquiv t ht ν).symm

instance : Module.Finite ℤ (quotientCharacters t ht ν) :=
  Module.Finite.equiv (quotientCharactersLinearEquiv t ht ν).symm

theorem finrank_dual_quotientCharacters :
    Module.finrank ℤ (Module.Dual ℤ (quotientCharacters t ht ν)) = Fintype.card κ := by
  rw [← finrank_quotientCharacters t ht ν]
  let b := Module.Free.chooseBasis ℤ (quotientCharacters t ht ν)
  rw [Module.finrank_eq_card_basis b.dualBasis, Module.finrank_eq_card_basis b]

/-- Lattice model only. `X*(A) = coker ι` is free (so `A` is a torus), Liu v3, Lemma 11.1(4). -/
theorem free_coker (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    Module.Free ℤ (Module.Dual ℤ (characterLattice t ht ν) ⧸ LinearMap.range (cocharOfG t ht ν)) :=
  Module.Free.of_equiv (cokerEquiv hm).symm

/-- Lattice model only. `rank X*(A) = rank coker ι = #m`, i.e. `dim A = #m`, Liu v3,
Lemma 11.1(4), p. 148. -/
theorem finrank_coker (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    Module.finrank ℤ (Module.Dual ℤ (characterLattice t ht ν) ⧸ LinearMap.range (cocharOfG t ht ν)) =
      Fintype.card κ := by
  rw [(cokerEquiv hm).finrank_eq, finrank_dual_quotientCharacters]

end LiuV3.Lemma11_1Lattice

#print axioms LiuV3.Lemma11_1Lattice.cocharOfG_injective
#print axioms LiuV3.Lemma11_1Lattice.ker_restrictQuotient
#print axioms LiuV3.Lemma11_1Lattice.restrictQuotient_surjective
#print axioms LiuV3.Lemma11_1Lattice.cokerEquiv
#print axioms LiuV3.Lemma11_1Lattice.finrank_quotientCharacters
#print axioms LiuV3.Lemma11_1Lattice.finrank_dual_quotientCharacters
#print axioms LiuV3.Lemma11_1Lattice.free_coker
#print axioms LiuV3.Lemma11_1Lattice.finrank_coker
