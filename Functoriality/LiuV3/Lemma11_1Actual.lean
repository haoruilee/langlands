/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1BridgeCharacters

/-! # Liu v3, Lemma 11.1(2), p. 147, on the actual torus `T_J`

> (2) For any `i ∈ m`, let `n_i := ⌈⟨ϖ_i, ϱ^∨⟩⌉`. The simple roots and the characters
> `(ϖ_i − n_i α_i, ε_i)`, `i ∈ m`, form a basis of `X^*(T_J)` [...]. Let `S := ⋂ ker(ϖ_i − n_i α_i, ε_i)`.
> Then `T_J = S × G_m^m` [...], the simple roots identify `S` with a product of copies of `G_m`,
> one for each simple root, and `S` maps isomorphically to the maximal torus of `G_ad`.

Here `X^*(T_J) = GroupLike k O(T_J)` for the actual torus `T_J ⊂ J` (`LiuTorusCharacters`), and
`G` is of type `t` via `e` (`PinnedSimplyConnectedOfType`). A character of `T_J` is described by
its pullback to `T_G × G_m^m` (`liuTJPullback`, injective): the *weights* `(x, w)` of `a` are
given by `liuTJPullback a = prodCharacter x w` (`liuCharacterWeights`).

* `exists_basis_liuTorusCharacters`: the basis of the simple roots and of the `χ_j`.
* `liuRestrictionEquiv`: `X^*(T_J) ≃ X^*(S) × ℤ^m`, the second factor being restriction to the
  centre `G_m^m` (the `ℤ^m`-weight).
* `liuCharacterBasisS`: the simple roots form a basis of `X^*(S)`;
  `bijective_liuAdjointMap`: the actual root lattice `Q` of `G` maps isomorphically onto `X^*(S)`.

**Caveats.** `S` is not constructed as a group scheme: following the lattice model, `X^*(S)` is
*defined* as `X^*(T_J)/⟨χ_j⟩` (`liuChiSpan`), which is the character group of `⋂ ker χ_j` by the
duality between diagonalizable groups and their character groups (not formalized here). Likewise
"`S ≅` the maximal torus of `G_ad`" is stated as `Q ≅ X^*(S)`, `Q` being the character group of the
maximal torus of `G_ad`; the adjoint group itself does not appear. Both are done as group schemes in
`Lemma11_1TorusSAssembly.lean`; `Δ` is in `Lemma11_1Delta*.lean`. -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}

variable (G U hred) in
/-- The weights `(x, w) ∈ X^*(T_G) × ℤ^m` of a character of `T_J`, i.e. of its pullback to
`T_G × G_m^m` (`liuCharacterWeights_spec`). -/
def liuCharacterWeights (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)) :
    Additive (LiuTorusCharacters G U hred ϖ) →+ (ULift.{u} (Fin r) →₀ ℤ) × (ULift.{u} (Fin m) →₀ ℤ) :=
  (AddMonoidHom.mk' (fun p : Additive (Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ×
      Multiplicative (ULift.{u} (Fin m) →₀ ℤ)) ↦ (p.toMul.1.toAdd, p.toMul.2.toAdd))
      fun _ _ ↦ rfl).comp
    ((ActualEnlargementCharacters U (liuWeights ϖ)).subtype.comp
      (liuTorusCharactersEquiv G U hred ϖ).toMonoidHom).toAdditive

theorem liuCharacterWeights_spec (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ))
    (a : Additive (LiuTorusCharacters G U hred ϖ)) :
    liuTJPullback G U hred ϖ a.toMul.val =
      prodCharacter (liuCharacterWeights G U hred ϖ a).1 (liuCharacterWeights G U hred ϖ a).2 :=
  pullback_liuTorusCharactersEquiv G U hred ϖ a.toMul

variable {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)

local notation "XJ" => Additive (LiuTorusCharacters G U hred (selectedWeights e ν))

/-- The simple root `α_i` of `G`, an actual character of `T_G`. -/
def actualSimpleRoot (i : Fin t.rank) : ULift.{u} (Fin r) →₀ ℤ :=
  e.weightEquiv.symm (simpleRoot t ht i)

/-- `α_i` is the root of the actual root datum of `G` indexed by the simple index `i`. -/
theorem actualSimpleRoot_eq (i : Fin t.rank) :
    actualSimpleRoot e i =
      (Functoriality.SplitMaximalTorus.rootDatum hred U).root (e.indexEquiv.symm (t.simpleIndex ht i)) := by
  rw [actualSimpleRoot, LinearEquiv.symm_apply_eq, RootPairing.Equiv.weightEquiv_apply,
    RootPairing.Hom.root_weightMap_apply, Equiv.apply_symm_apply, simpleRoot]

theorem liuCoordEquiv_symm_single (j : Fin m) :
    (liuCoordEquiv m).symm (Pi.single j 1) = Finsupp.single (ULift.up j) 1 := by
  rw [AddEquiv.symm_apply_eq]
  ext i
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- The weights of a character `a` are `(e⁻¹ μ, w)` for `liuCharacterEquiv e ν a = (μ, w)`. -/
theorem liuCharacterWeights_eq (a : XJ) :
    liuCharacterWeights G U hred _ a = (e.weightEquiv.symm (liuCharacterEquiv e ν a).1.1,
      (liuCoordEquiv m).symm (liuCharacterEquiv e ν a).1.2) := by
  simp [liuCharacterWeights, liuCharacterEquiv, actualEnlargementCharactersEquiv]

/-- The basis of `X^*(T_J)` of Lemma 11.1(2): the lattice-model `characterBasis` transported to
the actual character group. -/
def liuCharacterBasis : Module.Basis (Fin t.rank ⊕ Fin m) ℤ XJ :=
  (characterBasis t ht ν).map (liuCharacterEquiv e ν).symm.toIntLinearEquiv

@[simp] theorem liuCharacterEquiv_liuCharacterBasis (j : Fin t.rank ⊕ Fin m) :
    liuCharacterEquiv e ν (liuCharacterBasis e ν j) = characterBasis t ht ν j := by
  simp [liuCharacterBasis]

/-- The basis vector `inl i` is the simple root `α_i`: its weights are `(α_i, 0)`. -/
theorem liuCharacterWeights_basis_inl (i : Fin t.rank) :
    liuCharacterWeights G U hred _ (liuCharacterBasis e ν (.inl i)) = (actualSimpleRoot e i, 0) := by
  rw [liuCharacterWeights_eq, liuCharacterEquiv_liuCharacterBasis, coe_characterBasis_inl]
  simp [actualSimpleRoot]

/-- The basis vector `inr j` is `χ_j = (ϖ_j − n_j α_j, ε_j)`, `n_j = ⌈⟨ϖ_j, ϱ^∨⟩⌉`
(`ceilRho_eq_ceil`). -/
theorem liuCharacterWeights_basis_inr (j : Fin m) :
    liuCharacterWeights G U hred _ (liuCharacterBasis e ν (.inr j)) =
      (selectedWeights e ν j - ceilRho t ht ν j • actualSimpleRoot e (ν j),
        Finsupp.single (ULift.up j) 1) := by
  rw [liuCharacterWeights_eq, liuCharacterEquiv_liuCharacterBasis, coe_characterBasis_inr]
  simp only [chi, map_sub, map_zsmul, actualSimpleRoot, selectedWeights, liuCoordEquiv_symm_single]

/-- **Liu v3, Lemma 11.1(2), p. 147: the simple roots and the `χ_j = (ϖ_j − n_j α_j, ε_j)` form a
basis of `X^*(T_J)`**, for the actual torus `T_J ⊂ J`. Each basis vector is specified by its
pullback to `T_G × G_m^m`, which determines it (`liuTJPullback_injective`). -/
theorem exists_basis_liuTorusCharacters :
    ∃ b : Module.Basis (Fin t.rank ⊕ Fin m) ℤ XJ,
      (∀ i, liuTJPullback G U hred _ (b (.inl i)).toMul.val =
        prodCharacter (actualSimpleRoot e i) 0) ∧
      ∀ j, liuTJPullback G U hred _ (b (.inr j)).toMul.val =
        prodCharacter (selectedWeights e ν j - ceilRho t ht ν j • actualSimpleRoot e (ν j))
          (Finsupp.single (ULift.up j) 1) :=
  ⟨liuCharacterBasis e ν, fun i ↦ by
    rw [liuCharacterWeights_spec, liuCharacterWeights_basis_inl], fun j ↦ by
    rw [liuCharacterWeights_spec, liuCharacterWeights_basis_inr]⟩

/-! ### `T_J = S × G_m^m` and `S ≅ T_{G_ad}` -/

/-- `⟨χ_j⟩ ⊆ X^*(T_J)`; `X^*(S) := X^*(T_J)/⟨χ_j⟩` for `S = ⋂ ker χ_j` (see the caveat above). -/
def liuChiSpan : AddSubgroup XJ :=
  AddSubgroup.closure (Set.range fun j ↦ liuCharacterBasis e ν (.inr j))

theorem map_liuChiSpan :
    (liuChiSpan e ν).map (liuCharacterEquiv e ν : XJ →+ characterLattice t ht ν) =
      chiSpan t ht ν := by
  rw [liuChiSpan, AddMonoidHom.map_closure, ← Set.range_comp, chiSpan]
  congr 1
  ext x
  simp

/-- `X^*(S)` of the actual torus versus the lattice model. -/
def liuSCharacterEquiv : (XJ ⧸ liuChiSpan e ν) ≃+ (characterLattice t ht ν ⧸ chiSpan t ht ν) :=
  QuotientAddGroup.congr _ _ (liuCharacterEquiv e ν) (map_liuChiSpan e ν)

/-- **Liu v3, Lemma 11.1(2), p. 147: `T_J = S × G_m^m`**, at the level of characters: restriction
to `S` (the quotient map) and to the centre `G_m^m` (the `ℤ^m`-weight) is an isomorphism
`X^*(T_J) ≃ X^*(S) × ℤ^m` (`liuRestrictionEquiv_apply`). -/
def liuRestrictionEquiv : XJ ≃+ (XJ ⧸ liuChiSpan e ν) × (Fin m → ℤ) :=
  ((liuCharacterEquiv e ν).trans (restrictionEquiv t ht ν)).trans
    ((liuSCharacterEquiv e ν).symm.prodCongr (AddEquiv.refl _))

theorem liuRestrictionEquiv_apply (a : XJ) :
    liuRestrictionEquiv e ν a =
      ((a : XJ ⧸ liuChiSpan e ν), liuCoordEquiv m (liuCharacterWeights G U hred _ a).2) := by
  simp only [liuRestrictionEquiv, AddEquiv.trans_apply, restrictionEquiv_apply,
    AddEquiv.prodCongr_apply, AddEquiv.refl_apply, liuCharacterWeights_eq,
    AddEquiv.apply_symm_apply]
  refine Prod.ext ?_ rfl
  rw [AddEquiv.symm_apply_eq]
  exact (QuotientAddGroup.congr_mk _ _ _ _ a).symm

/-- **Liu v3, Lemma 11.1(2): the simple roots form a basis of `X^*(S)`**, i.e. they identify `S`
with a product of copies of `G_m`, one for each simple root. -/
def liuCharacterBasisS : Module.Basis (Fin t.rank) ℤ (XJ ⧸ liuChiSpan e ν) :=
  (characterBasisS t ht ν).map (liuSCharacterEquiv e ν).symm.toIntLinearEquiv

theorem liuCharacterBasisS_apply (i : Fin t.rank) :
    liuCharacterBasisS e ν i = ((liuCharacterBasis e ν (.inl i) : XJ) : XJ ⧸ liuChiSpan e ν) := by
  rw [liuCharacterBasisS, Module.Basis.map_apply, AddEquiv.coe_toIntLinearEquiv,
    AddEquiv.symm_apply_eq, characterBasisS_apply, liuSCharacterEquiv, QuotientAddGroup.congr_mk,
    liuCharacterEquiv_liuCharacterBasis]

/-- The character of `T_J` with weights `(q, 0)`, for `q` in the actual root lattice `Q` of `G`
(`Q` is trivial on `Z(G)`). -/
def liuRootCharacter (q : actualRootLattice U) : XJ :=
  Additive.ofMul ((liuTorusCharactersEquiv G U hred _).symm
    ⟨((q : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)), 1), by
      change actualGraphCharacterRestriction U _ _ = 1
      simp [actualGraphCharacterRestriction, (QuotientGroup.eq_one_iff _).2 q.2]⟩)

theorem liuCharacterWeights_liuRootCharacter (q : actualRootLattice U) :
    liuCharacterWeights G U hred _ (liuRootCharacter e ν q) =
      ((q : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)).toAdd, 0) := by
  simp [liuCharacterWeights, liuRootCharacter]

/-- **Liu v3, Lemma 11.1(2), p. 147: `S` maps isomorphically to the maximal torus of `G_ad`**, at
the level of characters: `X^*(T_{G_ad}) = Q → X^*(T_J) → X^*(S)`, `q ↦ [(q, 0)]`, is bijective,
for the actual root lattice `Q` of `G`. -/
theorem bijective_liuAdjointMap :
    Function.Bijective fun q : actualRootLattice U ↦
      ((liuRootCharacter e ν q : XJ) : XJ ⧸ liuChiSpan e ν) := by
  let eQ : actualRootLattice U ≃ rootLattice t ht :=
    { toFun q := ⟨e.weightEquiv (Multiplicative.toAdd (q : Multiplicative (ULift.{u} (Fin r) →₀ ℤ))),
        (mem_actualRootLattice_iff e _).1 q.2⟩
      invFun y := ⟨Multiplicative.ofAdd (e.weightEquiv.symm y),
        (mem_actualRootLattice_iff e _).2 (by simp)⟩
      left_inv q := by ext; simp
      right_inv y := by ext; simp }
  have h : (liuSCharacterEquiv e ν) ∘ (fun q : actualRootLattice U ↦
      ((liuRootCharacter e ν q : XJ) : XJ ⧸ liuChiSpan e ν)) = adjointEquiv t ht ν ∘ eQ := by
    funext q
    simp only [Function.comp_apply, liuSCharacterEquiv, QuotientAddGroup.congr_mk,
      adjointEquiv_apply]
    congr 1
    apply Subtype.ext
    have := liuCharacterWeights_eq e ν (liuRootCharacter e ν q)
    rw [liuCharacterWeights_liuRootCharacter, Prod.ext_iff] at this
    obtain ⟨h1, h2⟩ := this
    rw [eq_comm, LinearEquiv.symm_apply_eq] at h1
    rw [eq_comm, AddEquiv.symm_apply_eq, map_zero] at h2
    refine Prod.ext ?_ ?_
    · simp only at h1 ⊢
      exact h1
    · simpa using h2
  have hb : Function.Bijective (adjointEquiv t ht ν ∘ eQ) :=
    (adjointEquiv t ht ν).bijective.comp eQ.bijective
  rw [← h] at hb
  exact (Function.Bijective.of_comp_iff' (liuSCharacterEquiv e ν).bijective _).1 hb

end
end LiuV3

#print axioms LiuV3.liuCharacterWeights_spec
#print axioms LiuV3.actualSimpleRoot_eq
#print axioms LiuV3.liuCharacterWeights_basis_inl
#print axioms LiuV3.liuCharacterWeights_basis_inr
#print axioms LiuV3.exists_basis_liuTorusCharacters
#print axioms LiuV3.liuRestrictionEquiv_apply
#print axioms LiuV3.liuCharacterBasisS_apply
#print axioms LiuV3.bijective_liuAdjointMap
