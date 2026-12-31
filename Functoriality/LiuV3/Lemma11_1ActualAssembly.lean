/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1ActualCocharacters

/-! # Liu v3, Lemma 11.1(1)–(3), pp. 146–148, for the actual group `J`

> **Lemma 11.1.** Let `G` be a split, simple, simply connected group with a pinning and maximal
> torus `T_G` [...]. If `Z(G) ≠ 1`, let `m` be a [...] set of simple roots such that the
> restrictions of the fundamental weights `ϖ_i`, `i ∈ m`, generate `X^*(Z(G))` [...], and let
> `J := (G × G_m^m)/Z(G)`, `z ∈ Z(G)` embedded as `(z, (ϖ_i(z)⁻¹)_{i∈m})`. If `Z(G) = 1`, let
> `m := ∅` and `J := G`. [...] Then (1), (2), (3).

**Hypotheses, compared with the paper.**
* `G` split, simple, simply connected, pinned: `hred` (`G` reductive), a split maximal torus `U`,
  and `e : PinnedSimplyConnectedOfType U hred t ht` (root datum of `(G, T_G)` ≅ the pinned simply
  connected root datum of the Dynkin type `t`). Semisimplicity is *derived*
  (`semisimple_of_rootDatumEquiv`).
* `m`: nodes `ν : Fin m → Fin t.rank` (injective in the paper; injectivity is never used), with
  the paper's generation hypothesis `hgen : LiuGenerates G U (selectedWeights e ν)` (the
  restrictions of the `ϖ_{ν i}` generate `X^*(Z(G)) = X^*(T_G)/Q`); it is equivalent to
  `Q ⊔ ⟨ϖ_{ν i}⟩ = X^*(T_G)` in the coordinates of type `t` (`liuGenerates_iff`). The case
  `Z(G) = 1` is `m = 0`, where `hgen` says `Q = X^*(T_G)` and `J = G × G_m^0 = G`.
* Not in this file: `Δ` (with `Δ`-stability of `m` and the `Δ`-equivariance clauses of (2) and
  (3)), which is in `Lemma11_1DeltaLattice.lean`, `Lemma11_1DeltaActual.lean`,
  `Lemma11_1DeltaTorusS.lean` (root-datum and torus level; `lemma11_1_delta` in
  `Lemma11_1Main.lean`); the root groups of the pinning (unused in (1)–(3)).

**Conclusions** (`Lemma11_1Actual`). `X^*(T_J)` is the group of group-like elements of `O(T_J)`,
`T_J` the image of `T_G × G_m^m` (a split maximal torus of `J`), and `X_*(T_J)` its dual.
Caveats: `X^*(S)` is defined as `X^*(T_J)/⟨χ_j⟩`, and "`S ≅` maximal torus of `G_ad`" is the
statement `Q ≅ X^*(S)` (see `Lemma11_1Actual.lean`). -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)

local notation "XJ" => Additive (LiuTorusCharacters G U hred (selectedWeights e ν))

/-- The conclusions (1)–(3) of Liu v3, Lemma 11.1, pp. 146–147, for the actual `J`, without `Δ`. -/
structure Lemma11_1Actual : Prop where
  /-- (1): `J` split reductive with derived group `G`, center `G_m^m`, `Z(G) ↪ G_m^m` given by
  `z ↦ (ϖ_i(z))_i`; `T_J` a split maximal torus of rank `r + m`. -/
  part1 : Lemma11_1Part1 G U hred (selectedWeights e ν)
  /-- (1): every coroot of `G`, pushed into `X_*(T_J)`, is primitive (identification with the
  coroots of the actual root datum of `J` and their primitivity: `isPrimitive_coroot_liuJ`,
  `Lemma11_1RootsJCorootActual.lean`, field `corootsJ` of `Lemma11_1Main.lean`). -/
  coroot_primitive : ∀ α, IsPrimitive (liuCocharOfG G U hred (selectedWeights e ν)
    ((Functoriality.SplitMaximalTorus.rootDatum hred U).coroot α))
  /-- The `ϖ_j` (`selectedWeights`) are the fundamental weights of the actual `G`:
  `⟨ϖ_j, α_i^∨⟩ = δ_{i, ν j}` for the simple coroots of the actual root datum of `(G, T_G)`. -/
  pairing_selectedWeights : ∀ i j, (Functoriality.SplitMaximalTorus.rootDatum hred U).coroot'
    (actualSimpleIndex e i) (selectedWeights e ν j) = if i = ν j then 1 else 0
  /-- (2): `liuCharacterBasis e ν` is a basis of `X^*(T_J)` whose vectors `inl i` are the simple
  roots `α_i` (pullback to `T_G × G_m^m` equal to `(α_i, 0)`) ... -/
  basis_inl : ∀ i, liuTJPullback G U hred _ (liuCharacterBasis e ν (.inl i)).toMul.val =
    prodCharacter (actualSimpleRoot e i) 0
  /-- (2): ... and whose vectors `inr j` are `χ_j = (ϖ_j − n_j α_j, ε_j)`, `n_j = ⌈⟨ϖ_j, ϱ^∨⟩⌉`
  (`ceilRho_eq_ceil_actual`). Pullbacks determine characters (`liuTJPullback_injective`). -/
  basis_inr : ∀ j, liuTJPullback G U hred _ (liuCharacterBasis e ν (.inr j)).toMul.val =
    prodCharacter (selectedWeights e ν j - ceilRho t ht ν j • actualSimpleRoot e (ν j))
      (Finsupp.single (ULift.up j) 1)
  /-- (2): `T_J = S × G_m^m`: restriction to `S` and to the centre `G_m^m` is an isomorphism
  `X^*(T_J) ≃ X^*(S) × ℤ^m`. -/
  splitting : Function.Bijective fun a : XJ ↦
    ((a : XJ ⧸ liuChiSpan e ν), liuCoordEquiv m (liuCharacterWeights G U hred _ a).2)
  /-- (2): the simple roots form a basis of `X^*(S)`. -/
  basis_S : ∃ b : Module.Basis (Fin t.rank) ℤ (XJ ⧸ liuChiSpan e ν),
    ∀ i, b i = ((liuCharacterBasis e ν (.inl i) : XJ) : XJ ⧸ liuChiSpan e ν)
  /-- (2): `S` maps isomorphically to the maximal torus of `G_ad`: `Q ≅ X^*(S)`, `q ↦ [(q, 0)]`. -/
  adjoint : Function.Bijective fun q : actualRootLattice U ↦
    ((liuRootCharacter e ν q : XJ) : XJ ⧸ liuChiSpan e ν)
  /-- (3): there is a unique cocharacter `κ` of `S` with `⟨α_i, κ⟩ = 1` for all simple roots. -/
  kappa_existsUnique : ∃! c : Module.Dual ℤ XJ, (∀ i, c (liuCharacterBasis e ν (.inl i)) = 1) ∧
    ∀ j, c (liuCharacterBasis e ν (.inr j)) = 0
  /-- (3): `κ := liuKappa e ν` is that cocharacter. -/
  kappa_spec : (∀ i, liuKappa e ν (liuCharacterBasis e ν (.inl i)) = 1) ∧
    ∀ j, liuKappa e ν (liuCharacterBasis e ν (.inr j)) = 0
  /-- (3): `2κ = 2ϱ^∨ + ζ`. -/
  two_smul_kappa : (2 : ℤ) • liuKappa e ν = liuCocharOfG G U hred _ (actualTwoRhoCheck e) +
    liuCocharOfCenter G U hred _ (zeta t ht ν)
  /-- (3): `κ = ϱ^∨` iff `ϱ^∨ ∈ X_*(T_G)` (as `2κ = 2ϱ^∨ ↔ 2ϱ^∨ ∈ 2 X_*(T_G)`). -/
  kappa_eq_iff : (2 : ℤ) • liuKappa e ν = liuCocharOfG G U hred _ (actualTwoRhoCheck e) ↔
    ∃ y : ULift.{u} (Fin r) → ℤ, (2 : ℤ) • y = actualTwoRhoCheck e

/-- **Liu v3, Lemma 11.1(1)–(3), pp. 146–148**, for the actual group `J = (G × G_m^m)/Z(G)`, `G`
split simple simply connected pinned of type `t`, and `m` satisfying the generation hypothesis
`hgen` (without `Δ`). Every characteristic. -/
theorem lemma11_1_actual (hgen : LiuGenerates G U (selectedWeights e ν)) :
    Lemma11_1Actual e ν :=
  have hm := sup_eq_top_of_liuGenerates e hgen
  { part1 := lemma11_1_part1_of_semisimple U (semisimple_of_rootDatumEquiv e) hgen
    coroot_primitive := isPrimitive_liuCocharOfG_coroot e ν hm
    pairing_selectedWeights := pairing_selectedWeights e ν
    basis_inl := fun i ↦ by rw [liuCharacterWeights_spec, liuCharacterWeights_basis_inl]
    basis_inr := fun j ↦ by rw [liuCharacterWeights_spec, liuCharacterWeights_basis_inr]
    splitting := by
      convert (liuRestrictionEquiv e ν).bijective using 1
      funext a
      exact (liuRestrictionEquiv_apply e ν a).symm
    basis_S := ⟨liuCharacterBasisS e ν, liuCharacterBasisS_apply e ν⟩
    adjoint := bijective_liuAdjointMap e ν
    kappa_existsUnique := existsUnique_liuKappa e ν
    kappa_spec := liuKappa_spec e ν
    two_smul_kappa := two_smul_liuKappa e ν
    kappa_eq_iff := two_smul_liuKappa_eq_iff e ν hm }

/-- Lemma 11.1(1)–(3) for `G` of type `D_4` and `m` the three outer nodes (`n_i = 3`,
`ceilRho_D4`; `κ = ϱ^∨`, `rhoCheck_mem`). -/
theorem lemma11_1_actual_D4 {ht : (DynkinType.D 4).Valid}
    (e : PinnedSimplyConnectedOfType U hred _ ht) : Lemma11_1Actual e outerD4 :=
  lemma11_1_actual e _ (liuGenerates_D4 e)

/-- Lemma 11.1(1)–(3) for `G` of type `E_6` and `m` the two end nodes (`n_i = 8`, `ceilRho_E6`). -/
theorem lemma11_1_actual_E6 {ht : DynkinType.E6.Valid}
    (e : PinnedSimplyConnectedOfType U hred _ ht) : Lemma11_1Actual e endsE6 :=
  lemma11_1_actual e _ (liuGenerates_E6 e)

/-- Lemma 11.1(1)–(3) for `G` of type `E_7` and `m` the minuscule node (`n_i = 14`, `ceilRho_E7`;
`ζ = 1`, `zeta_E7`). -/
theorem lemma11_1_actual_E7 {ht : DynkinType.E7.Valid}
    (e : PinnedSimplyConnectedOfType U hred _ ht) : Lemma11_1Actual e minusculeE7 :=
  lemma11_1_actual e _ (liuGenerates_E7 e)

end
end LiuV3

#print axioms LiuV3.lemma11_1_actual
#print axioms LiuV3.lemma11_1_actual_D4
#print axioms LiuV3.lemma11_1_actual_E6
#print axioms LiuV3.lemma11_1_actual_E7
