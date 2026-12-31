/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1DualGroupSC
import Functoriality.LiuV3.Lemma11_1DualGroupKernelCentral

/-!
# Liu v3, Lemma 11.1(4), p. 147-148: assembly (GROUP level)

> (4) The dual group `Ĵ` has a simply connected derived group, and `Ĵ → Ĝ` is surjective. The kernel `A` of
> `Ĵ → Ĝ` is a central torus with character group `X_*(J/G)`, and `dim A = #m`.

`lemma11_1_part4` bundles all of (4) for the actual group `J = liuJ G U hred ϖ`, `ϖ = selectedWeights e ν`, from
the paper's hypotheses only: `G` split simple simply connected pinned of type `t` (`e`), and the `ϖ_i` generating
`X^*(Z(G))` (`hgen`). Notation as in `Lemma11_1DualGroupApplyDual.lean`: `liuAbsJ`, `liuAbsG` are the absolute root
data of `J` (split maximal torus `S` from Lemma 11.1(1)) and `G`, and `liuAbsHom` is `f : Ψ(J) → Ψ(G)`, so that a
pinned homomorphism `PinnedHom f Jd Gd` is the dual `Ĵ → Ĝ` of `G ⊂ J`.

The kernel `A` is the scheme-theoretic kernel (`kernelHopfIdeal`). "Central torus with character group `X_*(J/G)`"
is expressed as: `A` is central, and `1 → D(C) → Ĵ → Ĝ → 1` is exact, where `D(C)` is the split torus with
character group `C = X_*(S) ⧸ X_*(T_G)` (the cokernel of `f` on cocharacters), and `C ≃ Dual ℤ (ker ρ)` by the
pairing, where `ρ : X^*(S) → X^*(T_G)` is restriction (`liuRootRestriction`), so `ker ρ = X^*(S/T_G) = X^*(J/G)`
(`liuCokerEquiv`, `liuCokerEquiv_mk`); `C` is free of rank `#m`. `liuDualHom_weightMap` and
`toLinearMap_liuDualHom_coweightMap` state that `f` is the dual of `G ⊂ J`.

Hypotheses beyond the paper: `k : Type` (universe `0`, as upstream `DualGroup`).
-/

namespace LiuV3

open CategoryTheory TauCeti Lemma11_1Lattice Module Functoriality Functoriality.DualGroup

variable {k : Type} [Field k] {G : _root_.CommHopfAlgCat.{0} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid}


section Dual

variable (e : PinnedSimplyConnectedOfType U hred t ht) (ν : Fin m → Fin t.rank)
  (hJ : reductiveCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred (selectedWeights e ν))))
  (S : SplitMaximalTorus k (liuJ G U hred (selectedWeights e ν)) (r + m))
  (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m)
    (liuGraph G U hred (selectedWeights e ν)) U)

local notation "PJ" => Functoriality.SplitMaximalTorus.rootDatum hJ S
local notation "PG" => Functoriality.SplitMaximalTorus.rootDatum hred U
local notation "ρ" => liuRootRestriction G U hred (selectedWeights e ν) S hS

/-- **`f` is the dual of `G ⊂ J` on characters**: `f : X^*(S) → X^*(T_G)` is restriction `ρ`. -/
theorem liuDualHom_weightMap_apply (x : ULift.{0} (Fin (r + m)) →₀ ℤ) :
    (liuDualHom e ν hJ S hS).weightMap x = ρ x := by
  change e.weightEquiv.symm (restrictToG t ht ν (liuSLatticeEquiv e ν S hS x)) = ρ x
  rw [restrictToG_apply, liuSLatticeEquiv_apply_fst, LinearEquiv.symm_apply_apply]

/-- `f.weightMap = ρ` (`liuRootRestriction`), as linear maps. -/
theorem liuDualHom_weightMap :
    (liuDualHom e ν hJ S hS).weightMap = (ρ).toIntLinearMap :=
  LinearMap.ext (liuDualHom_weightMap_apply e ν hJ S hS)

/-- **`f` on cocharacters is the transpose of `ρ`**: `⟨x, f(y)⟩_S = ⟨ρ x, y⟩_{T_G}` for `x ∈ X^*(S)`,
`y ∈ X_*(T_G)`; i.e. `f : X_*(T_G) → X_*(S)` is the inclusion of cocharacters induced by `T_G ⊂ S`. -/
theorem toLinearMap_liuDualHom_coweightMap (x : ULift.{0} (Fin (r + m)) →₀ ℤ) (y : ULift.{0} (Fin r) → ℤ) :
    (PJ).toLinearMap x ((liuDualHom e ν hJ S hS).coweightMap y) = (PG).toLinearMap (ρ x) y := by
  have := congr($((liuDualHom e ν hJ S hS).weight_coweight_transpose_apply _ _ y) x)
  simp only [LinearMap.dualMap_apply, LinearMap.toPerfPair_apply, RootPairing.flip_toLinearMap,
    LinearMap.flip_apply] at this
  rw [← this, liuDualHom_weightMap_apply]

/-- `ker ρ = X*(S/T_G) ≃ quotientCharacters = X*(J/G)` (lattice model), through `X^*(S) ≃ characterLattice`. -/
noncomputable def liuKerRestrictionEquiv :
    LinearMap.ker (ρ).toIntLinearMap ≃ₗ[ℤ] quotientCharacters t ht ν :=
  AddEquiv.toIntLinearEquiv
    { toFun x := ⟨liuSLatticeEquiv e ν S hS x, by
        change (liuSLatticeEquiv e ν S hS x : (Fin t.rank → ℤ) × (Fin m → ℤ)).1 = 0
        rw [liuSLatticeEquiv_apply_fst]
        have hx : ρ x = 0 := x.2
        rw [hx, map_zero]⟩
      invFun y := ⟨(liuSLatticeEquiv e ν S hS).symm y, by
        change ρ _ = 0
        apply e.weightEquiv.injective
        rw [map_zero, ← liuSLatticeEquiv_apply_fst, LinearEquiv.apply_symm_apply]
        exact y.2⟩
      left_inv x := Subtype.ext ((liuSLatticeEquiv e ν S hS).symm_apply_apply x)
      right_inv y := Subtype.ext ((liuSLatticeEquiv e ν S hS).apply_symm_apply y)
      map_add' x y := Subtype.ext (map_add (liuSLatticeEquiv e ν S hS) (x : ULift.{0} (Fin (r + m)) →₀ ℤ) y) }

@[simp] theorem coe_liuKerRestrictionEquiv (x : LinearMap.ker (ρ).toIntLinearMap) :
    ((liuKerRestrictionEquiv e ν S hS x : quotientCharacters t ht ν) : characterLattice t ht ν) =
      liuSLatticeEquiv e ν S hS x := rfl

variable {e ν} in
/-- **`C ≃ X_*(J/G)`, canonically.** The cokernel `C = X_*(S) ⧸ X_*(T_G)` of `f` on cocharacters is identified with
`Dual ℤ (ker ρ)`, where `ρ : X^*(S) → X^*(T_G)` is restriction (`liuRootRestriction`), so that
`ker ρ = X^*(S/T_G) = X^*(J/G)`. The identification is the natural one, `y ↦ (x ↦ ⟨x, y⟩)`
(`liuCokerEquiv_mk`). -/
noncomputable def liuCokerEquiv (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) :
    ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) ≃ₗ[ℤ]
      Dual ℤ (LinearMap.ker (ρ).toIntLinearMap) :=
  ((liuDualHomCokerEquiv e ν hJ S hS).symm.trans (cokerEquiv hm)).trans
    (liuKerRestrictionEquiv e ν S hS).dualMap

variable {e ν} in
/-- The identification `liuCokerEquiv` is induced by the pairing `X^*(S) × X_*(S) → ℤ`. -/
theorem liuCokerEquiv_mk (hm : rootLattice t ht ⊔ (weightMap t ν).range = ⊤) (y : ULift.{0} (Fin (r + m)) → ℤ)
    (x : LinearMap.ker (ρ).toIntLinearMap) :
    liuCokerEquiv hJ S hS hm (Submodule.Quotient.mk y) x = (PJ).toLinearMap x y := by
  let EJ := liuRootDatumEquivJ e ν hJ S hS
  have h1 : (liuDualHomCokerEquiv e ν hJ S hS).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (EJ.coweightEquiv.symm y) := rfl
  have h2 : ∀ φ, cokerEquiv hm (Submodule.Quotient.mk φ) = restrictQuotient t ht ν φ := fun φ ↦ rfl
  have h3 := congr($(EJ.toHom.weight_coweight_transpose_apply _ _ (EJ.coweightEquiv.symm y)) (x : _))
  simp only [LinearMap.dualMap_apply, LinearMap.toPerfPair_apply, RootPairing.flip_toLinearMap,
    LinearMap.flip_apply] at h3
  rw [RootPairing.Equiv.coweightMap_coweightEquiv_symm] at h3
  rw [liuCokerEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1, h2, LinearEquiv.dualMap_apply, ← h3]
  rfl
end Dual

variable {e : PinnedSimplyConnectedOfType U hred t ht} {ν : Fin m → Fin t.rank}

/-- **Liu v3, Lemma 11.1(4)** (GROUP level, from the paper's hypotheses `e`, `hgen` only). `J` is reductive with a
split maximal torus `S` of rank `r + m` (Lemma 11.1(1)), and for all dual groups `Ĵ` (`Jd`) of `J` and `Ĝ` (`Gd`) of
`G`:
* `Ĵ` has simply connected derived group;
* there is a pinned homomorphism `φ : Ĵ → Ĝ` over `f`, and every such `φ` is surjective (`ℂ[Ĝ] → ℂ[Ĵ]` injective and
  faithfully flat), its kernel `A` is central, `1 → D(C) → Ĵ → Ĝ → 1` is exact (so `A ≅ D(C)` is a torus with
  character group `C`), and `dim A = #m`;
* `f` is the dual of `G ⊂ J`: on characters it is restriction `ρ : X^*(S) → X^*(T_G)`;
* `C ≃ Dual (ker ρ) = X_*(J/G)` canonically (by the pairing), `C` is free, of rank `#m`. -/
theorem lemma11_1_part4 (hgen : LiuGenerates G U (selectedWeights e ν)) :
    ∃ (hJ : reductiveCommHopfAlgProperty k
        (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred (selectedWeights e ν))))
      (S : SplitMaximalTorus k (liuJ G U hred (selectedWeights e ν)) (r + m))
      (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m)
        (liuGraph G U hred (selectedWeights e ν)) U),
      (∀ (Jd : DualGroup (liuAbsJ e ν hJ S hS)) (Gd : DualGroup (liuAbsG e)),
        HasSimplyConnectedDerivedGroup (FiniteTypeCommHopfAlgCat.of ℂ Jd.coord) ∧
        Nonempty (PinnedHom (liuAbsHom e ν hJ S hS) Jd Gd) ∧
        ∀ φ : PinnedHom (liuAbsHom e ν hJ S hS) Jd Gd,
          (Function.Injective φ.coordHom.hom ∧ φ.coordHom.hom.toAlgHom.toRingHom.FaithfullyFlat) ∧
          (CommHopfAlgCat.kernelHopfIdeal φ.coordHom).IsCentral ∧
          CommHopfAlgCat.IsShortExact φ.coordHom (PinnedHom.torusHom Jd ≫ _root_.CommHopfAlgCat.ofHom
            (MonoidAlgebra.mapDomainBialgHom ℂ (PinnedHom.cokerMap (liuAbsHom e ν hJ S hS)).toMultiplicative)) ∧
          ringKrullDim (Jd.coord ⧸ (CommHopfAlgCat.kernelHopfIdeal φ.coordHom).toIdeal) = m) ∧
      (liuDualHom e ν hJ S hS).weightMap = (liuRootRestriction G U hred (selectedWeights e ν) S hS).toIntLinearMap ∧
      (∃ ψ : ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) ≃ₗ[ℤ]
          Dual ℤ (LinearMap.ker (liuRootRestriction G U hred (selectedWeights e ν) S hS).toIntLinearMap),
        ∀ y x, ψ (Submodule.Quotient.mk y) x =
          (Functoriality.SplitMaximalTorus.rootDatum hJ S).toLinearMap x y) ∧
      Module.Free ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) ∧
      Module.finrank ℤ ((ULift.{0} (Fin (r + m)) → ℤ) ⧸ LinearMap.range (liuDualHom e ν hJ S hS).coweightMap) = m := by
  have hG := semisimple_of_rootDatumEquiv e
  have h1 := lemma11_1_part1_of_semisimple U hG hgen
  obtain ⟨S, hS⟩ := h1.split
  have hm := sup_eq_top_of_liuGenerates e hgen
  obtain ⟨-, h₂, -, h₄⟩ := liuDualHom_coker h1.reductive S hS hm
  refine ⟨h1.reductive, S, hS, fun Jd Gd ↦ ⟨lemma11_1_part4_dualGroup U hG hgen Jd,
    (lemma11_1_part4_surjective e ν h1.reductive S hS Jd Gd).1, fun φ ↦
      ⟨(lemma11_1_part4_surjective e ν h1.reductive S hS Jd Gd).2 φ,
        lemma11_1_part4_kernel e ν h1.reductive S hS hm Jd Gd φ⟩⟩,
    liuDualHom_weightMap e ν h1.reductive S hS,
    ⟨liuCokerEquiv h1.reductive S hS hm, liuCokerEquiv_mk h1.reductive S hS hm⟩, h₂, h₄⟩

end LiuV3

#print axioms LiuV3.liuDualHom_weightMap_apply
#print axioms LiuV3.liuDualHom_weightMap
#print axioms LiuV3.toLinearMap_liuDualHom_coweightMap
#print axioms LiuV3.liuKerRestrictionEquiv
#print axioms LiuV3.coe_liuKerRestrictionEquiv
#print axioms LiuV3.liuCokerEquiv
#print axioms LiuV3.liuCokerEquiv_mk
#print axioms LiuV3.lemma11_1_part4
