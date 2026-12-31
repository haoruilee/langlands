/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1RootsJCorootEq
import Functoriality.LiuV3.Lemma11_1DualGroup
import Functoriality.LiuV3.Lemma11_1LatticePrimitive

/-! # Liu v3, Lemma 11.1(1), p. 147: the actual root datum of `J` is the lattice model

For `G` split simple simply connected pinned of type `t` (`e`) and `ϖ_i = ϖ_{ν i}`, and any split
maximal torus `S` of `J` of rank `r + m` cut out by `T_J`, the root datum of `(J, S)` is isomorphic to
the lattice model `rootDatumJ t ht ν` (`liuRootDatumEquivJ`). On characters the isomorphism is
`X^*(S) ≃ L ≃ characterLattice`, `χ ↦ (e(ρ χ), w(χ))`, on roots it is `liuRootEquiv` followed by
`e`; that it respects coroots is `toLinearMap_coroot_liuJ`. Consequently every coroot of `J` is
primitive when the `ϖ_i` generate `X^*(Z(G))` (`isPrimitive_coroot_liuJ`). -/
namespace LiuV3
open CategoryTheory TauCeti Derivation Lemma11_1Lattice Module
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}
  {t : DynkinType} {ht : t.Valid} (e : PinnedSimplyConnectedOfType U hred t ht)
  (ν : Fin m → Fin t.rank)
  (hJ : reductiveCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred (selectedWeights e ν))))
  (S : SplitMaximalTorus k (liuJ G U hred (selectedWeights e ν)) (r + m))
  (hS : S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m)
    (liuGraph G U hred (selectedWeights e ν)) U)

local notation "PJ" => Functoriality.SplitMaximalTorus.rootDatum hJ S
local notation "PG" => Functoriality.SplitMaximalTorus.rootDatum hred U
local notation "E" => liuRootEquiv G U hred (selectedWeights e ν) (semisimple_of_rootDatumEquiv e) hJ S hS
local notation "ρ" => liuRootRestriction G U hred (selectedWeights e ν) S hS
local notation "c" => liuCenterCharRestriction G U hred (selectedWeights e ν) S hS

/-- `X^*(S) ≃ characterLattice t ht ν`: `χ ↦ (e(ρ χ), w(χ))`, through `X^*(S) ≃ L`. -/
def liuSLatticeEquiv : (ULift.{u} (Fin (r + m)) →₀ ℤ) ≃ₗ[ℤ] characterLattice t ht ν :=
  ((MulEquiv.toAdditive (liuSCharEquiv G U hred (selectedWeights e ν) S hS).symm).trans
    (actualEnlargementCharactersEquiv e ν)).toIntLinearEquiv

theorem liuSLatticeEquiv_apply_fst (x : ULift.{u} (Fin (r + m)) →₀ ℤ) :
    (liuSLatticeEquiv e ν S hS x : (Fin t.rank → ℤ) × (Fin m → ℤ)).1 = e.weightEquiv (ρ x) :=
  rfl

theorem liuSLatticeEquiv_apply_snd (x : ULift.{u} (Fin (r + m)) →₀ ℤ) :
    (liuSLatticeEquiv e ν S hS x : (Fin t.rank → ℤ) × (Fin m → ℤ)).2 = liuCoordEquiv m (c x) :=
  rfl

/-- A root datum isomorphism preserves the pairing of characters with coroots. -/
theorem toLinearMap_weightMap_coroot_of_equiv {ι ι' M M' N N' : Type*}
    [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N']
    {P : RootPairing ι ℤ M N} {Q : RootPairing ι' ℤ M' N'} (f : P.Equiv Q) (x : M) (j : ι) :
    Q.toLinearMap (f.weightMap x) (Q.coroot (f.indexEquiv j)) = P.toLinearMap x (P.coroot j) := by
  have hj : f.coweightMap (Q.coroot (f.indexEquiv j)) = P.coroot j := by
    simpa using congr($f.coroot_coweightMap (f.indexEquiv j))
  simpa [← hj] using congr($f.weight_coweight_transpose (Q.coroot (f.indexEquiv j)) x)

/-- **The actual root datum of `J` is the lattice model** (Liu v3, Lemma 11.1(1), p. 147): an
isomorphism `Ψ(J, S) ≃ rootDatumJ t ht ν`, given on characters by `liuSLatticeEquiv` and on roots
by `liuRootEquiv` followed by `e`. -/
def liuRootDatumEquivJ : (PJ).Equiv (rootDatumJ t ht ν) where
  weightMap := liuSLatticeEquiv e ν S hS
  coweightMap := ((rootDatumJ t ht ν).flip.toPerfPair.trans
    ((liuSLatticeEquiv e ν S hS).dualMap.trans (PJ).flip.toPerfPair.symm)).toLinearMap
  indexEquiv := (E).trans e.indexEquiv
  weight_coweight_transpose := by
    ext
    simp
  root_weightMap := by
    funext i
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change e.weightEquiv (ρ ((PJ).root i)) = _
      rw [liuRootRestriction_root G U hred _ (semisimple_of_rootDatumEquiv e) hJ S hS]
      exact congrFun e.root_weightMap (E i)
    · change liuCoordEquiv m (c ((PJ).root i)) = 0
      rw [liuCenterCharRestriction_root G U hred _ (semisimple_of_rootDatumEquiv e) hJ S hS, map_zero]
  coroot_coweightMap := by
    funext a
    refine (PJ).flip.toPerfPair.injective (LinearMap.ext fun x ↦ ?_)
    obtain ⟨i, rfl⟩ := ((E).trans e.indexEquiv).surjective a
    simp only [Function.comp_apply, Equiv.symm_apply_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    change (rootDatumJ t ht ν).toLinearMap (liuSLatticeEquiv e ν S hS x)
        ((rootDatumJ t ht ν).coroot (e.indexEquiv (E i))) = (PJ).toLinearMap x ((PJ).coroot i)
    rw [toLinearMap_coroot_liuJ G U hred _ (semisimple_of_rootDatumEquiv e) hJ S hS i x,
      ← toLinearMap_weightMap_coroot_of_equiv e]
    change (t.simplyConnectedRootDatum ht).toLinearMap
      (liuSLatticeEquiv e ν S hS x : (Fin t.rank → ℤ) × (Fin m → ℤ)).1 _ = _
    rw [liuSLatticeEquiv_apply_fst]
    rfl
  bijective_weightMap := (liuSLatticeEquiv e ν S hS).bijective
  bijective_coweightMap := LinearEquiv.bijective _

include hS in
/-- **Every coroot of `J` is primitive** (Liu v3, Lemma 11.1(1), p. 147, last clause), when the
`ϖ_i` generate `X^*(Z(G))`. -/
theorem isPrimitive_coroot_liuJ (hgen : LiuGenerates G U (selectedWeights e ν))
    (i : nontrivialAdjointWeights S.coordinateMap.hom) : IsPrimitive ((PJ).coroot i) := by
  set f := liuRootDatumEquivJ e ν hJ S hS
  have hj : f.coweightMap ((rootDatumJ t ht ν).coroot (f.indexEquiv i)) = (PJ).coroot i := by
    simpa using congr($f.coroot_coweightMap (f.indexEquiv i))
  rw [← hj]
  exact (isPrimitive_cocharOfG_coroot (sup_eq_top_of_liuGenerates e hgen) _).map
    (f.coweightEquiv).toAddEquiv

end
end LiuV3

#print axioms LiuV3.liuSLatticeEquiv
#print axioms LiuV3.toLinearMap_weightMap_coroot_of_equiv
#print axioms LiuV3.liuRootDatumEquivJ
#print axioms LiuV3.isPrimitive_coroot_liuJ
