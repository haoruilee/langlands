/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1GeometryMaximal
import Functoriality.LiuV3.ActualTorusCharacters
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive

/-! # Liu v3, Lemma 11.1(1), p. 147: the rank of `T_J` is `r + m`

The torus `T_J ⊆ J = (G × G_m^m)/Z(G)` is the image of `T_G × G_m^m`. Its coordinate algebra
is `k[L]`, where `L ⊆ X × ℤ^m` is the kernel of `(x, e) ↦ x - W(e) mod Q`
(`actualEnlargementTorusCharacterIso`). For semisimple `G` the center is finite, so `X/Q` is
finite, `L` has finite index in `X × ℤ^m ≅ ℤ^{r+m}`, hence `L ≅ ℤ^{r+m}`. -/
namespace LiuV3
open CategoryTheory TauCeti Module
universe u
noncomputable section

/-- A finite-index subgroup of a finite free `ℤ`-lattice `A` is a lattice of the same rank. -/
theorem nonempty_mulEquiv_of_finiteIndex {A : Type u} [AddCommGroup A] [Module.Free ℤ A]
    [Module.Finite ℤ A] (K : Subgroup (Multiplicative A)) [K.FiniteIndex] :
    Nonempty (K ≃* Multiplicative (ULift.{u} (Fin (finrank ℤ A)) →₀ ℤ)) := by
  let N : Submodule ℤ A := (Subgroup.toAddSubgroup' K).toIntSubmodule
  have : N.toAddSubgroup.FiniteIndex := ⟨(Subgroup.index_toAddSubgroup (H := K)).trans_ne
    Subgroup.FiniteIndex.index_ne_zero⟩
  have hN := (Submodule.finiteQuotient_iff N).mp (AddSubgroup.finite_quotient_of_finiteIndex)
  let e : K ≃* Multiplicative N :=
    { toFun x := .ofAdd ⟨x.1.toAdd, x.2⟩
      invFun y := ⟨.ofAdd y.toAdd.1, y.toAdd.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  exact ⟨e.trans (AddEquiv.toMultiplicative ((finBasisOfFinrankEq ℤ N hN).repr.toAddEquiv.trans
    (Finsupp.domCongr Equiv.ulift.symm)))⟩

variable {k : Type u} [Field k]

/-- The split torus `G_m^m`, with coordinate algebra `k[ℤ^m]`. -/
abbrev liuTorus (m : ℕ) : _root_.CommHopfAlgCat.{u} k :=
  _root_.CommHopfAlgCat.of k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin m) →₀ ℤ)))

/-- A split torus cut out by the defining ideal of a split maximal torus is itself a split
maximal torus (maximality only depends on the ideal). -/
def splitMaximalTorusOfKer {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {n n' : ℕ}
    (S : SplitMaximalTorus k H n)
    (σ : H ⟶ (DiagonalizableGroup.coordinateRing k
      (SplitTorus.characterGroup (ULift.{u} (Fin n')))).obj)
    (hσ : Function.Surjective σ.hom) (h : HopfIdeal.kerOfSurjective σ.hom hσ = S.definingIdeal) :
    SplitMaximalTorus k H n' where
  coordinateMap := σ
  surjective := hσ
  maximal K _ _ _ := h ▸ S.maximal K

variable {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G] {r : ℕ}
  (U : SplitMaximalTorus k G r)
  (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
include hG

/-- For semisimple `G`, `X^*(Z(G)) = X/Q` is finite: `Z(G)` is finite
(`moduleFinite_centerCoordinate`) and `k[X/Q] ≅ O(Z(G))`. -/
theorem finite_actualCenterCharacters : Finite (ActualCenterCharacters U) := by
  have : Module.Finite k (centerAlgebra G) := hG.moduleFinite_centerCoordinate
  have : Module.Finite k (MonoidAlgebra k (ActualCenterCharacters U)) :=
    Module.Finite.equiv (_root_.CommHopfAlgCat.ofIso
      (actualCenterCoordinateIso U hG.reductive)).toLinearEquiv
  exact Module.Finite.finite_basis (MonoidAlgebra.basis _ k)

variable {m : ℕ}
  (W : Multiplicative (ULift.{u} (Fin m) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ))

/-- For semisimple `G`, the character lattice `L` of `T_J` is `≅ ℤ^{r+m}`. -/
theorem nonempty_actualEnlargementCharacters_mulEquiv :
    Nonempty (ActualEnlargementCharacters U W ≃*
      Multiplicative (ULift.{u} (Fin (r + m)) →₀ ℤ)) := by
  let ρ := actualGraphCharacterRestriction U W
  have := finite_actualCenterCharacters U hG
  have : Finite (_ ⧸ ρ.ker) := .of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective ρ
    (actualGraphCharacterRestriction_surjective U W)).symm.toEquiv
  let e := (MulEquiv.prodMultiplicative (ULift.{u} (Fin r) →₀ ℤ) (ULift.{u} (Fin m) →₀ ℤ)).symm
  have : (ρ.ker.map e.toMonoidHom).FiniteIndex := ⟨(Subgroup.index_map_equiv _ e).trans_ne
    Subgroup.finiteIndex_of_finite_quotient.index_ne_zero⟩
  obtain ⟨f⟩ := nonempty_mulEquiv_of_finiteIndex (ρ.ker.map e.toMonoidHom)
  have hrk : finrank ℤ ((ULift.{u} (Fin r) →₀ ℤ) × (ULift.{u} (Fin m) →₀ ℤ)) = r + m := by
    simp [Module.finrank_prod]
  exact ⟨(ρ.ker.equivMapOfInjective e.toMonoidHom e.injective).trans (hrk ▸ f)⟩

local notation "χ" => actualWeightGraph U hG.reductive W

/-- **Liu v3, Lemma 11.1(1), p. 147: `T_J` is a split maximal torus of rank `r + m`.**
Let `G` be semisimple with split maximal torus `U` of rank `r`, and let `W : ℤ^m → X` be
characters whose restrictions generate `X^*(Z(G)) = X/Q`. Then the image of `T_G × G_m^m` in
`J = (G × G_m^m)/Z(G)` is a split maximal torus of rank `r + m`, in every characteristic. -/
theorem centralEnlargementTorus_splitMaximal_rank
    (hW : Function.Surjective ((QuotientGroup.mk' (actualRootLattice U)).comp W)) :
    letI := centralEnlargement_finiteType G (liuTorus m) χ
    ∃ S : SplitMaximalTorus k (centralEnlargementAlgebra G (liuTorus m) χ) (r + m),
      S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m) χ U := by
  let := centralEnlargement_finiteType G (liuTorus m) χ
  have hT :
      splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (liuTorus (k := k) m)) := by
    rw [splitTorusCommHopfAlgProperty_iff]
    exact ⟨m, ⟨Iso.refl _⟩⟩
  obtain ⟨_, S, hS⟩ := centralEnlargementTorus_splitMaximal G _ _ U
    (selectedWeightGraph_surjective _ _ _ hW) hG.reductive hT
  obtain ⟨f⟩ := nonempty_actualEnlargementCharacters_mulEquiv U hG W
  let e := actualEnlargementTorusCharacterIso U hG.reductive W ≪≫
    _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.domCongrBialgEquiv k k f)
  have hι := centralEnlargementTorusInclusion_surjective G (liuTorus m) χ U
  have hσ := CommHopfAlgCat.comp_iso_hom_surjective hι e
  have hk := CommHopfAlgCat.kerOfSurjective_comp_iso_hom hι e hσ
  exact ⟨splitMaximalTorusOfKer S _ hσ (hk.trans hS.symm), hk⟩

end
end LiuV3

#print axioms LiuV3.nonempty_mulEquiv_of_finiteIndex
#print axioms LiuV3.splitMaximalTorusOfKer
#print axioms LiuV3.finite_actualCenterCharacters
#print axioms LiuV3.nonempty_actualEnlargementCharacters_mulEquiv
#print axioms LiuV3.centralEnlargementTorus_splitMaximal_rank
