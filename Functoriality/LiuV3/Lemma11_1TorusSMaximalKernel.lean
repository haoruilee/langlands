/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1TorusSAdjointJ
import Functoriality.LiuV3.Lemma11_1ActualAssembly

/-! # Liu v3, Lemma 11.1: the kernel of `J → G_ad` is the centre `Z(J) = G_m^m`

For `J = (G × G_m^m)/Z(G)` and `G_ad = G/Z(G)`, the homomorphism `J → G_ad`, `[(g, z)] ↦ [g]`
(`liuJToGad`), has scheme-theoretic kernel the image of `G_m^m` (`kernelHopfIdeal_liuJToGad`),
which is the centre of `J` (`Lemma11_1Part1.center`; `kernelHopfIdeal_liuJToGad_eq_center`).
`J → G_ad` is faithfully flat (`liuJToGad_faithfullyFlat`), so **`J/Z(J) ≅ G_ad`**
(`liuJCenterQuotientIso`, compatibly with the projections: `liuJCenterQuotientIso_hom_comp`).

The proof is on points with values in every `k`-algebra, after faithfully flat extension to
`G × G_m^m`: a point `(g, t)` maps into `Z(J)` iff `g` is central in `G`. Hypothesis: `Z(G) → G_m^m`
is a closed immersion (`hχ`), which the paper's generation hypothesis gives. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat TauCeti.AffineGroup.Product
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)} {m : ℕ}

local notation "T" => liuTorus (k := k) m

/-- **The kernel of `J → G_ad` is the image of `G_m^m`**, as closed subgroup schemes, when
`Z(G) → G_m^m` is a closed immersion. -/
theorem kernelHopfIdeal_liuJToGad (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ))
    (hχ : Function.Surjective (liuGraph G U hred ϖ).hom) :
    TauCeti.CommHopfAlgCat.kernelHopfIdeal (liuJToGad U hred ϖ) =
      HopfIdeal.kerOfSurjective (liuJRight G U hred ϖ).hom
        (centralEnlargementRight_surjective _ _ _) := by
  let π := centralEnlargementProjection G T (liuGraph G U hred ϖ)
  let I := HopfIdeal.kerOfSurjective (liuJRight G U hred ϖ).hom
    (centralEnlargementRight_surjective G T (liuGraph G U hred ϖ))
  have hrange : ∀ (B : CommAlgCat.{u} k)
      (y : WithConv (liuJ G U hred ϖ →ₐ[k] B)), y ∈ quotientPointsSubgroup _ I B ↔
      y ∈ Set.range (BialgHom.mapDomain (A := B)
        (centralEnlargementRight G T (liuGraph G U hred ϖ)).hom) := by
    intro B y
    rw [show I = HopfIdeal.kerOfSurjective (centralEnlargementRight G T (liuGraph G U hred ϖ)).hom
      (centralEnlargementRight_surjective G T (liuGraph G U hred ϖ)) from rfl,
      HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range]
    rfl
  apply HopfIdeal.map_injective_of_faithfullyFlat π.hom
    (centralEnlargement_exact G T (liuGraph G U hred ϖ)).faithfullyFlat
  change (TauCeti.CommHopfAlgCat.kernelHopfIdeal (liuJToGad U hred ϖ)).map π.hom = I.map π.hom
  rw [← TauCeti.CommHopfAlgCat.kernelHopfIdeal_comp, liuJToGad_comp,
    TauCeti.CommHopfAlgCat.kernelHopfIdeal_comp,
    FiniteTypeCommHopfAlgCat.kernelHopfIdeal_centerQuotientι_eq]
  let incl : G ⟶ productAlgebra G T := _root_.CommHopfAlgCat.ofHom
    (TauCeti.Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := G) (H₂ := T))
  change (centerDefiningIdeal G).map incl.hom = I.map π.hom
  apply le_antisymm
  · -- a point `(g, t)` mapping into the image of `G_m^m` has `g` central
    apply (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le _ _).mpr
    intro B x hx
    have hx' := (mem_quotientPointsSubgroup_map_iff π I B x).mp hx
    obtain ⟨s, hs⟩ := (hrange B _).mp hx'
    have hc : HopfAlgebra.IsCentralPoint (BialgHom.mapDomain π.hom x) := by
      have h1 := centralEnlargementRight_central G T (liuGraph G U hred ϖ) s
      rw [hs] at h1
      exact h1
    have hg := centralEnlargement_left_central_of_image G T (liuGraph G U hred ϖ) hχ x hc
    apply (mem_quotientPointsSubgroup_map_iff incl (centerDefiningIdeal G) B x).mpr
    exact (mem_centerPointsSubgroup_iff G B _).mpr hg
  · -- a point `(g, t)` with `g` central maps into the image of `G_m^m`
    apply (HopfIdeal.le_iff_forall_quotientPointsSubgroup_le _ _).mpr
    intro B x hx
    have hx' := (mem_quotientPointsSubgroup_map_iff incl (centerDefiningIdeal G) B x).mp hx
    have hz' : (pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) x).1 ∈
        Set.range (BialgHom.mapDomain (A := B)
          (_root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)).hom) := by
      rw [_root_.CommHopfAlgCat.range_mapDomain_mkQuotient]
      exact hx'
    obtain ⟨z, hz⟩ := hz'
    have hgraph := centralEnlargement_graph_relation G T (liuGraph G U hred ϖ) z
    rw [hz] at hgraph
    apply (mem_quotientPointsSubgroup_map_iff π I B x).mpr
    apply (hrange B _).mpr
    let c := BialgHom.mapDomain (A := B) (liuGraph G U hred ϖ).hom z
    let L := BialgHom.mapDomain (A := B) (centralEnlargementLeft G T (liuGraph G U hred ϖ)).hom
    let R := BialgHom.mapDomain (A := B) (centralEnlargementRight G T (liuGraph G U hred ϖ)).hom
    have hh : L (pointsMulEquiv x).1 = (R c)⁻¹ := hgraph
    refine ⟨c⁻¹ * (pointsMulEquiv x).2, ?_⟩
    change R (c⁻¹ * _) = BialgHom.mapDomain (centralEnlargementProjection G T _).hom x
    rw [centralEnlargement_point_decomposition G T (liuGraph G U hred ϖ)]
    change R (c⁻¹ * _) = L _ * R _
    rw [hh, map_mul]
    congr 1
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]
    convert map_one R
    exact inv_mul_cancel c

/-- `J → G_ad` is faithfully flat (its coordinate map is injective). -/
theorem liuJToGad_faithfullyFlat (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)) :
    (liuJToGad U hred ϖ).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  apply _root_.CommHopfAlgCat.Hom.faithfullyFlat_of_injective
  intro a b hab
  have h2 : (liuJToGad U hred ϖ ≫ centralEnlargementProjection G T (liuGraph G U hred ϖ)).hom a =
      (liuJToGad U hred ϖ ≫ centralEnlargementProjection G T (liuGraph G U hred ϖ)).hom b := by
    rw [_root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply, hab]
  rw [liuJToGad_comp, _root_.CommHopfAlgCat.comp_apply, _root_.CommHopfAlgCat.comp_apply] at h2
  have h3 := Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := G) (B := T)
    (algebraMap k T).injective (by
      simpa [TauCeti.Bialgebra.TensorProduct.includeLeft_apply] using h2)
  exact (FiniteTypeCommHopfAlgCat.faithfullyFlat_centerQuotientι _).injective h3

/-- **The kernel of `J → G_ad` is the centre `Z(J)`**, for `G` split simple simply connected of
type `t` and `m` satisfying the generation hypothesis of `lemma11_1_actual`. -/
theorem kernelHopfIdeal_liuJToGad_eq_center {t : DynkinType} {ht : t.Valid}
    (e : PinnedSimplyConnectedOfType U hred t ht) (ν : Fin m → Fin t.rank)
    (hm : Lemma11_1Lattice.rootLattice t ht ⊔ (Lemma11_1Lattice.weightMap t ν).range = ⊤) :
    TauCeti.CommHopfAlgCat.kernelHopfIdeal (liuJToGad U hred (selectedWeights e ν)) =
      centerDefiningIdeal (liuJ G U hred (selectedWeights e ν)) := by
  have hχ : Function.Surjective (liuGraph G U hred (selectedWeights e ν)).hom :=
    selectedWeightGraph_surjective _ _ _ (liuGenerates_of_sup_eq_top e hm)
  have hc := (lemma11_1_actual e ν (liuGenerates_of_sup_eq_top e hm)).part1.center
  rw [kernelHopfIdeal_liuJToGad _ hχ, hc]

/-- **`J/Z(J) ≅ G_ad`**: the quotient of `J` by its centre is `G_ad = G/Z(G)`, compatibly with
`J → J/Z(J)` and `J → G_ad`. -/
def liuJCenterQuotientIso {t : DynkinType} {ht : t.Valid}
    (e : PinnedSimplyConnectedOfType U hred t ht) (ν : Fin m → Fin t.rank)
    (hm : Lemma11_1Lattice.rootLattice t ht ⊔ (Lemma11_1Lattice.weightMap t ν).range = ⊤) :
    (FiniteTypeCommHopfAlgCat.centerQuotient
        (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred (selectedWeights e ν)))).obj ≅
      liuGadAlgebra G :=
  quotientIsoOfSameKernel
    (FiniteTypeCommHopfAlgCat.centerQuotientι _) (liuJToGad U hred _)
    (FiniteTypeCommHopfAlgCat.faithfullyFlat_centerQuotientι _) (liuJToGad_faithfullyFlat _)
    ((FiniteTypeCommHopfAlgCat.kernelHopfIdeal_centerQuotientι_eq _).trans
      (kernelHopfIdeal_liuJToGad_eq_center e ν hm).symm)

theorem liuJCenterQuotientIso_hom_comp {t : DynkinType} {ht : t.Valid}
    (e : PinnedSimplyConnectedOfType U hred t ht) (ν : Fin m → Fin t.rank)
    (hm : Lemma11_1Lattice.rootLattice t ht ⊔ (Lemma11_1Lattice.weightMap t ν).range = ⊤) :
    (liuJCenterQuotientIso e ν hm).hom ≫ liuJToGad U hred _ =
      FiniteTypeCommHopfAlgCat.centerQuotientι _ :=
  quotientIsoOfSameKernel_hom_comp _ _ _ _ _

end
end LiuV3

#print axioms LiuV3.kernelHopfIdeal_liuJToGad
#print axioms LiuV3.kernelHopfIdeal_liuJToGad_eq_center
#print axioms LiuV3.liuJToGad_faithfullyFlat
#print axioms LiuV3.liuJCenterQuotientIso
#print axioms LiuV3.liuJCenterQuotientIso_hom_comp
