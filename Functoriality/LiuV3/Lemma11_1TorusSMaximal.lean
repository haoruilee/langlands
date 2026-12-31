/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1TorusSMaximalKernel
import Functoriality.LiuV3.Lemma11_1GeometryMaximal

/-! # Liu v3, Lemma 11.1(2), p. 147: `T_ad` is a maximal torus of `G_ad`

> [...] so `S` maps isomorphically to the maximal torus of `G_ad`.   (proof of Lemma 11.1(2))

`T_ad = T_G/Z(G) ⊂ G_ad = G/Z(G)` (`liuTadToGad`, a closed immersion) is a split maximal torus of
`G_ad` in Tau Ceti's sense (`SplitMaximalTorus`: maximal in every geometric fibre,
`HopfIdeal.IsMaximalTorus`), `liuTad_splitMaximal`. The criterion is
`isMaximalTorus_baseChange_of_centralizerPoints_le`: geometric points of `C_{G_ad}(T_ad)` lie in
`T_ad` (`liuGad_centralizerPoints_le`). Proof, for `c ∈ C_{G_ad}(T_ad)(F)`, `F` algebraically
closed:
1. lift `c` to `g ∈ G(F)` (`G → G_ad` is faithfully flat);
2. against the universal point `u` of `T_G` over the domain `F[X^*(T_G)]`, the commutator
   `[g, u]` maps to `1` in `G_ad`, so lies in `Z(G) ⊂ T_G`;
3. a point of `Z(G) = D(X/Q)` over a domain `B ⊃ F` takes values `w` with `w^N = 1`,
   `N = det(A)^2` (`pow_mem_actualRootLattice`: `X/Q` is finite), hence in `F`; since `[g, 1] = 1`
   these values are `1` (`eq_one_of_mem_liuZTorusIdeal`). So `g` centralizes `T_G`;
4. `C_G(T_G) = T_G` (`Functoriality.centralizerHopfIdeal_eq_definingIdeal`, `G` reductive), so
   `c`, the image of `g`, lies in `T_ad`.

Hypotheses: those of `Lemma11_1TorusSAdjoint*` (`G` reductive of finite type with split maximal
torus `U`) and the pinning `e` (simply connected of Dynkin type `t`), used for the finiteness of
`X/Q` and for `T_ad ≅ S ≅ G_m^{rank}`. The nodes `ν` only enter through that identification. -/
namespace LiuV3
open CategoryTheory TauCeti Lemma11_1Lattice
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {U : SplitMaximalTorus k G r}
  {hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)}
  {t : DynkinType} {ht : t.Valid}

local notation "D" => maximalTorusCoordinate (k := k) (r := r)

/-- In a domain over an algebraically closed field `F`, a root of unity lies in `F`. -/
theorem mem_range_algebraMap_of_pow_eq_one {F B : Type*} [Field F] [IsAlgClosed F] [CommRing B]
    [IsDomain B] [Algebra F B] {w : B} {N : ℕ} (hN : N ≠ 0) (hw : w ^ N = 1) :
    w ∈ Set.range (algebraMap F B) := by
  have hint : IsIntegral F w := ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN, by
    simp [hw]⟩
  have : Algebra.IsIntegral F (Algebra.adjoin F {w}) :=
    Algebra.IsIntegral.adjoin (by simpa using hint)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F)
    (K := Algebra.adjoin F {w})).2 ⟨w, Algebra.self_mem_adjoin_singleton F w⟩
  exact ⟨c, congrArg Subtype.val hc⟩

variable (U hred) in
/-- For `q ∈ Q`, `q − 1` vanishes on `Z(G)`. -/
theorem single_sub_one_mem_liuZTorusIdeal {q : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)}
    (hq : q ∈ actualRootLattice U) :
    (MonoidAlgebra.single q 1 - 1 : D) ∈ liuZTorusIdeal U hred := by
  rw [liuZTorusIdeal, HopfIdeal.mem_kerOfSurjective, map_sub, map_one, sub_eq_zero]
  simp only [actualCenterTorusRestriction, _root_.CommHopfAlgCat.hom_comp,
    _root_.CommHopfAlgCat.hom_ofHom, BialgHom.comp_apply, MonoidAlgebra.mapDomainBialgHom_single,
    QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 hq]
  rw [← MonoidAlgebra.one_def, map_one]


/-- `det(A)^2 • X^*(T_G) ⊆ Q` (`X/Q` is finite). -/
theorem pow_mem_actualRootLattice (e : PinnedSimplyConnectedOfType U hred t ht)
    (x : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) :
    x ^ (t.cartanMatrix.det * t.cartanMatrix.det).natAbs ∈ actualRootLattice U := by
  have hdet : x ^ t.cartanMatrix.det ∈ actualRootLattice U := by
    rw [show x ^ t.cartanMatrix.det = Multiplicative.ofAdd (t.cartanMatrix.det • x.toAdd) from rfl,
      mem_actualRootLattice_iff e, map_zsmul]
    exact Lemma11_1Lattice.det_smul_mem_rootLattice t ht _
  rw [← zpow_natCast, Int.natAbs_of_nonneg (mul_self_nonneg _), zpow_mul]
  exact Subgroup.zpow_mem _ hdet _

/-- A point of `Z(G) ⊂ T_G` with values in a domain `B` over an algebraically closed `F`, which
is trivial after a retraction `B → F`, is trivial. -/
theorem eq_one_of_mem_liuZTorusIdeal (e : PinnedSimplyConnectedOfType U hred t ht)
    {F B : Type u} [Field F] [IsAlgClosed F] [Algebra k F] [CommRing B] [IsDomain B]
    [Algebra F B] [Algebra k B] [IsScalarTower k F B]
    (aug : B →ₐ[k] F) (haug : ∀ c, aug (algebraMap F B c) = c)
    (z : WithConv (D →ₐ[k] B))
    (hz : z ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup D (liuZTorusIdeal U hred) (CommAlgCat.of k B))
    (h1 : AlgHom.mapValue aug z = 1) : z = 1 := by
  have hd := (DynkinType.isFiniteType_cartanMatrix t).det_ne_zero
  have hN : (t.cartanMatrix.det * t.cartanMatrix.det).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (mul_ne_zero hd hd)
  apply WithConv.ofConv_injective
  refine MonoidAlgebra.algHom_ext (fun x ↦ ?_) (Subsingleton.elim _ _)
  have hone : ∀ {A : Type u} [CommRing A] [Algebra k A],
      (1 : WithConv (D →ₐ[k] A)).ofConv (MonoidAlgebra.single x 1) = 1 := by
    intro A _ _
    rw [AlgHom.convOne_def]
    simp
  rw [hone]
  have hmem := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hz
  have hpow : z.ofConv (MonoidAlgebra.single x 1) ^
      (t.cartanMatrix.det * t.cartanMatrix.det).natAbs = 1 := by
    rw [← map_pow, MonoidAlgebra.single_pow, one_pow, ← sub_eq_zero, ← map_one z.ofConv,
      ← map_sub]
    exact hmem _ (single_sub_one_mem_liuZTorusIdeal U hred (pow_mem_actualRootLattice e x))
  obtain ⟨c, hc⟩ := mem_range_algebraMap_of_pow_eq_one (F := F) hN hpow
  have haugx : aug (z.ofConv (MonoidAlgebra.single x 1)) = 1 := by
    have := congrArg (fun p : WithConv (D →ₐ[k] F) ↦ p.ofConv (MonoidAlgebra.single x 1)) h1
    simpa [hone] using this
  rw [← hc, haug] at haugx
  rw [← hc, haugx, map_one]


/-- **Geometric points of `C_{G_ad}(T_ad)` lie in `T_ad`**, for `T_ad ⊂ G_ad` the closed immersion
`liuTadToGad` and any algebraically closed field `F` over `k`. -/
theorem liuGad_centralizerPoints_le (e : PinnedSimplyConnectedOfType U hred t ht)
    (F : Type u) [Field F] [IsAlgClosed F] [Algebra k F] :
    BialgHom.centralizerPointsSubgroup (liuTadToGad U hred).hom (CommAlgCat.of k F) ≤
      TauCeti.CommHopfAlgCat.quotientPointsSubgroup (liuGadAlgebra G)
        (HopfIdeal.kerOfSurjective (liuTadToGad U hred).hom liuTadToGad_surjective)
        (CommAlgCat.of k F) := by
  intro c hc
  let π := liuGadProjection G
  -- lift `c` to a point `g` of `G`
  have hft : π.hom.toAlgHom.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (liuGadAlgebra G))
      (g := π.hom.toAlgHom.toRingHom) <| by
        rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
        exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨g0, hg0⟩ := AlgHom.surjective_comp_right_of_faithfullyFlat (K := F) π.hom.toAlgHom hft
    (FiniteTypeCommHopfAlgCat.faithfullyFlat_centerQuotientι _) c.ofConv
  let g : WithConv (G →ₐ[k] F) := WithConv.toConv g0
  have hgc : BialgHom.mapDomain π.hom g = c := by
    rw [BialgHom.mapDomain_apply]
    exact congrArg WithConv.toConv hg0
  have hgC : g ∈ BialgHom.centralizerPointsSubgroup U.coordinateMap.hom (CommAlgCat.of k F) := by
    -- test against the universal point of `T_G`, over the domain `F[X]`
    let B := MonoidAlgebra F (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
    let ψ0 : F ⊗[k] D ≃ₐ[k] B := AlgEquiv.restrictScalars k
      (MonoidAlgebra.scalarTensorEquiv k F (M := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))
    let ψ : F ⊗[k] D →ₐ[k] B := ψ0.toAlgHom
    have hψ : Function.Injective ψ := ψ0.injective
    rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker,
      AlgHom.toRingHom_eq_coe,
      BialgHom.centralizerHopfIdeal_le_ker_iff_commute_of_injective _ g ψ hψ]
    let φ : F →ₐ[k] B := ψ.comp Algebra.TensorProduct.includeLeft
    let τ : WithConv (D →ₐ[k] B) := WithConv.toConv (ψ.comp Algebra.TensorProduct.includeRight)
    change Commute (AlgHom.mapValue φ g) (BialgHom.mapDomain U.coordinateMap.hom τ)
    -- the images in `G_ad` commute, since `c` centralizes `T_G → T_ad → G_ad`
    have hcT := (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _ _ _).mp hc
    rw [AlgHom.toRingHom_eq_coe] at hcT
    have hcomm := BialgHom.commute_mapValue_mapDomain_of_centralizerHopfIdeal_le_ker _ hcT φ
      (BialgHom.mapDomain (liuTadProjection U hred).hom τ)
    have hπg : BialgHom.mapDomain π.hom (AlgHom.mapValue φ g) = AlgHom.mapValue φ c := by
      rw [← hgc]; rfl
    have hπu : BialgHom.mapDomain π.hom (BialgHom.mapDomain U.coordinateMap.hom τ) =
        BialgHom.mapDomain (liuTadToGad U hred).hom
          (BialgHom.mapDomain (liuTadProjection U hred).hom τ) := by
      apply WithConv.ofConv_injective
      refine AlgHom.ext fun y ↦ ?_
      have h := congrArg (fun f ↦ _root_.CommHopfAlgCat.Hom.hom f y)
        (liuTadToGad_comp (U := U) (hred := hred))
      simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at h
      simp only [BialgHom.mapDomain_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
        BialgHom.coe_toAlgHom]
      exact congrArg τ.ofConv h.symm
    -- so the commutator `z0` lies in `Z(G) ⊂ T_G`
    have hz0 := (TauCeti.CommHopfAlgCat.mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff π
      (x := AlgHom.mapValue φ g * BialgHom.mapDomain U.coordinateMap.hom τ)
      (y := BialgHom.mapDomain U.coordinateMap.hom τ * AlgHom.mapValue φ g)).mpr
        (by rw [map_mul, map_mul, hπg, hπu]; exact hcomm.eq)
    rw [FiniteTypeCommHopfAlgCat.kernelHopfIdeal_centerQuotientι_eq] at hz0
    change _ ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup G
      (TauCeti.CommHopfAlgCat.centerDefiningIdeal G) _ at hz0
    rw [centerDefiningIdeal_eq_comap (U := U) (hred := hred),
      BialgHom.quotientPointsSubgroup_comapOfSurjective_eq_map] at hz0
    obtain ⟨z, hz, hzz⟩ := Subgroup.mem_map.mp hz0
    -- the commutator is trivial at the identity of `T_G`
    let aug : B →ₐ[k] F := (Bialgebra.counitAlgHom F B).restrictScalars k
    have haug (a : F) : aug (algebraMap F B a) = a := (Bialgebra.counitAlgHom F B).commutes a
    have hA : AlgHom.mapValue aug (AlgHom.mapValue φ g) = g := by
      apply WithConv.ofConv_injective
      refine AlgHom.ext fun y ↦ ?_
      simp only [aug, φ, ψ, ψ0, g]
      simp
      erw [MonoidAlgebra.scalarTensorEquiv_tmul]
      simp
    have hτ : AlgHom.mapValue aug τ = 1 := by
      apply WithConv.ofConv_injective
      refine MonoidAlgebra.algHom_ext (fun x ↦ ?_) (Subsingleton.elim _ _)
      rw [AlgHom.convOne_def]
      simp only [aug, τ, ψ, ψ0]
      simp
      erw [MonoidAlgebra.scalarTensorEquiv_tmul]
      rw [one_smul, MonoidAlgebra.mapAlgHom_single]
      erw [MonoidAlgebra.counit_single (R := F)]
      simp
    have hB : AlgHom.mapValue aug (BialgHom.mapDomain U.coordinateMap.hom τ) = 1 := by
      change BialgHom.mapDomain U.coordinateMap.hom (AlgHom.mapValue aug τ) = 1
      rw [hτ, map_one]
    have hinj : ∀ p : WithConv (D →ₐ[k] F), BialgHom.mapDomain U.coordinateMap.hom p = 1 → p = 1 := by
      intro p hp
      rw [← map_one (BialgHom.mapDomain U.coordinateMap.hom)] at hp
      apply WithConv.ofConv_injective
      refine AlgHom.ext fun y ↦ ?_
      obtain ⟨x, rfl⟩ := U.surjective y
      exact congrArg (fun q ↦ q.ofConv x) hp
    have h1 : AlgHom.mapValue aug z = 1 := hinj _ (by
      change AlgHom.mapValue aug (BialgHom.mapDomain U.coordinateMap.hom z) = 1
      rw [hzz, map_mul, map_mul, map_inv, map_mul, hA, hB]
      group)
    have hz1 := eq_one_of_mem_liuZTorusIdeal e aug haug z hz h1
    rw [hz1, map_one] at hzz
    exact mul_inv_eq_one.mp hzz.symm
  -- hence `g ∈ C_G(T_G) = T_G`, and `c`, the image of `g`, is a point of `T_ad`
  have hgT : g ∈ TauCeti.CommHopfAlgCat.quotientPointsSubgroup G U.definingIdeal
      (CommAlgCat.of k F) := by
    rwa [BialgHom.centralizerPointsSubgroup,
      Functoriality.centralizerHopfIdeal_eq_definingIdeal hred U] at hgC
  rw [TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro y hy
  rw [← hgc, BialgHom.mapDomain_apply]
  refine (TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hgT _ ?_
  rw [SplitMaximalTorus.mem_definingIdeal]
  have h := congrArg (fun f ↦ _root_.CommHopfAlgCat.Hom.hom f y)
    (liuTadToGad_comp (U := U) (hred := hred))
  simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at h
  change U.coordinateMap.hom (π.hom y) = 0
  rw [← h, (HopfIdeal.mem_kerOfSurjective _ _).mp hy, map_zero]

/-- **Liu v3, Lemma 11.1(2), p. 147: `T_ad` is a split maximal torus of `G_ad`**, of rank
`rank t`, identified with `G_m^{rank}` through `S ≅ T_ad` and the simple roots. -/
theorem liuTad_splitMaximal {m : ℕ} (e : PinnedSimplyConnectedOfType U hred t ht)
    (ν : Fin m → Fin t.rank) :
    ∃ S : SplitMaximalTorus k (liuGadAlgebra G) t.rank,
      S.definingIdeal = HopfIdeal.kerOfSurjective (liuTadToGad U hred).hom liuTadToGad_surjective := by
  let φ := liuSAdjointIso e ν ≪≫ liuSSimpleRootIso e ν
  let σ : liuGadAlgebra G ⟶ liuTorus (k := k) t.rank := liuTadToGad U hred ≫ φ.hom
  have hφ : Function.Bijective φ.hom.hom := ConcreteCategory.bijective_of_isIso φ.hom
  have hσ : Function.Surjective σ.hom := by
    rw [_root_.CommHopfAlgCat.hom_comp]
    exact hφ.2.comp liuTadToGad_surjective
  have hker : HopfIdeal.kerOfSurjective σ.hom hσ =
      HopfIdeal.kerOfSurjective (liuTadToGad U hred).hom liuTadToGad_surjective := by
    ext x
    rw [HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_kerOfSurjective,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
    exact map_eq_zero_iff _ hφ.1
  have hτ : φ.inv.hom.comp σ.hom = (liuTadToGad U hred).hom := by
    change (σ ≫ φ.inv).hom = _
    simp [σ]
  have hpts (F : Type u) [Field F] [IsAlgClosed F] [Algebra k F] :
      BialgHom.centralizerPointsSubgroup σ.hom (CommAlgCat.of k F) ≤
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup (liuGadAlgebra G)
          (HopfIdeal.kerOfSurjective σ.hom hσ) (CommAlgCat.of k F) := by
    rw [hker]
    refine le_trans ?_ (liuGad_centralizerPoints_le e F)
    have := BialgHom.centralizerHopfIdeal_comp_le σ.hom φ.inv.hom
    rw [hτ] at this
    exact TauCeti.CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ this _
  exact ⟨⟨σ, hσ, isMaximalTorus_baseChange_of_centralizerPoints_le σ hσ hpts⟩, hker⟩

end
end LiuV3

#print axioms LiuV3.mem_range_algebraMap_of_pow_eq_one
#print axioms LiuV3.single_sub_one_mem_liuZTorusIdeal
#print axioms LiuV3.pow_mem_actualRootLattice
#print axioms LiuV3.eq_one_of_mem_liuZTorusIdeal
#print axioms LiuV3.liuGad_centralizerPoints_le
#print axioms LiuV3.liuTad_splitMaximal
