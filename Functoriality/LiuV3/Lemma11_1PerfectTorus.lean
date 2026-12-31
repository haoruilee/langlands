/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1PerfectRoot

/-! # Liu v3, Lemma 11.1(1), p. 147: a subgroup containing the root groups contains `T`

Let `J` be a closed subgroup of `G` that contains every root group `x_α(𝔾ₐ)` of a system of root
groups (upstream `TauCeti.SplitMaximalTorus.RootGroups`). By the `SL₂` relation
`x_α(c - 1) x_{-α}(1) = x_{-α}(c⁻¹) α^∨(c) x_α(1 - c⁻¹)`, `J` contains every coroot `α^∨(𝔾ₘ)`.
If the coroots detect characters (`⟨χ, α^∨⟩ = 0` for all `α` forces `χ = 0`; this holds for
semisimple `G`), the product map `𝔾ₘ^Φ → T`, `(c_α) ↦ ∏ α^∨(c_α)`, is dual to an injective map
`k[X^*(T)] → k[ℤ^Φ]`, so `J ⊇ T`. Any field. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat TauCeti.AdditiveGroup WithConv
universe u v
noncomputable section
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G] {r : ℕ}
  {T : SplitMaximalTorus k G r} {ι Y : Type*} [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P) {J : HopfIdeal k G}

/-- If `J ⊇ x_α(𝔾ₐ)`, the points `x_α(a)` lie in `J`. -/
theorem rootPoints_mem {i : ι} (hJ : ∀ f ∈ J, (D.rootHom i).hom f = 0) (A : Type v) [CommRing A]
    [Algebra k A] (a : A) :
    D.rootPoints i (.ofAdd a) ∈ quotientPointsSubgroup G J (CommAlgCat.of k A) := by
  rw [mem_quotientPointsSubgroup_iff]
  intro f hf
  rw [D.rootPoints_ofAdd, BialgHom.mapDomain_apply_apply, hJ f hf, map_zero]

/-- If `J ⊇ x_{±α}(𝔾ₐ)`, the points `α^∨(c)` lie in `J` (the `SL₂` relation). -/
theorem corootPoints_mem {i : ι} (hJ : ∀ f ∈ J, (D.rootHom i).hom f = 0)
    (hJ' : ∀ f ∈ J, (D.rootHom (P.reflectionPerm i i)).hom f = 0) (A : Type v) [CommRing A]
    [Algebra k A] (c : Aˣ) :
    T.corootPoints P i c ∈ quotientPointsSubgroup G J (CommAlgCat.of k A) := by
  have e := D.rootPoints_mul_opposite i ((c : A) - 1) 1 c (by ring)
  rw [eq_inv_mul_of_mul_eq (eq_mul_inv_of_mul_eq e.symm)]
  have hx := fun a ↦ rootPoints_mem D hJ A a
  have hy := fun a ↦ rootPoints_mem D hJ' A a
  exact mul_mem (inv_mem (hy _)) (mul_mem (mul_mem (hx _) (hy _)) (inv_mem (hx _)))

private theorem prod_ofAdd_single_zpow {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℤ) :
    ∏ i, (Multiplicative.ofAdd (Pi.single i 1) : Multiplicative (ι → ℤ)) ^ n i = .ofAdd n := by
  apply Multiplicative.toAdd.injective
  ext j
  simp [toAdd_prod, Finset.sum_apply, Pi.single_apply]

/-- **A closed subgroup containing all root groups contains the torus**, if the coroots detect
characters: `⟨χ, α^∨⟩ = 0` for every root `α` implies `χ = 0`. -/
theorem le_definingIdeal_of_rootHom [Fintype ι] (hJ : ∀ i, ∀ f ∈ J, (D.rootHom i).hom f = 0)
    (hP : ∀ χ, (∀ i, P.toLinearMap χ (P.coroot i) = 0) → χ = 0) : J ≤ T.definingIdeal := by
  classical
  let Λ := Multiplicative (ι → ℤ)
  let B := MonoidAlgebra k Λ
  let π := T.coordinateMap.hom
  -- the coordinate unit `e_i` of `B` and the cocharacter `ψ_i : χ ↦ ⟨χ, α_i^∨⟩`
  let e (i : ι) : Bˣ := Units.map (MonoidAlgebra.of k Λ) (toUnits (.ofAdd (Pi.single i 1)))
  let ψ (i : ι) := P.toLinearMap.coweightCocharacter (P.coroot i)
  let ρ (i : ι) := DiagonalizableGroup.pointsMulEquiv (R := k)
    (DiagonalizableGroup.cocharPoints (R := k) (ψ i)
      ((DiagonalizableGroup.pointsMulEquiv (R := k)).symm (zpowersHom Bˣ (e i))))
  -- the subgroup of characters whose point of `T` lies in `J`
  let S : Subgroup (Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Bˣ) :=
    (quotientPointsSubgroup G J (CommAlgCat.of k B) : Subgroup (WithConv (G →ₐ[k] B))).comap
      ((BialgHom.mapDomain (A := B) π).comp
        (DiagonalizableGroup.pointsMulEquiv (R := k) (A := B)).symm.toMonoidHom)
  have hρ (i : ι) : ρ i ∈ S := by
    simp only [S, ρ, Subgroup.mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    rw [← BialgHom.pointsHom_cocharacter]
    exact corootPoints_mem D (hJ i) (hJ _) B (e i)
  have hmem := Subgroup.prod_mem S (t := Finset.univ) fun i _ ↦ hρ i
  -- the product `∏ ρ_i` is the point `χ ↦ (⟨χ, α_i^∨⟩)_i` of `T` with values in `k[ℤ^ι]`
  let φ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Λ :=
    { toFun := fun χ ↦ .ofAdd fun i ↦ P.toLinearMap χ.toAdd (P.coroot i)
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp only [toAdd_mul, map_add, LinearMap.add_apply]; rfl }
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_one φ).2 fun χ h ↦ ?_
    exact hP χ.toAdd fun i ↦ congrFun (congrArg Multiplicative.toAdd h) i
  have hpt : ((DiagonalizableGroup.pointsMulEquiv (R := k)).symm (∏ i, ρ i)).ofConv =
      MonoidAlgebra.mapDomainAlgHom k k φ := by
    have hval (χ) : (∏ i, ρ i) χ = Units.map (MonoidAlgebra.of k Λ) (toUnits (φ χ)) := by
      rw [_root_.prod_apply]
      have (i : ι) : ρ i χ = e i ^ P.toLinearMap χ.toAdd (P.coroot i) := by
        rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom,
          LinearMap.pairing_coweightCocharacter]
      simp only [this, e, ← map_zpow, ← map_prod]
      exact congrArg _ (congrArg _ (prod_ofAdd_single_zpow _))
    refine MonoidAlgebra.algHom_ext (fun χ ↦ ?_) (Subsingleton.elim _ _)
    rw [DiagonalizableGroup.pointsMulEquiv_symm_apply, ofConv_toConv,
      DiagonalizableGroup.point_single_one, hval]
    simp only [Units.coe_map]
    simp [Λ, B]
  intro f hf
  rw [T.mem_definingIdeal]
  have h0 := (mem_quotientPointsSubgroup_iff _ _ _ _).1 hmem f hf
  change ((DiagonalizableGroup.pointsMulEquiv (R := k)).symm (∏ i, ρ i)).ofConv (π f) = 0 at h0
  rw [hpt] at h0
  exact MonoidAlgebra.mapDomain_injective hφ (h0.trans (map_zero (MonoidAlgebra.mapDomainAlgHom k k φ)).symm)

end
end LiuV3

#print axioms LiuV3.rootPoints_mem
#print axioms LiuV3.corootPoints_mem
#print axioms LiuV3.le_definingIdeal_of_rootHom
