/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphTorus
import Functoriality.LiuV3.CentralGraphCenter
import Functoriality.Group.RootSpaces.Centralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints

/-! # The torus `T_J` is self-centralizing (Liu v3, Lemma 11.1(1), p. 147)

Let `J = (G × T)/Z(G)` be the central enlargement and `S ⊆ J` the image of
`T_G × T`, where `T_G` is a split maximal torus of the reductive group `G`.
We show `C_J(S) = S` as closed subgroup schemes, in every characteristic.

*Proof on geometric points.* Lift `c ∈ C_J(S)(K)` to `(g, t) ∈ (G × T)(K)`.
The image of `t` lies in `S ⊆ C_J(S)`, so the image of `g` centralizes `S`,
hence `T_G`. Since `G → J` is a closed immersion, `g ∈ C_G(T_G) = T_G`
(`Functoriality.centralizerHopfIdeal_eq_definingIdeal`), so `c ∈ S(K)`.
The centralizer of a torus in the smooth group `J` is smooth, so its
geometric points determine it. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat WithConv
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k]
variable (G T : _root_.CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k G] [Algebra.FiniteType k T] [Coalgebra.IsCocomm k T]
variable (χ : T ⟶ centerAlgebra G)
variable {r : ℕ} (U : SplitMaximalTorus k G r)
local notation "J" => centralEnlargementAlgebra G T χ
local notation "π" => centralEnlargementProjection G T χ
local notation "jG" => centralEnlargementLeft G T χ
local notation "jT" => centralEnlargementRight G T χ

/-- The Hopf ideal of the torus `S = image(T_G × T) ⊆ J`. -/
abbrev centralEnlargementTorusIdeal : HopfIdeal k J :=
  HopfIdeal.kerOfSurjective (centralEnlargementTorusInclusion G T χ U).hom
    (centralEnlargementTorusInclusion_surjective G T χ U)

/-- A function vanishing on `S` restricts to zero on `T_G × T`. -/
theorem restriction_eq_zero_of_mem {x : J} (hx : x ∈ centralEnlargementTorusIdeal G T χ U) :
    (centralEnlargementTorusRestriction G T χ U).hom x = 0 := by
  rw [← centralEnlargementTorus_factor G T χ U, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply,
    (HopfIdeal.mem_kerOfSurjective _ _).mp hx, map_zero]

omit [Algebra.FiniteType k T] in
/-- Restriction to `T_G` of the restriction to `G`: `T_G → G → J`. -/
theorem coordinateMap_centralEnlargementLeft (x : J) :
    U.coordinateMap.hom ((jG).hom x) = Bialgebra.TensorProduct.projectLeft (R := k)
      ((centralEnlargementTorusRestriction G T χ U).hom x) := by
  change U.coordinateMap.hom (Bialgebra.TensorProduct.projectLeft ((π).hom x)) =
    Bialgebra.TensorProduct.projectLeft
      (Bialgebra.TensorProduct.map U.coordinateMap.hom (BialgHom.id k T) ((π).hom x))
  induction (π).hom x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

omit [Algebra.FiniteType k T] in
/-- Restriction to `T` factors through the restriction to `T_G × T`. -/
theorem centralEnlargementRight_eq (x : J) :
    (jT).hom x = Bialgebra.TensorProduct.projectRight (R := k)
      ((centralEnlargementTorusRestriction G T χ U).hom x) := by
  change Bialgebra.TensorProduct.projectRight ((π).hom x) = Bialgebra.TensorProduct.projectRight
      (Bialgebra.TensorProduct.map U.coordinateMap.hom (BialgHom.id k T) ((π).hom x))
  induction (π).hom x using TensorProduct.inductionOn with
  | tmul a b => simp [CoalgHomClass.counit_comp_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

variable {G T χ U} in
/-- A point of `J` whose lift lies in `T_G` (resp. comes from `T`) is a point of `S`. -/
theorem mem_torusPoints_of {A : CommAlgCat.{u} k} (a : WithConv (J →ₐ[k] A))
    (h : ∀ x : J, (centralEnlargementTorusRestriction G T χ U).hom x = 0 → a.ofConv x = 0) :
    a ∈ quotientPointsSubgroup J (centralEnlargementTorusIdeal G T χ U) A :=
  (mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun x hx ↦
    h x (restriction_eq_zero_of_mem G T χ U hx)

/-- **Geometric points of `C_J(S)` lie in `S`.** Here `K` is any algebraically
closed field over `k`; `G` is reductive and `Z(G) → T` is a closed immersion. -/
theorem centralizerPoints_le_torusPoints
    (hχ : Function.Surjective χ.hom)
    (hG : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (hT : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k T))
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] :
    BialgHom.centralizerPointsSubgroup (centralEnlargementTorusInclusion G T χ U).hom
        (CommAlgCat.of k K) ≤
      quotientPointsSubgroup J (centralEnlargementTorusIdeal G T χ U) (CommAlgCat.of k K) := by
  have : Algebra.FiniteType k J := centralEnlargement_finiteType G T χ
  have : Algebra.FiniteType k (productAlgebra G T) :=
    FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _
  have := centralEnlargementTorus_finiteType G T χ U
  have : Coalgebra.IsCocomm k (centralEnlargementTorusAlgebra G T χ U) :=
    ((centralEnlargementTorus_split G T χ U hT).torus k _).isCocomm k _
  intro c hc
  -- lift `c` to a point `x` of `G × T`
  have hft : (π).hom.toAlgHom.FiniteType :=
    RingHom.FiniteType.of_comp_finiteType (f := algebraMap k J)
      (g := (π).hom.toAlgHom.toRingHom) <| by
        rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
        exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨e, he⟩ :=
    AlgHom.surjective_comp_right_of_faithfullyFlat (K := K) (π).hom.toAlgHom hft
    (centralEnlargement_exact G T χ).faithfullyFlat c.ofConv
  let x : WithConv (productAlgebra G T →ₐ[k] K) := toConv e
  have hx : BialgHom.mapDomain (π).hom x = c := by
    rw [BialgHom.mapDomain_apply]
    exact congrArg toConv he
  have hdec := centralEnlargement_point_decomposition G T χ x
  rw [hx] at hdec
  set g := (TauCeti.AffineGroup.Product.pointsMulEquiv x).1
  set t := (TauCeti.AffineGroup.Product.pointsMulEquiv x).2
  -- the `T`-factor lies in `S`, hence in `C_J(S)`
  have htS : BialgHom.mapDomain (jT).hom t ∈
      quotientPointsSubgroup J (centralEnlargementTorusIdeal G T χ U) (CommAlgCat.of k K) :=
    mem_torusPoints_of _ fun y hy ↦ by
      rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
      change t.ofConv ((jT).hom y) = 0
      rw [centralEnlargementRight_eq G T χ U, hy, map_zero, map_zero]
  have hSC := quotientPointsSubgroup_le_of_le J
    (BialgHom.centralizerHopfIdeal_le_kerOfSurjective _
      (centralEnlargementTorusInclusion_surjective G T χ U)) (CommAlgCat.of k K)
  have hgC : BialgHom.mapDomain (jG).hom g ∈
      BialgHom.centralizerPointsSubgroup (centralEnlargementTorusInclusion G T χ U).hom
        (CommAlgCat.of k K) := by
    rw [eq_mul_inv_of_mul_eq hdec.symm]
    exact mul_mem hc (inv_mem (hSC htS))
  -- so it centralizes `T_G`, the restriction of `S` along `S → T_G`
  let ψ := (Bialgebra.TensorProduct.projectLeft (R := k)).comp
    (centralEnlargementTorusProjection G T χ U).hom
  have hψ : ψ.comp (centralEnlargementTorusInclusion G T χ U).hom =
      U.coordinateMap.hom.comp (jG).hom := by
    refine BialgHom.ext fun y ↦ ?_
    change Bialgebra.TensorProduct.projectLeft ((centralEnlargementTorusInclusion G T χ U ≫
      centralEnlargementTorusProjection G T χ U).hom y) = _
    rw [centralEnlargementTorus_factor, BialgHom.comp_apply, coordinateMap_centralEnlargementLeft]
  have hgC' := quotientPointsSubgroup_le_of_le J
    (BialgHom.centralizerHopfIdeal_comp_le (centralEnlargementTorusInclusion G T χ U).hom ψ)
    (CommAlgCat.of k K) hgC
  rw [hψ, mem_quotientPointsSubgroup_iff_toIdeal_le_ker, AlgHom.toRingHom_eq_coe,
    BialgHom.centralizerHopfIdeal_comp_le_ker_iff (jG).hom
      (centralEnlargementLeft_surjective G T χ hχ),
    Functoriality.centralizerHopfIdeal_eq_definingIdeal hG U]
    at hgC'
  -- hence `g ∈ C_G(T_G) = T_G`, and `c` is a point of `S`
  have hgS : BialgHom.mapDomain (jG).hom g ∈
      quotientPointsSubgroup J (centralEnlargementTorusIdeal G T χ U) (CommAlgCat.of k K) :=
    mem_torusPoints_of _ fun y hy ↦ by
      rw [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply]
      refine RingHom.mem_ker.mp (hgC' ?_)
      rw [HopfIdeal.mem_toIdeal, SplitMaximalTorus.mem_definingIdeal]
      change U.coordinateMap.hom ((jG).hom y) = 0
      rw [coordinateMap_centralEnlargementLeft G T χ U, hy, map_zero]
  rw [hdec]
  exact mul_mem hgS htS

/-- A commutative closed subgroup containing a diagonalizable subgroup lies in its
centralizer. Same statement and proof as `BialgHom.centralizerHopfIdeal_le_of_isCocomm`
in `Functoriality.Group.MaximalTorus.SplitCriterion`; that upstream module is not built in this
checkout (it imports the unbuilt `Functoriality.Group.RootSpaces.BorelDimension`), so it is not
imported. -/
private theorem centralizerHopfIdeal_le_of_isCocomm' {R : Type u} [Field R] {H : Type u}
    [CommRing H] [HopfAlgebra R H] {X : Type u} [CommGroup X]
    (σ : H →ₐc[R] MonoidAlgebra R X)
    {I : HopfIdeal R H} [Coalgebra.IsCocomm R (H ⧸ I.toIdeal)]
    (h : I.toIdeal ≤ RingHom.ker σ.toAlgHom.toRingHom) : σ.centralizerHopfIdeal ≤ I := by
  let q := Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal
  let σ' := Bialgebra.Quotient.liftBialgHom I.toIdeal σ h
  have hσ : σ'.comp q = σ := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..
  have key := (σ.centralizerHopfIdeal_le_ker_iff (toConv q.toAlgHom)).mpr fun B _ _ φ t ↦ by
    have h1 : BialgHom.mapDomain σ t = BialgHom.mapDomain q (BialgHom.mapDomain σ' t) := by
      rw [← hσ, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
    have h2 : AlgHom.mapValue φ (toConv q.toAlgHom) = BialgHom.mapDomain q (toConv φ) := by
      rw [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
    rw [h1, h2]
    exact (Commute.all _ _).map (BialgHom.mapDomain q)
  rw [← HopfIdeal.toIdeal_le_toIdeal]
  exact fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp (key hx)

/-- **Self-centralizing split tori are maximal on geometric fibres.** If the geometric points of
the centralizer of a closed split torus `σ : H → k[ℤ^n]` lie in the torus, then the torus is
maximal after base change to every algebraically closed field `F`: a torus containing `S_F`
is commutative, so its points centralize `S_F`, hence lie in `S_F`. -/
theorem isMaximalTorus_baseChange_of_centralizerPoints_le {H : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] {n : ℕ}
    (σ : H ⟶
      (DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin n)))).obj)
    (hσ : Function.Surjective σ.hom)
    (hpts : ∀ (F : Type u) [Field F] [IsAlgClosed F] [Algebra k F],
      BialgHom.centralizerPointsSubgroup σ.hom (CommAlgCat.of k F) ≤
        quotientPointsSubgroup H (HopfIdeal.kerOfSurjective σ.hom hσ) (CommAlgCat.of k F))
    (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] :
    HopfIdeal.IsMaximalTorus F (TauCeti.CommHopfAlgCat.baseChange (K := F) H)
      (baseChangeHopfIdeal (K := F) (HopfIdeal.kerOfSurjective σ.hom hσ)) := by
  -- the torus `S_F`, and the coordinate map `σ_F` of `S_F ⊆ J_F`
  let σF := σ.hom.monoidAlgebraBaseChange F
  have hbc : (baseChangeHopfIdeal (K := F) (HopfIdeal.kerOfSurjective σ.hom hσ)).toIdeal ≤
      RingHom.ker σF.toAlgHom.toRingHom := by
    rw [baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change σF (1 ⊗ₜ[k] x) = 0
    rw [BialgHom.monoidAlgebraBaseChange_tmul, (HopfIdeal.mem_kerOfSurjective _ _).mp hx,
      map_zero, smul_zero]
  have hS : torusCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.baseChange (K := F) (FiniteTypeCommHopfAlgCat.of k H))
      (baseChangeHopfIdeal (K := F) (HopfIdeal.kerOfSurjective σ.hom hσ))) := by
    have hq : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
        (FiniteTypeCommHopfAlgCat.of k H) (HopfIdeal.kerOfSurjective σ.hom hσ)) := by
      rw [splitTorusCommHopfAlgProperty_iff]
      exact ⟨n, ⟨ObjectProperty.isoMk _
        (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso σ hσ).symm⟩⟩
    exact (torusCommHopfAlgProperty F).prop_of_iso
      (ObjectProperty.isoMk _ (quotientBaseChangeIso (K := F) _).symm)
      ((hq.torus k _).baseChange F)
  rw [HopfIdeal.isMaximalTorus_iff]
  refine ⟨hS, fun I hI hle ↦ ?_⟩
  have : IsReduced (CommHopfAlgCat.quotient (baseChange (K := F) H) I) :=
    hI.geometricallyReduced.isReduced
  have : Coalgebra.IsCocomm F (CommHopfAlgCat.quotient (baseChange (K := F) H) I) := hI.isCocomm F _
  refine HopfIdeal.le_of_quotientPointsSubgroup_le (K := F) fun h hh ↦ ?_
  -- a geometric point `h` of a torus containing `S_F` centralizes `S_F`
  have hCI := centralizerHopfIdeal_le_of_isCocomm' σF (I := I) fun x hx ↦ hbc (hle hx)
  have hhC := (mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _ _ _).mp
    (quotientPointsSubgroup_le_of_le _ hCI _ hh)
  rw [AlgHom.toRingHom_eq_coe,
    BialgHom.centralizerHopfIdeal_le_ker_iff_comp_pointConjugationAlgHom_eq] at hhC
  -- so the corresponding `k`-point `g` of `J` lies in `C_J(S)`, hence in `S`
  let E := AlgHom.baseChangePointsMulEquiv (k := k) (K := F) (A := H) (R := F)
  have hEg : E (E.symm h) = h := E.apply_symm_apply h
  have hgC : E.symm h ∈ BialgHom.centralizerPointsSubgroup σ.hom (CommAlgCat.of k F) := by
    rw [BialgHom.mem_centralizerPointsSubgroup_iff_monoidAlgebraBaseChange_comp_eq, hEg]
    refine BialgHom.coe_toAlgHom_injective (AlgHom.ext fun x ↦ ?_)
    rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom] at hhC
    exact DFunLike.congr_fun hhC x
  have hgS := (mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (K := F) _ _).mp
    (hpts F hgC)
  rwa [hEg] at hgS

/-- **Liu v3, Lemma 11.1(1), p. 147: `T_J` is a split maximal torus of `J`.**
The image `S` of `T_G × T` in `J = (G × T)/Z(G)` is a split maximal torus, i.e. it is
maximal on every geometric fibre. Hypotheses: `G` reductive with split maximal torus `U`,
`T` a split torus, `Z(G) → T` a closed immersion; no restriction on the characteristic.
For semisimple `G` and `T = G_m^m` the rank is `r + m`:
`centralEnlargementTorus_splitMaximal_rank` (`Lemma11_1Rank.lean`). -/
theorem centralEnlargementTorus_splitMaximal (hχ : Function.Surjective χ.hom)
    (hG : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (hT : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k T)) :
    letI := centralEnlargement_finiteType G T χ
    ∃ (n : ℕ) (S : SplitMaximalTorus k J n),
      S.definingIdeal = centralEnlargementTorusIdeal G T χ U := by
  let := centralEnlargement_finiteType G T χ
  have := centralEnlargementTorus_finiteType G T χ U
  have hsplit := centralEnlargementTorus_split G T χ U hT
  rw [splitTorusCommHopfAlgProperty_iff] at hsplit
  obtain ⟨n, ⟨e⟩⟩ := hsplit
  let σ := centralEnlargementTorusInclusion G T χ U ≫ e.inv.hom
  have heinv : Function.Bijective e.inv.hom.hom := ConcreteCategory.bijective_of_isIso e.inv.hom
  have hσ : Function.Surjective σ.hom :=
    heinv.2.comp (centralEnlargementTorusInclusion_surjective G T χ U)
  have hker : HopfIdeal.kerOfSurjective σ.hom hσ = centralEnlargementTorusIdeal G T χ U := by
    ext x
    rw [HopfIdeal.mem_kerOfSurjective, HopfIdeal.mem_kerOfSurjective]
    exact map_eq_zero_iff _ heinv.1
  -- `C_J(σ) ⊆ C_J(S) = S` on geometric points
  have hτ : e.hom.hom.hom.comp σ.hom = (centralEnlargementTorusInclusion G T χ U).hom := by
    change (σ ≫ e.hom.hom).hom = _
    simp only [σ, Category.assoc, ObjectProperty.isoInv_hom_id_hom]
    rfl
  have hpts (F : Type u) [Field F] [IsAlgClosed F] [Algebra k F] :
      BialgHom.centralizerPointsSubgroup σ.hom (CommAlgCat.of k F) ≤
        quotientPointsSubgroup J (HopfIdeal.kerOfSurjective σ.hom hσ) (CommAlgCat.of k F) := by
    rw [hker]
    refine le_trans ?_ (centralizerPoints_le_torusPoints G T χ U hχ hG hT F)
    have := BialgHom.centralizerHopfIdeal_comp_le σ.hom e.hom.hom.hom
    rw [hτ] at this
    exact quotientPointsSubgroup_le_of_le _ this _
  exact ⟨n, ⟨σ, hσ, isMaximalTorus_baseChange_of_centralizerPoints_le σ hσ hpts⟩, hker⟩

end
end LiuV3

#print axioms LiuV3.centralizerPoints_le_torusPoints
#print axioms LiuV3.isMaximalTorus_baseChange_of_centralizerPoints_le
#print axioms LiuV3.centralEnlargementTorus_splitMaximal
