/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.AdeleRepartition
import Functoriality.LiuV3.RepartitionCharacters
import Mathlib.Topology.DenseEmbedding

/-!
# Rational additive frequencies of the global adele ring

For the actual global function field and its full adele ring, continuity
and triviality on F give bounded characters on repartitions. Density
detects nontrivial characters and extends the resulting equality
back to all adeles. These are the scalar rational frequencies used
in the Fourier step of Liu v3 Lemma 8.1.
-/

namespace LiuV3

open Functoriality TauCeti Topology
open scoped RestrictedProduct PlaceCompletionExtension

variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]

/-- A finite constant field has a nontrivial complex additive character. -/
theorem exists_nontrivial_constant_character [Finite k] : ∃ ψ : AddChar k ℂ, ψ ≠ 1 := by
  classical
  letI := Fintype.ofFinite k
  have hc : 1 < Fintype.card (AddChar k ℂ) := by
    rw [AddChar.card_eq]
    exact Fintype.one_lt_card
  letI := Fintype.one_lt_card_iff_nontrivial.mp hc
  exact exists_ne 1

/-- Every continuous additive character on the full adeles has finite
range: its restriction to the dense repartition space factors through
the finite constants. Continuity extends the closed finite range. -/
theorem finiteRange_adele_character (χ : AddChar (Adele k F) ℂ) (hc : Continuous χ) :
    (Set.range χ).Finite := by
  classical
  letI : Finite k := IsGlobalFunctionField.finite F
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_constant_character k
  let χr := χ.compAddMonoidHom (repartitionToAdele k F)
  obtain ⟨ℓ, hℓ, -⟩ := existsUnique_linearFunctional_of_addChar ψ hψ χr
  have hfin : (Set.range ψ).Finite := Set.finite_range _
  refine hfin.subset ?_
  rintro z ⟨a, rfl⟩
  refine (denseRange_repartitionToAdele k F).induction_on (p := fun a => χ a ∈ Set.range ψ)
    a (hfin.isClosed.preimage hc) ?_
  intro b
  exact ⟨ℓ b, (hℓ b).symm⟩

/-- The continuous character's kernel is open, because its range is finite. -/
theorem isOpen_adele_character_kernel (χ : AddChar (Adele k F) ℂ) (hc : Continuous χ) :
    IsOpen {a | χ a = 1} := by
  have hfin := finiteRange_adele_character k F χ hc
  have h : {a : Adele k F | χ a = 1} =
    χ ⁻¹' ((Set.range χ) \ {1})ᶜ := by
    ext a
    simp
  rw [h]
  exact (hfin.sdiff.isClosed.isOpen_compl).preimage hc

/-- A neighbourhood of zero contains an entire adele divisor box. -/
theorem exists_divisor_box_subset (U : Set (Adele k F)) (hU : U ∈ 𝓝 0) :
    ∃ D : Divisor k F, ∀ a : Adele k F,
      (∀ v : Place k F, a v ∈ v.completionPlace.filtration (-D.coeff v)) → a ∈ U := by
  classical
  obtain ⟨C, ⟨h0, hC, hCA⟩, hCU⟩ :=
    (RestrictedProduct.hasBasis_nhds_open_box
      (.of_forall fun v : Place k F => v.isOpen_completionPlace_integers)
      (0 : Adele k F)).mem_iff.mp hU
  have hbound (v : Place k F) :
      ∃ b : ℤ, (∀ y : v.Completion, y ∈ v.completionPlace.filtration b → y ∈ C v) ∧
        (C v = v.completionPlace.integers → b = 0) := by
    by_cases he : C v = v.completionPlace.integers
    · exact ⟨0, fun y hy => he ▸ (Place.mem_filtration_zero_iff _).mp hy, fun _ => rfl⟩
    · obtain ⟨b, hb⟩ := v.exists_forall_sub_mem_completionPlace_filtration_mem
        ((hC v).mem_nhds (h0 v))
      exact ⟨b, fun y hy => hb y (by simpa using hy), fun h => (he h).elim⟩
  choose b hb hb0 using hbound
  have hf : {v : Place k F | b v ≠ 0}.Finite := by
    refine (Filter.eventually_cofinite.mp hCA).subset ?_
    intro v hv
    exact fun he => hv (hb0 v he)
  let D : Divisor k F := Finsupp.onFinset hf.toFinset (fun v => -(b v)) (by
    intro v hv
    exact hf.mem_toFinset.mpr (fun h => hv (by simp [h])))
  refine ⟨D, fun a ha => hCU (RestrictedProduct.mem_box.mpr fun v => hb v (a v) ?_)⟩
  simpa [D, AlgebraicGeometry.WeilDivisor.coeff] using ha v

/-- Triviality on the diagonal and continuity imply boundedness of the
restriction to repartitions. -/
theorem bounded_repartition_of_continuous_adele_character
    (χ : AddChar (Adele k F) ℂ) (hc : Continuous χ)
    (hF : ∀ c : F, χ (algebraMap F (Adele k F) c) = 1) :
    ∃ D : Divisor k F, ∀ a ∈ submoduleOfAdeleFiltrationSupDiagonalRepartitions D,
      χ (repartitionToAdele k F a) = 1 := by
  obtain ⟨D, hD⟩ := exists_divisor_box_subset k F {a | χ a = 1}
    ((isOpen_adele_character_kernel k F χ hc).mem_nhds (χ.map_zero_eq_one))
  refine ⟨D, ?_⟩
  intro a ha
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp
    (mem_submoduleOfAdeleFiltrationSupDiagonalRepartitions_iff.mp ha)
  have hx' := adeleFiltration_le_repartitionSpace D hx
  have hy' := diagonalRepartitions_le_repartitionSpace
    (IsGlobalFunctionField.isFunctionField k F) hy
  have he : a = (⟨x, hx'⟩ : ↥(repartitionSpace k F)) + ⟨y, hy'⟩ := Subtype.ext hxy.symm
  have hxb : χ (repartitionToAdele k F ⟨x, hx'⟩) = 1 := by
    apply hD
    intro v
    rw [repartitionToAdele_apply, v.completionEmbedding_mem_filtration_iff]
    exact v.mem_filtration_iff.mpr (by simpa using mem_adeleFiltration_iff.mp hx v)
  obtain ⟨c, hc'⟩ := mem_diagonalRepartitions_iff.mp hy
  have hyb : repartitionToAdele k F ⟨y, hy'⟩ = algebraMap F (Adele k F) c := by
    apply RestrictedProduct.ext
    intro v
    rw [repartitionToAdele_apply, Adele.algebraMap_apply, v.algebraMap_completion]
    exact congrArg v.completionEmbedding (congrFun hc' v).symm
  rw [he, map_add, χ.map_add_eq_mul, hxb, hyb, hF, one_mul]

/-- Scalar rational-frequency classification for continuous additive
characters on the actual full adelic ring, trivial on the field. No
self-duality, dimension, or frequency hypothesis is assumed. -/
theorem adele_character_rational_frequency
    (ψ₀ χ : AddChar (Adele k F) ℂ)
    (hψc : Continuous ψ₀) (hχc : Continuous χ) (hψ₀ : ψ₀ ≠ 1)
    (hp : ∀ c : F, ψ₀ (algebraMap F (Adele k F) c) = 1)
    (hq : ∀ c : F, χ (algebraMap F (Adele k F) c) = 1) :
    ∃ c : F, ∀ a : Adele k F, χ a = ψ₀ (algebraMap F (Adele k F) c * a) := by
  classical
  letI : Finite k := IsGlobalFunctionField.finite F
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_constant_character k
  obtain ⟨D₀, hD₀⟩ := bounded_repartition_of_continuous_adele_character k F ψ₀ hψc hp
  obtain ⟨D, hD⟩ := bounded_repartition_of_continuous_adele_character k F χ hχc hq
  let ψr := ψ₀.compAddMonoidHom (repartitionToAdele k F)
  let χr := χ.compAddMonoidHom (repartitionToAdele k F)
  have hψr : ψr ≠ 1 := by
    intro hz
    apply hψ₀
    apply DFunLike.ext' 
    exact (denseRange_repartitionToAdele k F).equalizer hψc continuous_const
      (funext fun b => DFunLike.congr_fun hz b)
  obtain ⟨c, hc⟩ := repartitionCharacter_rational_frequency
    (IsGlobalFunctionField.isFunctionField k F) (IsGlobalFunctionField.isIntegrallyClosedIn k F)
    ψ hψ ψr χr hψr D₀ D hD₀ hD
  refine ⟨c, ?_⟩
  have he : (χ : Adele k F → ℂ) =
      fun a => ψ₀ (algebraMap F (Adele k F) c * a) :=
    (denseRange_repartitionToAdele k F).equalizer hχc
      (hψc.comp (continuous_const.mul continuous_id))
      (funext fun b => by
        have h := hc b
        change χ (repartitionToAdele k F b) =
          ψ₀ (repartitionToAdele k F (repartitionMul (IsGlobalFunctionField.isFunctionField k F) c b)) at h
        simpa only [Function.comp_apply, repartitionToAdele_mul] using h)
  exact congrFun he

end LiuV3

#print axioms LiuV3.exists_nontrivial_constant_character
#print axioms LiuV3.finiteRange_adele_character
#print axioms LiuV3.isOpen_adele_character_kernel
#print axioms LiuV3.exists_divisor_box_subset
#print axioms LiuV3.bounded_repartition_of_continuous_adele_character
#print axioms LiuV3.adele_character_rational_frequency
