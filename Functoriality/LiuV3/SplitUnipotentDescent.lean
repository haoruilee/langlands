/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.Group.ZExtension.HilbertNinety
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
import TauCeti.RingTheory.Flat.Amitsur.Basic

/-!
# Affine split-unipotent descent (Liu v3, Lemma 8.1, prerequisite)
The fppf cocycles of Ga are coboundaries by additive Amitsur exactness.
Triviality of fppf descent cocycles is stable under extensions of
actual affine group schemes. A finite series of Ga quotients therefore
gives trivial cocycles over any affine base, and faithfully flat
quotient maps with this kernel are surjective on points over any
base algebra, including F and A. The property of being split is a
series of scheme-theoretic exact sequences, not an assumed lift.
-/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality
open Algebra.TensorProduct TensorProduct WithConv
open scoped TensorProduct

universe u
variable {F : Type u} [CommRing F]

section Ga
variable {R C : Type u} [CommRing R] [CommRing C]
variable [Algebra F R] [Algebra F C] [Algebra R C] [IsScalarTower F R C]
variable [Module.FaithfullyFlat R C]

/-- Every faithfully flat descent cocycle of the actual Ga group scheme is
a coboundary, using the scalar additive Amitsur theorem. -/
theorem ga_isDescentCoboundary
    (n : WithConv (SymmetricAlgebra F F →ₐ[F] C ⊗[R] C))
    (hn : IsDescentCocycle n) : IsDescentCoboundary n := by
  let c := Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv n)
  have hc : Algebra.TensorProduct.map (.id R C)
        (Algebra.TensorProduct.includeLeft : C →ₐ[R] C ⊗[R] C) c +
        (1 : C) ⊗ₜ[R] c =
      Algebra.TensorProduct.map (.id R C)
        (Algebra.TensorProduct.includeRight : C →ₐ[R] C ⊗[R] C) c := by
    unfold IsDescentCocycle at hn
    have h := congrArg (fun x => Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv x)) hn
    simp only [map_mul] at h
    change (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue (coproj₁₂ F R C) n)).toAdd +
      (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue (coproj₂₃ F R C) n)).toAdd =
      (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue (coproj₁₃ F R C) n)).toAdd at h
    simp only [AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue] at h
    exact h
  obtain ⟨b, hb⟩ := TauCeti.Amitsur.exists_tmul_one_sub_one_tmul_eq hc
  refine ⟨(AdditiveGroup.gaPointsMulEquiv (R := F) (A := C)).symm (Multiplicative.ofAdd b), ?_⟩
  apply (AdditiveGroup.gaPointsMulEquiv (R := F) (A := C ⊗[R] C)).injective
  apply Multiplicative.toAdd.injective
  rw [map_mul, map_inv]
  change c = (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue (coprojLeft F R C)
      (AdditiveGroup.gaPointsMulEquiv.symm (Multiplicative.ofAdd b)))).toAdd -
    (AdditiveGroup.gaPointsMulEquiv (AlgHom.mapValue (coprojRight F R C)
      (AdditiveGroup.gaPointsMulEquiv.symm (Multiplicative.ofAdd b)))).toAdd
  rw [AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue, AdditiveGroup.toAdd_gaPointsMulEquiv_mapValue,
    MulEquiv.apply_symm_apply]
  change c = b ⊗ₜ[R] 1 - 1 ⊗ₜ[R] b
  exact hb.symm

end Ga

/-- Every descent cocycle over any faithfully flat affine cover is trivial. -/
def HasTrivialDescentCocycles (H : _root_.CommHopfAlgCat.{u} F) : Prop :=
  ∀ (R C : Type u) [CommRing R] [CommRing C] [Algebra F R] [Algebra F C]
    [Algebra R C] [IsScalarTower F R C] [Module.FaithfullyFlat R C]
    (n : WithConv (H →ₐ[F] C ⊗[R] C)), IsDescentCocycle n → IsDescentCoboundary n

/-- The actual additive group has trivial descent cocycles. -/
theorem hasTrivialDescentCocycles_ga :
    HasTrivialDescentCocycles (_root_.CommHopfAlgCat.of F (SymmetricAlgebra F F)) := by
  intro R C _ _ _ _ _ _ _ n hn
  exact ga_isDescentCoboundary n hn

private theorem twist_cancellation {G : Type*} [Group G] (a b c d e : G) :
    a⁻¹ * b * c * (c⁻¹ * d * e) = a⁻¹ * (b * d) * e := by group

section Twist
variable {R C H : Type u} [CommRing R] [CommRing C] [CommRing H]
variable [Algebra F R] [Algebra F C] [Algebra R C] [IsScalarTower F R C]
variable [HopfAlgebra F H]

/-- Changing a trivialization twists a cocycle by s₁⁻¹ n s₂. -/
theorem twist_isDescentCocycle
    (n : WithConv (H →ₐ[F] C ⊗[R] C)) (s : WithConv (H →ₐ[F] C))
    (hn : IsDescentCocycle n) :
    IsDescentCocycle ((AlgHom.mapValue (coprojLeft F R C) s)⁻¹ *
      n * AlgHom.mapValue (coprojRight F R C) s) := by
  have h₁ : (coproj₁₂ F R C).comp (coprojLeft F R C) = (coproj₁₃ F R C).comp (coprojLeft F R C) := by ext c; simp
  have h₂ : (coproj₁₂ F R C).comp (coprojRight F R C) = (coproj₂₃ F R C).comp (coprojLeft F R C) := by ext c; simp
  have h₃ : (coproj₂₃ F R C).comp (coprojRight F R C) = (coproj₁₃ F R C).comp (coprojRight F R C) := by ext c; simp
  unfold IsDescentCocycle at hn ⊢
  simp only [map_mul, map_inv, AlgHom.mapValue_mapValue, h₁, h₂, h₃]
  rw [← hn]
  exact twist_cancellation _ _ _ _ _
end Twist

/-- Triviality of descent cocycles descends along an isomorphism. -/
theorem HasTrivialDescentCocycles.of_iso {G H : _root_.CommHopfAlgCat.{u} F}
    (hG : HasTrivialDescentCocycles G) (e : H ≅ G) :
    HasTrivialDescentCocycles H := by
  intro R C _ _ _ _ _ _ _ n hn
  have hc := hG R C (BialgHom.mapDomain e.inv.hom n) (hn.mapDomain e.inv.hom)
  have hh := hc.mapDomain e.hom.hom
  have he : BialgHom.mapDomain e.hom.hom (BialgHom.mapDomain e.inv.hom n) = n := by
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
      ← _root_.CommHopfAlgCat.hom_comp, Iso.hom_inv_id]
    change BialgHom.mapDomain (BialgHom.id F H) n = n
    rw [BialgHom.mapDomain_id, MonoidHom.id_apply]
  rwa [he] at hh

/-- Any extension of two groups with trivial descent cocycles also has
trivial descent cocycles. The proof uses exactness on all algebra-valued
points after lifting a coboundary of the quotient, then a cocycle in
the actual kernel. -/
theorem hasTrivialDescentCocycles_extension
    {M E N : _root_.CommHopfAlgCat.{u} F} {p : M ⟶ E} {i : E ⟶ N}
    (h : IsShortExact p i) (hM : HasTrivialDescentCocycles M)
    (hN : HasTrivialDescentCocycles N) : HasTrivialDescentCocycles E := by
  intro R C _ _ _ _ _ _ _ n hn
  obtain ⟨m, hm⟩ := hM R C (BialgHom.mapDomain p.hom n) (hn.mapDomain p.hom)
  have hsurj := Functoriality.mapDomain_surjective_of_isShortExact C h
    (fun D _ _ _ _ _ z hz => hN C D z hz)
  obtain ⟨s, hs⟩ := hsurj m
  let w := (AlgHom.mapValue (coprojLeft F R C) s)⁻¹ * n * AlgHom.mapValue (coprojRight F R C) s
  have hw : w ∈ (BialgHom.mapDomain (A := C ⊗[R] C) p.hom).ker := by
    rw [MonoidHom.mem_ker]
    dsimp [w]
    rw [map_mul, map_mul, map_inv, BialgHom.mapDomain_mapValue_apply,
      BialgHom.mapDomain_mapValue_apply, hs, hm]
    group
  obtain ⟨z, hz⟩ : ∃ z : WithConv (N →ₐ[F] C ⊗[R] C),
      BialgHom.mapDomain i.hom z = w :=
    (h.ker_mapPointsFunctor_app_eq_range (CommAlgCat.of F (C ⊗[R] C))).le hw
  have hzcoc : IsDescentCocycle z :=
    .of_mapDomain h.surjective (hz ▸ twist_isDescentCocycle n s hn)
  obtain ⟨b, hb⟩ := hN R C z hzcoc
  refine ⟨s * BialgHom.mapDomain i.hom b, ?_⟩
  calc
    n = AlgHom.mapValue (coprojLeft F R C) s * w * (AlgHom.mapValue (coprojRight F R C) s)⁻¹ := by
        dsimp [w]
        group
    _ = AlgHom.mapValue (coprojLeft F R C) (s * BialgHom.mapDomain i.hom b) *
        (AlgHom.mapValue (coprojRight F R C) (s * BialgHom.mapDomain i.hom b))⁻¹ := by
      rw [← hz, hb, map_mul, map_inv, BialgHom.mapDomain_mapValue_apply,
        BialgHom.mapDomain_mapValue_apply]
      simp only [map_mul, map_inv]
      group

/-- A filtration by actual Ga quotients, including the trivial group,
is the defining scheme-theoretic split-unipotence condition used here. -/
inductive SplitGaFiltered : _root_.CommHopfAlgCat.{u} F → Prop
  | trivial : SplitGaFiltered (_root_.CommHopfAlgCat.of F F)
  | ga : SplitGaFiltered (_root_.CommHopfAlgCat.of F (SymmetricAlgebra F F))
  | ofIso {G H} : SplitGaFiltered G → (H ≅ G) → SplitGaFiltered H
  | extension {M E N} {p : M ⟶ E} {i : E ⟶ N} :
      IsShortExact p i → SplitGaFiltered M → SplitGaFiltered N → SplitGaFiltered E

/-- The trivial group has trivial descent cocycles. -/
theorem hasTrivialDescentCocycles_trivial :
    HasTrivialDescentCocycles (_root_.CommHopfAlgCat.of F F) := by
  intro R C _ _ _ _ _ _ _ n hn
  have he : n = 1 := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    exact (n.ofConv.commutes x).trans ((1 : WithConv (F →ₐ[F] C ⊗[R] C)).ofConv.commutes x).symm
  exact ⟨1, by rw [he, map_one, map_one, inv_one, mul_one]⟩

/-- No cohomological vanishing is assumed in splitness: it follows by
induction on the exact-series construction. -/
theorem SplitGaFiltered.hasTrivialDescentCocycles {H : _root_.CommHopfAlgCat.{u} F}
    (h : SplitGaFiltered H) : HasTrivialDescentCocycles H := by
  induction h with
  | trivial => exact hasTrivialDescentCocycles_trivial
  | ga => exact hasTrivialDescentCocycles_ga
  | ofIso _ e ih => exact ih.of_iso e
  | extension h _ _ ihM ihN => exact hasTrivialDescentCocycles_extension h ihM ihN

/-- A kernel with proved trivial descent cocycles lifts every algebra-valued point. -/
theorem mapDomain_surjective_of_trivialDescent_kernel
    {M E N : _root_.CommHopfAlgCat.{u} F} {p : M ⟶ E} {i : E ⟶ N}
    (R : Type u) [CommRing R] [Algebra F R] (h : IsShortExact p i)
    (hN : HasTrivialDescentCocycles N) :
    Function.Surjective (BialgHom.mapDomain (A := R) p.hom) :=
  Functoriality.mapDomain_surjective_of_isShortExact R h
    (fun C _ _ _ _ _ n hn => hN R C n hn)

/-- Split Ga-filtered kernels lift arbitrary algebra-valued points,
in particular F-rational and adelic points, without an extra
surjectivity assumption on rational points. -/
theorem mapDomain_surjective_of_splitGaFiltered_kernel
    {M E N : _root_.CommHopfAlgCat.{u} F} {p : M ⟶ E} {i : E ⟶ N}
    (R : Type u) [CommRing R] [Algebra F R] (h : IsShortExact p i)
    (hN : SplitGaFiltered N) :
    Function.Surjective (BialgHom.mapDomain (A := R) p.hom) :=
  mapDomain_surjective_of_trivialDescent_kernel R h hN.hasTrivialDescentCocycles

/-- A quotient by a split Ga-filtered kernel has an actual scheme section
(as a morphism of schemes, not necessarily a group homomorphism).
Apply lifting to the universal point of the affine quotient. -/
theorem exists_splitGaFiltered_quotient_section
    {M E N : _root_.CommHopfAlgCat.{u} F} {p : M ⟶ E} {i : E ⟶ N}
    (h : IsShortExact p i) (hN : SplitGaFiltered N) :
    ∃ s : E →ₐ[F] M, s.comp p.hom.toAlgHom = AlgHom.id F M := by
  obtain ⟨s, hs⟩ := mapDomain_surjective_of_splitGaFiltered_kernel (R := M) h hN
    (toConv (AlgHom.id F M))
  exact ⟨s.ofConv, congrArg WithConv.ofConv hs⟩

end LiuV3

#print axioms LiuV3.ga_isDescentCoboundary
#print axioms LiuV3.hasTrivialDescentCocycles_ga
#print axioms LiuV3.twist_isDescentCocycle
#print axioms LiuV3.HasTrivialDescentCocycles.of_iso
#print axioms LiuV3.hasTrivialDescentCocycles_extension
#print axioms LiuV3.mapDomain_surjective_of_trivialDescent_kernel

#print axioms LiuV3.SplitGaFiltered.hasTrivialDescentCocycles
#print axioms LiuV3.mapDomain_surjective_of_splitGaFiltered_kernel

#print axioms LiuV3.exists_splitGaFiltered_quotient_section
