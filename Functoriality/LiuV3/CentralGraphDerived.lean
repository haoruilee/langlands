/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphEmbeddings
import TauCeti.Algebra.AlgebraicGroup.Derived.Geometric
import TauCeti.Algebra.AlgebraicGroup.Derived.Image
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Product

/-! The derived group in Liu v3 Lemma 11.1(1). Use the intrinsic
algebraic-group meaning of a simple group: noncommutative, with no
nontrivial proper smooth geometrically connected normal subgroup.
The derived subgroup of such a smooth connected group is the whole
group, also in positive characteristic. Dominant images commute with
formation of the scheme-theoretic derived subgroup. -/

namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k]
variable (G T : _root_.CommHopfAlgCat.{u} k)

/-- Intrinsic simplicity of a noncommutative algebraic group. A split
simple group as in Liu's lemma is simple in this sense; the condition
does not assert the result about its derived group. -/
def IsSimpleAlgebraicGroup [Algebra.FiniteType k G] : Prop :=
  (¬ Coalgebra.IsCocomm k G) ∧
  ∀ I : HopfIdeal k G, I.IsNormal →
    Algebra.Smooth k (_root_.CommHopfAlgCat.quotient G I) →
    geometricallyConnectedCommHopfAlgProperty k (_root_.CommHopfAlgCat.quotient G I) →
    I = ⊥ ∨ I = HopfIdeal.augmentation k G

/-- A smooth geometrically connected simple algebraic group is perfect
as a group scheme, with no assumption about the characteristic. -/
theorem simple_derivedDefiningIdeal_eq_bot [Algebra.FiniteType k G]
    (hs : IsSimpleAlgebraicGroup G)
    (hsmooth : Algebra.Smooth k G)
    (hconn : geometricallyConnectedCommHopfAlgProperty k G) :
    TauCeti.CommHopfAlgCat.derivedDefiningIdeal (R := k) G = ⊥ := by
  rcases hs.2 (TauCeti.CommHopfAlgCat.derivedDefiningIdeal (R := k) G) (isNormal_derivedDefiningIdeal G)
      ((smoothCommHopfAlgProperty_iff _).mp
        ((smoothCommHopfAlgProperty_iff G).mpr hsmooth).derived)
      hconn.derived with h | h
  · exact h
  · exact False.elim (hs.1 ((derivedDefiningIdeal_eq_augmentation_iff_isCocomm G).mp h))

variable [Coalgebra.IsCocomm k T]

/-- The derived subgroup of a product of a perfect group and a
commutative group is its first factor, at the level of full Hopf
ideals. -/
theorem product_derivedDefiningIdeal_mem_iff
    (hG : TauCeti.CommHopfAlgCat.derivedDefiningIdeal (R := k) G = ⊥) (x : productAlgebra G T) :
    x ∈ TauCeti.CommHopfAlgCat.derivedDefiningIdeal (R := k) (productAlgebra G T) ↔
      Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := G) (H₂ := T) x = 0 := by
  constructor
  · intro hx
    have h := BialgHom.derivedDefiningIdeal_le_comap
      (Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := G) (H₂ := T)) hx
    rw [hG] at h
    exact HopfIdeal.mem_bot.mp (HopfIdeal.mem_comap.mp h)
  · intro hx
    have h := (_root_.CommHopfAlgCat.mem_kernelHopfIdeal_includeRight_iff G T).mpr hx
    exact (_root_.CommHopfAlgCat.Hom.kernelHopfIdeal_le_derivedDefiningIdeal
      (_root_.CommHopfAlgCat.includeRight G T)) h

variable (χ : T ⟶ centerAlgebra G)
local notation "J" => centralEnlargementAlgebra G T χ
local notation "π" => centralEnlargementProjection G T χ
local notation "jG" => centralEnlargementLeft G T χ

/-- The derived subgroup of the actual central graph quotient is the
image of the perfect factor G, by functoriality under the faithfully
flat projection. When G embeds it is exactly the original G. -/
theorem centralEnlargement_derivedDefiningIdeal
    (hχ : Function.Surjective χ.hom) (hG : TauCeti.CommHopfAlgCat.derivedDefiningIdeal (R := k) G = ⊥) :
    TauCeti.CommHopfAlgCat.derivedDefiningIdeal (R := k) J =
      HopfIdeal.kerOfSurjective (jG).hom (centralEnlargementLeft_surjective G T χ hχ) := by
  rw [← BialgHom.comap_derivedDefiningIdeal_of_injective (π).hom
    (centralEnlargement_exact G T χ).faithfullyFlat.injective]
  ext x
  rw [HopfIdeal.mem_comap,product_derivedDefiningIdeal_mem_iff G T hG,
    HopfIdeal.mem_kerOfSurjective]
  rfl

/-- For the simple G of the paper, its inclusion is the full derived
subgroup scheme of J. -/
def centralEnlargement_derivedIso [Algebra.FiniteType k G]
    (hχ : Function.Surjective χ.hom) (hs : IsSimpleAlgebraicGroup G)
    (hsmooth : Algebra.Smooth k G)
    (hconn : geometricallyConnectedCommHopfAlgProperty k G) :
    _root_.CommHopfAlgCat.quotient J (TauCeti.CommHopfAlgCat.derivedDefiningIdeal (R := k) J) ≅ G :=
  (jG).quotientIsoOfKerOfSurjectiveEq
    (centralEnlargementLeft_surjective G T χ hχ)
    (centralEnlargement_derivedDefiningIdeal G T χ hχ
      (simple_derivedDefiningIdeal_eq_bot G hs hsmooth hconn)).symm

/-- The isomorphism of derived groups recovers the original inclusion. -/
theorem centralEnlargement_derivedIso_comp [Algebra.FiniteType k G]
    (hχ : Function.Surjective χ.hom) (hs : IsSimpleAlgebraicGroup G)
    (hsmooth : Algebra.Smooth k G)
    (hconn : geometricallyConnectedCommHopfAlgProperty k G) :
    _root_.CommHopfAlgCat.mkQuotient J (TauCeti.CommHopfAlgCat.derivedDefiningIdeal (R := k) J) ≫
      (centralEnlargement_derivedIso G T χ hχ hs hsmooth hconn).hom = jG :=
  _root_.CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom _ _ _

end
end LiuV3

#print axioms LiuV3.simple_derivedDefiningIdeal_eq_bot
#print axioms LiuV3.product_derivedDefiningIdeal_mem_iff
#print axioms LiuV3.centralEnlargement_derivedDefiningIdeal
#print axioms LiuV3.centralEnlargement_derivedIso
#print axioms LiuV3.centralEnlargement_derivedIso_comp
