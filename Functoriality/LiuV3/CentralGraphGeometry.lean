/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphQuotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.Connected.Product

/-! Geometric properties of the actual central quotient in Liu v3
Lemma 11.1, including nonreduced scheme kernels in positive characteristic. -/
namespace LiuV3
open CategoryTheory TauCeti
open scoped TensorProduct
universe u
variable {k : Type u} [Field k]
variable (G T : _root_.CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k G] [Algebra.FiniteType k T] [Coalgebra.IsCocomm k T]
variable (χ : T ⟶ centerAlgebra G)

/-- The quotient by the central graph is a central isogeny, because
the full scheme-theoretic center of a semisimple group is finite. -/
theorem centralEnlargement_isCentralIsogeny
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G)) :
    TauCeti.CommHopfAlgCat.IsCentralIsogeny (centralEnlargementProjection G T χ) := by
  have h := centralEnlargement_exact G T χ
  have hfinite : Module.Finite k (centerAlgebra G) := hG.moduleFinite_centerCoordinate
  refine ⟨h.isIsogeny_iff_moduleFinite.mpr hfinite, ?_⟩
  have heq : TauCeti.CommHopfAlgCat.kernelHopfIdeal (centralEnlargementProjection G T χ) =
      centralGraphIdeal G T χ :=
    h.kerOfSurjective_eq_kernelHopfIdeal.symm
  rw [heq]
  exact centralGraphIdeal_isCentral G T χ

/-- The actual quotient is smooth over the ground field in all
characteristics, even when the central graph is not reduced. -/
theorem centralEnlargement_smooth [Algebra.Smooth k G] [Algebra.Smooth k T] :
    Algebra.Smooth k (centralEnlargementAlgebra G T χ) := by
  letI : Algebra.FiniteType k (centralEnlargementAlgebra G T χ) :=
    centralEnlargement_finiteType G T χ
  letI : Algebra.Smooth G (G ⊗[k] T) := Algebra.Smooth.baseChange k T G
  letI : Algebra.Smooth k (productAlgebra G T) := Algebra.Smooth.comp k G _
  exact (smoothCommHopfAlgProperty_iff _).mp
    ((centralEnlargementProjection G T χ).hom.toAlgHom.smoothCommHopfAlgProperty_of_injective
      (centralEnlargement_exact G T χ).faithfullyFlat.injective)

/-- The actual quotient is geometrically connected. -/
theorem centralEnlargement_geometricallyConnected
    (hG : geometricallyConnectedCommHopfAlgProperty k G)
    (hT : geometricallyConnectedCommHopfAlgProperty k T) :
    geometricallyConnectedCommHopfAlgProperty k (centralEnlargementAlgebra G T χ) :=
  geometricallyConnectedCommHopfAlgProperty.of_injective
    (centralEnlargementProjection G T χ).hom.toAlgHom
    (centralEnlargement_exact G T χ).faithfullyFlat.injective
    (geometricallyConnectedCommHopfAlgProperty.tensorProduct G T hG hT)

end LiuV3

#print axioms LiuV3.centralEnlargement_isCentralIsogeny
#print axioms LiuV3.centralEnlargement_smooth
#print axioms LiuV3.centralEnlargement_geometricallyConnected
