/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphGeometry
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.RepresentableQuotient
import TauCeti.Algebra.AlgebraicGroup.Reductive.Isogeny
import TauCeti.Algebra.AlgebraicGroup.Reductive.Product
import TauCeti.Algebra.AlgebraicGroup.Torus.Quotient
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
import TauCeti.RingTheory.Finiteness.Comp
import Mathlib.RingTheory.TensorProduct.Finite
set_option maxHeartbeats 800000

/-! Reductivity of the central graph enlargement in arbitrary
characteristic. The quotient is isogenous to the product of the
adjoint quotient of G and the quotient of the supplementary torus
by the embedded center. This avoids any characteristic-zero descent
of reductivity and includes inseparable isogenies. -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
open scoped TensorProduct
universe u
noncomputable section
variable {k : Type u} [Field k]
variable (G T : _root_.CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k G] [Algebra.FiniteType k T] [Coalgebra.IsCocomm k T]
variable (χ : T ⟶ centerAlgebra G) (hχ : Function.Surjective χ.hom)

/-- The quotient of T by the embedded center, with its actual
(nonreduced if necessary) scheme-theoretic kernel. -/
def torusGraphKernelIdeal : HopfIdeal k T :=
  HopfIdeal.kerOfSurjective χ.hom hχ

def torusGraphKernelNormal : (torusGraphKernelIdeal G T χ hχ).IsNormal :=
  HopfIdeal.isNormal_of_isCocomm _

def torusGraphQuotient : _root_.CommHopfAlgCat.{u} k :=
  coinvariants (torusGraphKernelNormal G T χ hχ)

def torusGraphQuotientProjection : torusGraphQuotient G T χ hχ ⟶ T :=
  coinvariantsι (torusGraphKernelNormal G T χ hχ)

theorem torusGraphQuotient_finiteType : Algebra.FiniteType k (torusGraphQuotient G T χ hχ) :=
  (torusGraphKernelNormal G T χ hχ).finiteType_coinvariants

theorem torusGraphQuotient_exact :
    IsShortExact (torusGraphQuotientProjection G T χ hχ) χ := by
  refine ⟨faithfullyFlat_coinvariantsι (torusGraphKernelNormal G T χ hχ),hχ,?_⟩
  have hk : kernelHopfIdeal (torusGraphQuotientProjection G T χ hχ) =
      torusGraphKernelIdeal G T χ hχ :=
    kernelHopfIdeal_coinvariantsι (torusGraphKernelNormal G T χ hχ)
  rw [hk,torusGraphKernelIdeal,HopfIdeal.kerOfSurjective_toIdeal]
  rfl

variable (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))

include hG in
theorem torusGraphQuotient_isIsogeny :
    IsIsogeny (torusGraphQuotientProjection G T χ hχ) :=
  (torusGraphQuotient_exact G T χ hχ).isIsogeny_iff_moduleFinite.mpr
    hG.moduleFinite_centerCoordinate

abbrev graphAdjoint := (FiniteTypeCommHopfAlgCat.of k G).centerQuotient.obj

/-- The map from G × T to the product of the two quotients. -/
def graphProductQuotient :
    productAlgebra (graphAdjoint G) (torusGraphQuotient G T χ hχ) ⟶ productAlgebra G T :=
  _root_.CommHopfAlgCat.ofHom
    (Bialgebra.TensorProduct.map (FiniteTypeCommHopfAlgCat.of k G).centerQuotientι.hom
      (torusGraphQuotientProjection G T χ hχ).hom)

include hG in
theorem graphProductQuotient_isIsogeny :
    IsIsogeny (graphProductQuotient G T χ hχ) := by
  let f := (FiniteTypeCommHopfAlgCat.of k G).centerQuotientι
  let g := torusGraphQuotientProjection G T χ hχ
  have hf := hG.isCentralIsogeny_centerQuotientι.isIsogeny
  have hg := torusGraphQuotient_isIsogeny G T χ hχ hG
  refine (isIsogeny_iff _).mpr ⟨?_,?_⟩
  · change (Algebra.TensorProduct.map f.hom.toAlgHom g.hom.toAlgHom).toRingHom.Finite
    exact RingHom.Finite.tensorProductMap hf.finite hg.finite
  · change (Algebra.TensorProduct.map f.hom.toAlgHom g.hom.toAlgHom).toRingHom.FaithfullyFlat
    exact RingHom.FaithfullyFlat.tensorProductMap hf.faithfullyFlat hg.faithfullyFlat

/-- The graph is killed by the product of the two quotient maps. -/
theorem graphProductQuotient_kills_graph :
    kernelHopfIdeal (graphProductQuotient G T χ hχ) ≤ centralGraphIdeal G T χ := by
  rw [← HopfIdeal.toIdeal_le_toIdeal, centralGraphIdeal, HopfIdeal.kerOfSurjective_toIdeal]
  apply (comp_eq_unit_comp_counit_iff _ _).mp
  let f := (FiniteTypeCommHopfAlgCat.of k G).centerQuotientι
  let ε := _root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)
  have hf : IsShortExact f ε := by
    refine ⟨(FiniteTypeCommHopfAlgCat.of k G).faithfullyFlat_centerQuotientι,
      _root_.CommHopfAlgCat.mkQuotient_surjective G _,?_⟩
    rw [_root_.CommHopfAlgCat.mkQuotient_ker,
      (FiniteTypeCommHopfAlgCat.of k G).kernelHopfIdeal_centerQuotientι_eq]
    rfl
  have hleft (x : graphAdjoint G) :
      ε.hom (f.hom x) = algebraMap k (centerAlgebra G) (Coalgebra.counit (R := k) x) :=
    congrArg (fun a : graphAdjoint G ⟶ centerAlgebra G => a.hom x)
      hf.comp_eq_unit_comp_counit
  have hright (y : torusGraphQuotient G T χ hχ) :
      χ.hom ((torusGraphQuotientProjection G T χ hχ).hom y) =
        algebraMap k (centerAlgebra G) (Coalgebra.counit (R := k) y) :=
    congrArg (fun a : torusGraphQuotient G T χ hχ ⟶ centerAlgebra G => a.hom y)
      (torusGraphQuotient_exact G T χ hχ).comp_eq_unit_comp_counit
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change (centralGraphMap G T χ).hom
      ((Bialgebra.TensorProduct.map f.hom (torusGraphQuotientProjection G T χ hχ).hom)
        (x ⊗ₜ[k] y)) = _
    rw [Bialgebra.TensorProduct.map_tmul,centralGraphMap,_root_.CommHopfAlgCat.tensorProductDesc_apply_tmul,hleft,hright,
      ← map_mul]
    simp [Bialgebra.unitBialgHom, smul_eq_mul, mul_comm]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

/-- The product quotient factors through the graph quotient J. -/
def graphReductiveCoverMap :
    productAlgebra (graphAdjoint G) (torusGraphQuotient G T χ hχ) ⟶ centralEnlargementAlgebra G T χ :=
  liftCoinvariants (centralGraphIdeal_isCentral G T χ).isNormal
    (graphProductQuotient G T χ hχ) (graphProductQuotient_kills_graph G T χ hχ)

theorem graphReductiveCoverMap_comp :
    graphReductiveCoverMap G T χ hχ ≫ centralEnlargementProjection G T χ =
      graphProductQuotient G T χ hχ :=
  liftCoinvariants_comp_coinvariantsι _ _ _

include hG in
theorem graphReductiveCoverMap_isIsogeny :
    IsIsogeny (graphReductiveCoverMap G T χ hχ) := by
  let A := productAlgebra (graphAdjoint G) (torusGraphQuotient G T χ hχ)
  letI : Algebra.FiniteType k (torusGraphQuotient G T χ hχ) :=
    torusGraphQuotient_finiteType G T χ hχ
  letI : Algebra.FiniteType k A := FiniteTypeCommHopfAlgCat.tensorProduct_finiteType _ _
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hprod := graphProductQuotient_isIsogeny G T χ hχ hG
  have hp := (centralEnlargement_exact G T χ).faithfullyFlat.injective
  have hcomp := graphReductiveCoverMap_comp G T χ hχ
  have hfullComp : Function.Injective
      ((centralEnlargementProjection G T χ).hom.comp (graphReductiveCoverMap G T χ hχ).hom) := by
    rw [← _root_.CommHopfAlgCat.hom_comp,hcomp]
    exact hprod.injective
  have hfull : Function.Injective (graphReductiveCoverMap G T χ hχ).hom :=
    fun a b hab => hfullComp (congrArg (centralEnlargementProjection G T χ).hom hab)
  refine ⟨?_,(graphReductiveCoverMap G T χ hχ).faithfullyFlat_of_injective hfull⟩
  apply AlgHom.Finite.of_comp_finite_of_injective (g := (centralEnlargementProjection G T χ).hom.toAlgHom) hp
  change (graphReductiveCoverMap G T χ hχ ≫ centralEnlargementProjection G T χ).hom.toAlgHom.Finite
  rw [hcomp]
  exact hprod.finite

include hG hχ in
/-- The actual graph enlargement is reductive in all characteristics. -/
theorem centralEnlargement_reductive
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k T)) :
    letI : Algebra.FiniteType k (centralEnlargementAlgebra G T χ) := centralEnlargement_finiteType G T χ
    reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (centralEnlargementAlgebra G T χ)) := by
  letI : Algebra.FiniteType k (torusGraphQuotient G T χ hχ) :=
    torusGraphQuotient_finiteType G T χ hχ
  letI : Algebra.FiniteType k (centralEnlargementAlgebra G T χ) :=
    centralEnlargement_finiteType G T χ
  let Q := FiniteTypeCommHopfAlgCat.of k (torusGraphQuotient G T χ hχ)
  have hQ : torusCommHopfAlgProperty k Q :=
    hT.of_injective (CategoryTheory.ObjectProperty.homMk (torusGraphQuotientProjection G T χ hχ))
      (torusGraphQuotient_exact G T χ hχ).faithfullyFlat.injective
  have hprod := reductiveCommHopfAlgProperty.tensorProduct _ _
    hG.semisimple_centerQuotient.reductive hQ.reductive
  letI : Algebra.Smooth k G := hG.smooth
  letI : Algebra.Smooth k T := hT.reductive.smooth
  exact hprod.of_isIsogeny_source (graphReductiveCoverMap G T χ hχ)
    (graphReductiveCoverMap_isIsogeny G T χ hχ hG)
    (centralEnlargement_smooth G T χ)
    (centralEnlargement_geometricallyConnected G T χ hG.geometricallyConnected hT.reductive.geometricallyConnected)

end
end LiuV3

#print axioms LiuV3.torusGraphQuotient_exact
#print axioms LiuV3.torusGraphQuotient_isIsogeny
#print axioms LiuV3.graphProductQuotient_isIsogeny
#print axioms LiuV3.graphProductQuotient_kills_graph
#print axioms LiuV3.graphReductiveCoverMap_comp
#print axioms LiuV3.graphReductiveCoverMap_isIsogeny
#print axioms LiuV3.centralEnlargement_reductive
