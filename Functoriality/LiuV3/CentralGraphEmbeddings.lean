/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CentralGraphQuotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.ClosedImmersion

/-!
# Embeddings of the factors into the central graph quotient

If the chosen homomorphism Z(G) → T is a closed immersion (the
selected weights in the paper are assumed to generate the center's
character group), G maps by a closed immersion to the central graph
quotient. T always maps by a closed immersion. The argument uses
all algebra-valued points, not just geometric points.
-/

namespace LiuV3

open CategoryTheory TauCeti TensorProduct WithConv
open TauCeti.AffineGroup.Product
open scoped TensorProduct

universe u
noncomputable section

variable {k : Type u} [Field k]
variable (G T : _root_.CommHopfAlgCat.{u} k) [Coalgebra.IsCocomm k T]
variable (χ : T ⟶ centerAlgebra G)

/-- Restriction of functions on J to G. -/
def centralEnlargementLeft :
    centralEnlargementAlgebra G T χ ⟶ G :=
  centralEnlargementProjection G T χ ≫
    _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectLeft
      (R := k) (H₁ := G) (H₂ := T))

/-- Restriction of functions on J to the supplementary torus. -/
def centralEnlargementRight :
    centralEnlargementAlgebra G T χ ⟶ T :=
  centralEnlargementProjection G T χ ≫
    _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectRight
      (R := k) (H₁ := G) (H₂ := T))

private theorem graph_point_pair {A : Type u} [CommRing A] [Algebra k A]
    (z : WithConv (centerAlgebra G →ₐ[k] A)) :
    pointsMulEquiv (BialgHom.mapDomain (centralGraphMap G T χ).hom z) =
      (BialgHom.mapDomain (_root_.CommHopfAlgCat.mkQuotient G
        (TauCeti.CommHopfAlgCat.centerDefiningIdeal G)).hom z,
       BialgHom.mapDomain χ.hom z) := by
  rw [centralGraphMap, _root_.CommHopfAlgCat.tensorProductDesc_hom,
    pointsMulEquiv_mapDomain_mulBialgHom_comp_map]
  rfl

/-- The original group embeds scheme-theoretically in J when the
center embeds in T. -/
theorem centralEnlargementLeft_surjective
    (hχ : Function.Surjective χ.hom) :
    Function.Surjective (centralEnlargementLeft G T χ).hom := by
  let f := centralEnlargementLeft G T χ
  apply (f.surjective_iff_kernelHopfIdeal_eq_augmentation).mpr
  apply (f.forall_mapPointsFunctor_app_injective_iff_kernelHopfIdeal_eq_augmentation).mp
  intro A
  change Function.Injective (BialgHom.mapDomain (A := A) f.hom)
  apply (injective_iff_map_eq_one (BialgHom.mapDomain (A := A) f.hom)).mpr
  intro g hg
  let p := _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectLeft
      (R := k) (H₁ := G) (H₂ := T))
  let y := BialgHom.mapDomain (A := A) p.hom g
  have hy : y ∈ ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
      (centralEnlargementProjection G T χ)).app A).hom.ker := by
    change BialgHom.mapDomain (centralEnlargementProjection G T χ).hom y = 1
    change BialgHom.mapDomain f.hom g = 1 at hg
    rw [show f = centralEnlargementProjection G T χ ≫ p from rfl,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply] at hg
    exact hg
  rw [(centralEnlargement_exact G T χ).ker_mapPointsFunctor_app_eq_range] at hy
  obtain ⟨z, hz⟩ := hy
  change BialgHom.mapDomain (centralGraphMap G T χ).hom z = y at hz
  have he := congrArg (pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) (A := A)) hz
  have hyPair : pointsMulEquiv y = (g, 1) := by
    change pointsMulEquiv (toConv (g.ofConv.comp
      (Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := G) (H₂ := T)).toAlgHom)) = _
    rw [mapDomain_projectLeft, MulEquiv.apply_symm_apply]
  have hePair := (graph_point_pair G T χ (A := A) z).symm.trans (he.trans hyPair)
  have hzχ := congrArg Prod.snd hePair
  have hz1 : z = 1 := (BialgHom.mapDomain_injective_of_surjective χ.hom hχ)
    (hzχ.trans (map_one _).symm)
  let q := _root_.CommHopfAlgCat.mkQuotient G (TauCeti.CommHopfAlgCat.centerDefiningIdeal G)
  have hg1 : BialgHom.mapDomain q.hom z = g := congrArg Prod.fst hePair
  have hz1' : (z : WithConv (centerAlgebra G →ₐ[k] A)) = 1 := hz1
  calc
    g = BialgHom.mapDomain q.hom z := hg1.symm
    _ = BialgHom.mapDomain q.hom (1 : WithConv (centerAlgebra G →ₐ[k] A)) :=
      congrArg (BialgHom.mapDomain q.hom) hz1'
    _ = 1 := map_one _

/-- The supplementary torus embeds scheme-theoretically in J without
any injectivity requirement on the map of the center to T. -/
theorem centralEnlargementRight_surjective :
    Function.Surjective (centralEnlargementRight G T χ).hom := by
  let f := centralEnlargementRight G T χ
  apply (f.surjective_iff_kernelHopfIdeal_eq_augmentation).mpr
  apply (f.forall_mapPointsFunctor_app_injective_iff_kernelHopfIdeal_eq_augmentation).mp
  intro A
  change Function.Injective (BialgHom.mapDomain (A := A) f.hom)
  apply (injective_iff_map_eq_one (BialgHom.mapDomain (A := A) f.hom)).mpr
  intro g hg
  let p := _root_.CommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectRight
      (R := k) (H₁ := G) (H₂ := T))
  let y := BialgHom.mapDomain (A := A) p.hom g
  have hy : y ∈ ((_root_.CommHopfAlgCat.Hom.mapPointsFunctor
      (centralEnlargementProjection G T χ)).app A).hom.ker := by
    change BialgHom.mapDomain (centralEnlargementProjection G T χ).hom y = 1
    change BialgHom.mapDomain f.hom g = 1 at hg
    rw [show f = centralEnlargementProjection G T χ ≫ p from rfl,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply] at hg
    exact hg
  rw [(centralEnlargement_exact G T χ).ker_mapPointsFunctor_app_eq_range] at hy
  obtain ⟨z, hz⟩ := hy
  change BialgHom.mapDomain (centralGraphMap G T χ).hom z = y at hz
  have he := congrArg (pointsMulEquiv (R := k) (H₁ := G) (H₂ := T) (A := A)) hz
  have hyPair : pointsMulEquiv y = (1, g) := by
    change pointsMulEquiv (toConv (g.ofConv.comp
      (Bialgebra.TensorProduct.projectRight (R := k) (H₁ := G) (H₂ := T)).toAlgHom)) = _
    rw [mapDomain_projectRight, MulEquiv.apply_symm_apply]
  have hePair := (graph_point_pair G T χ (A := A) z).symm.trans (he.trans hyPair)
  let q := _root_.CommHopfAlgCat.mkQuotient G (TauCeti.CommHopfAlgCat.centerDefiningIdeal G)
  have hzq := congrArg Prod.fst hePair
  change BialgHom.mapDomain q.hom z = 1 at hzq
  have hz1 : z = 1 := (BialgHom.mapDomain_injective_of_surjective q.hom
    (_root_.CommHopfAlgCat.mkQuotient_surjective G _)) (hzq.trans (map_one _).symm)
  have hg1 : BialgHom.mapDomain χ.hom z = g := congrArg Prod.snd hePair
  have hz1' : (z : WithConv (centerAlgebra G →ₐ[k] A)) = 1 := hz1
  calc
    g = BialgHom.mapDomain χ.hom z := hg1.symm
    _ = BialgHom.mapDomain χ.hom (1 : WithConv (centerAlgebra G →ₐ[k] A)) :=
      congrArg (BialgHom.mapDomain χ.hom) hz1'
    _ = 1 := map_one _

end
end LiuV3

#print axioms LiuV3.centralEnlargementLeft_surjective
#print axioms LiuV3.centralEnlargementRight_surjective
