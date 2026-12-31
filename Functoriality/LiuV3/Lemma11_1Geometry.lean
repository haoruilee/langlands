/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.Lemma11_1Rank
import Functoriality.LiuV3.CentralGraphReductivity
import Functoriality.LiuV3.CentralGraphDerived
import Functoriality.LiuV3.CanonicalCenter

/-! # Liu v3, Lemma 11.1(1), p. 147: the group `J` with connected center

Data of the paper: a group `G` with split maximal torus `T_G` (character lattice
`X = ℤ^r`), selected characters `ϖ_i ∈ X`, `i ∈ m` (written `Fin m`), whose restrictions
generate `X^*(Z(G)) = X/Q` (`Q` = root lattice), the split torus `G_m^m` with coordinate
algebra `k[ℤ^m]`, and
`J := (G × G_m^m)/Z(G)`, `z ∈ Z(G)` embedded as `(z, (ϖ_i(z)⁻¹)_i)`   (11.1).

Hypotheses on `G` beyond the data: `G` is semisimple and perfect (`D(G) = G` as group
schemes). Both hold for the paper's split simple simply connected `G`. Perfectness is proved
for every semisimple `G` with a split maximal torus, in every characteristic, in
`Lemma11_1Perfect.lean`; `lemma11_1_part1_of_semisimple` there is this theorem without it.
Δ, the pinning, simple connectedness and the `A_{2n}` exclusion play no role in (1) and are
dropped.
The `ϖ_i` are arbitrary characters subject to the paper's generation condition; that they
are the fundamental weights is not used. Everything holds in every characteristic, with the
actual (possibly nonreduced) scheme-theoretic center. The clause "any coroot is primitive in
`X_*(T_J)`" is `isPrimitive_liuCocharOfG_coroot` for the coroots of `G` pushed into `X_*(T_J)`
(`Lemma11_1ActualCocharacters.lean`); the coroots of the actual root datum of `J` are identified
with them, and are primitive, in `Lemma11_1RootsJCorootActual.lean` (`isPrimitive_coroot_liuJ`;
field `corootsJ` of `Lemma11_1Main.lean`), for `G`
of a Dynkin type; the assembled statement is `lemma11_1_actual`
(`Lemma11_1ActualAssembly.lean`). -/
namespace LiuV3
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat
universe u
noncomputable section
variable {k : Type u} [Field k]

variable (G : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k G] {r : ℕ}
  (U : SplitMaximalTorus k G r)
  (hred : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
  {m : ℕ} (ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ))

/-- The map `ℤ^m → X^*(T_G)`, `ε_i ↦ ϖ_i`. -/
def liuWeights : Multiplicative (ULift.{u} (Fin m) →₀ ℤ) →*
    Multiplicative (ULift.{u} (Fin r) →₀ ℤ) :=
  AddMonoidHom.toMultiplicative
    (Finsupp.linearCombination ℤ fun i : ULift.{u} (Fin m) ↦ ϖ i.down).toAddMonoidHom

/-- The paper's generation hypothesis: the restrictions `ϖ_i|Z(G)` generate
`X^*(Z(G)) = X^*(T_G)/Q`. -/
def LiuGenerates : Prop :=
  Function.Surjective ((QuotientGroup.mk' (actualRootLattice U)).comp (liuWeights ϖ))

/-- `Z(G) → G_m^m`, `z ↦ (ϖ_i(z)⁻¹)_i`, the second coordinate of (11.1). -/
def liuGraph : liuTorus (k := k) m ⟶ centerAlgebra G :=
  actualWeightGraph U hred (liuWeights ϖ)

/-- `Z(G) → G_m^m`, `z ↦ (ϖ_i(z))_i`. -/
def liuCenterWeights : liuTorus (k := k) m ⟶ centerAlgebra G :=
  _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom k
    ((QuotientGroup.mk' (actualRootLattice U)).comp (liuWeights ϖ))) ≫
    (actualCenterCoordinateIso U hred).inv

/-- `J = (G × G_m^m)/Z(G)` of (11.1). -/
abbrev liuJ := centralEnlargementAlgebra G (liuTorus (k := k) m) (liuGraph G U hred ϖ)

instance : Algebra.FiniteType k (liuJ G U hred ϖ) := centralEnlargement_finiteType _ _ _

/-- Restriction of functions from `J` to `G`, i.e. the map `G → J`. -/
abbrev liuJLeft : liuJ G U hred ϖ ⟶ G :=
  centralEnlargementLeft G (liuTorus m) (liuGraph G U hred ϖ)

/-- Restriction of functions from `J` to `G_m^m`, i.e. the map `G_m^m → J`. -/
abbrev liuJRight : liuJ G U hred ϖ ⟶ liuTorus m :=
  centralEnlargementRight G (liuTorus m) (liuGraph G U hred ϖ)

/-- The conclusions of Liu v3, Lemma 11.1(1), p. 147, except coroot primitivity in
`X_*(T_J)`. -/
structure Lemma11_1Part1 : Prop where
  /-- `J` is (connected) reductive. -/
  reductive : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (liuJ G U hred ϖ))
  /-- `J` is split: `T_J`, the image of `T_G × G_m^m`, is a split maximal torus of
  rank `r + m`. -/
  split : ∃ S : SplitMaximalTorus k (liuJ G U hred ϖ) (r + m),
    S.definingIdeal = centralEnlargementTorusIdeal G (liuTorus m) (liuGraph G U hred ϖ) U
  /-- `G → J` is a closed immersion. -/
  closedImmersion_left : Function.Surjective (liuJLeft G U hred ϖ).hom
  /-- `G_m^m → J` is a closed immersion. -/
  closedImmersion_right : Function.Surjective (liuJRight G U hred ϖ).hom
  /-- The center of `J` is the image of `G_m^m` (closed subgroup schemes). -/
  center : centerDefiningIdeal (liuJ G U hred ϖ) =
    HopfIdeal.kerOfSurjective (liuJRight G U hred ϖ).hom
    (centralEnlargementRight_surjective _ _ _)
  /-- The inclusion of `Z(G)` in the center `G_m^m` is `z ↦ (ϖ_i(z))_i`, on points with
  values in every `k`-algebra. -/
  center_inclusion : ∀ (A : Type u) [CommRing A] [Algebra k A]
    (z : WithConv (centerAlgebra G →ₐ[k] A)),
    BialgHom.mapDomain (liuJLeft G U hred ϖ).hom
        (BialgHom.mapDomain (_root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)).hom z) =
      BialgHom.mapDomain (liuJRight G U hred ϖ).hom
        (BialgHom.mapDomain (liuCenterWeights G U hred ϖ).hom z)
  /-- The derived group of `J` is `G` (closed subgroup schemes). -/
  derived : derivedDefiningIdeal (R := k) (liuJ G U hred ϖ) =
    HopfIdeal.kerOfSurjective (liuJLeft G U hred ϖ).hom
    closedImmersion_left

variable {G U hred ϖ}

/-- The point `(ϖ_i(z)⁻¹)_i` is the inverse of `(ϖ_i(z))_i`. -/
theorem mapDomain_liuGraph {A : Type u} [CommRing A] [Algebra k A]
    (z : WithConv (centerAlgebra G →ₐ[k] A)) :
    BialgHom.mapDomain (liuGraph G U hred ϖ).hom z =
      (BialgHom.mapDomain (liuCenterWeights G U hred ϖ).hom z)⁻¹ := by
  apply WithConv.ofConv_injective
  refine MonoidAlgebra.algHom_ext (fun x ↦ ?_) (Subsingleton.elim _ _)
  change z.ofConv ((actualCenterCoordinateIso U hred).inv.hom
      (MonoidAlgebra.mapDomainBialgHom k _ (MonoidAlgebra.single x 1))) =
    z.ofConv ((actualCenterCoordinateIso U hred).inv.hom
      (MonoidAlgebra.mapDomainBialgHom k _ (HopfAlgebra.antipode k (MonoidAlgebra.single x 1))))
  simp [MonoidAlgebra.antipode_single]

/-- **Liu v3, Lemma 11.1(1), p. 147** (without coroot primitivity).
Hypotheses: `G` semisimple with split maximal torus `U`, `D(G) = G`, and the `ϖ_i` generate
`X^*(Z(G))`. -/
theorem lemma11_1_part1
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (hgen : LiuGenerates G U ϖ) (hperf : derivedDefiningIdeal (R := k) G = ⊥) :
    Lemma11_1Part1 G U hG.reductive ϖ := by
  have hχ : Function.Surjective (liuGraph G U hG.reductive ϖ).hom :=
    selectedWeightGraph_surjective _ _ _ hgen
  have hT :
      splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k (liuTorus (k := k) m)) := by
    rw [splitTorusCommHopfAlgProperty_iff]
    exact ⟨m, ⟨Iso.refl _⟩⟩
  exact
    { reductive := centralEnlargement_reductive G _ _ hχ hG (hT.torus k _)
      split := centralEnlargementTorus_splitMaximal_rank U hG _ hgen
      closedImmersion_left := centralEnlargementLeft_surjective _ _ _ hχ
      closedImmersion_right := centralEnlargementRight_surjective _ _ _
      center := centralEnlargement_centerDefiningIdeal _ _ _ hχ
      center_inclusion := fun A _ _ z ↦ by
        rw [centralEnlargement_graph_relation, mapDomain_liuGraph, map_inv, inv_inv]
      derived := centralEnlargement_derivedDefiningIdeal _ _ _ hχ hperf }

end
end LiuV3

#print axioms LiuV3.mapDomain_liuGraph
#print axioms LiuV3.lemma11_1_part1
