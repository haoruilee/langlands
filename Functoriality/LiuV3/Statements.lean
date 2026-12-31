/-
Copyright (c) 2026 Haorui Li and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Functoriality.LiuV3.CanonicalRootExchange
import Functoriality.LiuV3.CentralGraphReductivity
import Functoriality.LiuV3.CentralGraphCenter
import Functoriality.LiuV3.CentralGraphDerived
import Functoriality.LiuV3.CentralGraphTorus
import Functoriality.LiuV3.CanonicalCenter
import Functoriality.LiuV3.Lemma11_1Perfect
import Functoriality.LiuV3.Lemma11_1ActualAssembly
import Functoriality.LiuV3.Lemma11_1DualGroup
import Functoriality.LiuV3.Lemma11_1DualGroupJ
import Functoriality.LiuV3.Lemma11_1LatticeCases
import Functoriality.LiuV3.Lemma11_1LatticeDual
import Functoriality.LiuV3.Lemma11_1LatticePrimitive
set_option maxHeartbeats 1500000

/-!
# Liu v3, Lemmas 8.1 and 11.1: the formalized statements (start here)

Source: Jihao Liu, *Global Langlands reciprocity and functoriality over function
fields*, liuxiv:2612.0205v3; Lemma 8.1 (p. 93) and Lemma 11.1 (pp. 146–148).

This file only restates results proved elsewhere in `Functoriality/LiuV3`;
every proof here is a one-line application. It shows how each hypothesis
of the paper corresponds to a Lean hypothesis. Conventions:

* Affine group schemes over a field are given by their commutative Hopf
  algebras (`CommHopfAlgCat`), so morphisms go the **other way**. A closed
  subgroup `H ⊂ G` is a morphism `G ⟶ H` that is surjective on coordinate rings.
* `IsShortExact p i` is a scheme-theoretic short exact sequence (faithfully flat
  quotient map, closed-immersion kernel). Points over every base algebra are
  `WithConv (H →ₐ[F] A)`; `AdelicSchemePoints k F H = H(𝔸)` with its standard
  topology, and `RationalSubgroup k F H = H(F) ⊂ H(𝔸)`.
* The 11.1(1) building blocks below are **generic** (arbitrary G, commutative T,
  and χ : Z(G) → T). The section "Lemma 11.1(1) on the paper's data" assembles them
  for T = G_m^m and the graph z ↦ (ϖ_i(z)⁻¹) of (11.1), and adds maximality of T_J.
-/

namespace LiuV3.Statements
open CategoryTheory TauCeti TauCeti.CommHopfAlgCat Functoriality Topology MeasureTheory
open LiuV3
open scoped TauCeti.PointTopology RestrictedProduct PlaceCompletionExtension TensorProduct

/-! ## Lemma 8.1 (p. 93): root exchange

> Let G be a linear algebraic group over F, let N ⊂ G be a connected F-split
> unipotent subgroup, and let N′ ⊂ N be a normal connected F-split subgroup such
> that N/N′ = X ⊕ Y, where X and Y are F-vector spaces of finite dimension,
> regarded as algebraic groups over F. Let N_X and N_Y be the preimages of X and Y
> in N. Let χ be a character of [N′] which extends to a character of [N_X] and to a
> character of [N_Y], both also denoted by χ. Let b : X × Y → G_a be an F-bilinear
> map, and let V be a space of functions on G(F)\G(𝔸), each right invariant under
> a compact open subgroup of G(𝔸). Assume that the following conditions hold.
> (i) For any ã ∈ N_X(𝔸) and b̃ ∈ N_Y(𝔸) with images a ∈ X(𝔸) and b ∈ Y(𝔸),
>     χ(ã b̃ ã⁻¹ b̃⁻¹) = ψ(b(a, b)).
> (ii) Any F-linear form on Y(F) is equal to b(a, ·) for some a ∈ X(F).
> (iii) There exist f ∈ V and g ∈ G(𝔸) such that ∫_{[N_X]} f(ug) χ(u)⁻¹ du ≠ 0.
> Then there exist f ∈ V and g ∈ G(𝔸) such that ∫_{[N_Y]} f(ug) χ(u)⁻¹ du ≠ 0.

Here ψ is the paper's fixed nontrivial character of 𝔸/F. In Lean, F is a global
function field with exact constant field k, X = Spec Sym(MX) and Y = Spec Sym(MY),
with bases `bX`, `bY`, so that dim X = m and dim Y = r.
-/

section Lemma8_1
variable (k F : Type) [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
variable {MX MY : Type} [AddCommGroup MX] [Module F MX] [AddCommGroup MY] [Module F MY]
  {m r : ℕ} (bX : Module.Basis (Fin m) F MX) (bY : Module.Basis (Fin r) F MY)
variable {G N K : _root_.CommHopfAlgCat.{0} F}
  [Algebra.FiniteType F G] [Algebra.FiniteType F N] [Algebra.FiniteType F K]
variable {p : vectorProduct F (MX := MX) (MY := MY) ⟶ N} {i : N ⟶ K}

/- N_X, N_Y: the scheme-theoretic preimages of X, Y in N, *constructed* from the
quotient map p (they are not hypotheses). jX : N_X ⊂ N, pX : N_X → X. -/
local notation "LX" => preimageAlgebra p (vectorProductLeft F) (vectorProductLeft_surjective F)
local notation "LY" => preimageAlgebra p (vectorProductRight F) (vectorProductRight_surjective F)
local notation "jX" => preimageInclusion p (vectorProductLeft F) (vectorProductLeft_surjective F)
local notation "jY" => preimageInclusion p (vectorProductRight F) (vectorProductRight_surjective F)
local notation "pX" => preimageProjection p (vectorProductLeft F) (vectorProductLeft_surjective F)
local notation "pY" => preimageProjection p (vectorProductRight F) (vectorProductRight_surjective F)
local instance : Algebra.FiniteType F LX := preimage_finiteType (p := p) _ _
local instance : Algebra.FiniteType F LY := preimage_finiteType (p := p) _ _

/-- **Liu v3, Lemma 8.1.** Restatement of `LiuV3.lemma8_1_canonical_preimages`
(same statement, proved by applying it). -/
theorem lemma8_1
    -- N′ ⊂ N normal with N/N′ = X ⊕ Y; N and N′ connected F-split unipotent
    -- (`SplitGaFiltered`: an iterated extension of copies of G_a).
    (hN : IsShortExact p i) (hNsplit : SplitGaFiltered N) (hK : SplitGaFiltered K)
    -- N ⊂ G is a closed subgroup.
    (j : G ⟶ N) (hjclosed : Function.Surjective j.hom)
    -- χ on [N_X] and on [N_Y]: continuous characters of N_X(𝔸), N_Y(𝔸) trivial on
    -- the rational points ...
    (χX : AdelicSchemePoints k F LX →* ℂˣ) (χY : AdelicSchemePoints k F LY →* ℂˣ)
    -- ... which restrict to the same character χ of N′(𝔸).
    (hrestr : χX.comp (BialgHom.mapDomain (preimageKernel (vectorProductLeft F)
        (vectorProductLeft_surjective F) hN).hom) =
      χY.comp (BialgHom.mapDomain (preimageKernel (vectorProductRight F)
        (vectorProductRight_surjective F) hN).hom))
    (hχXc : Continuous fun y : AdelicSchemePoints k F LX => (↑(χX y) : ℂ))
    (hχYc : Continuous fun y : AdelicSchemePoints k F LY => (↑(χY y) : ℂ))
    (hχX : RationalSubgroup k F LX ≤ χX.ker)
    (hχY : RationalSubgroup k F LY ≤ χY.ker)
    -- ψ: a nontrivial continuous character of 𝔸/F.
    (ψ : AddChar (Adele k F) ℂ)
    (hp : ∀ c : F, ψ (algebraMap F (Adele k F) c) = 1)
    (hψc : Continuous ψ) (hψ : ψ ≠ 1)
    -- b : X × Y → G_a, F-bilinear, in the coordinates bX, bY.
    (β : (Fin m → F) →ₗ[F] (Fin r → F) →ₗ[F] F)
    -- (ii): every F-linear form on Y(F) is b(a, ·) for some a ∈ X(F).
    (hβ : Function.Surjective β)
    -- (i): χ(ã b̃ ã⁻¹ b̃⁻¹) = ψ(b(a, b)). The commutator lies in N′(𝔸); it is written
    -- as the image of n ∈ N′(𝔸) (that it always lifts is `vectorQuotient_commutator_lifts`).
    (hcomm : ∀ x : AdelicSchemePoints k F LX, ∀ y : AdelicSchemePoints k F LY,
      ∀ n : AdelicSchemePoints k F K,
        BialgHom.mapDomain (jX).hom x * BialgHom.mapDomain (jY).hom y *
          (BialgHom.mapDomain (jX).hom x)⁻¹ * (BialgHom.mapDomain (jY).hom y)⁻¹ =
          BialgHom.mapDomain i.hom n →
        (↑(χY (BialgHom.mapDomain (preimageKernel (vectorProductRight F)
            (vectorProductRight_surjective F) hN).hom n)) : ℂ) =
          ψ (pairingOnAdeles k F β
            (vectorSchemePointsMulEquiv bX (Adele k F) (BialgHom.mapDomain (pX).hom x)).toAdd
            (vectorSchemePointsMulEquiv bY (Adele k F) (BialgHom.mapDomain (pY).hom y)).toAdd))
    -- V: a space of functions on G(F)\G(𝔸), each right invariant under a compact open
    -- subgroup. (No stability of V under translations is required.)
    (V : Submodule ℂ (AdelicSchemePoints k F G → ℂ))
    (hVper : ∀ f ∈ V, ∀ γ ∈ RationalSubgroup k F G, ∀ x, f (γ*x) = f x)
    (hVsmooth : ∀ f ∈ V, ∃ U : CompactOpenSubgroup (AdelicSchemePoints k F G),
      ∀ u ∈ U.toSubgroup, ∀ x, f (x*u) = f x)
    -- du on [N_X], [N_Y]: the invariant probability measures on the quotients
    -- (they exist and are unique: `quotientMeasure_existsUnique` below).
    [MeasurableSpace (AdelicSchemePoints k F LX ⧸ RationalSubgroup k F LX)]
    [BorelSpace (AdelicSchemePoints k F LX ⧸ RationalSubgroup k F LX)]
    [MeasurableSpace (AdelicSchemePoints k F LY ⧸ RationalSubgroup k F LY)]
    [BorelSpace (AdelicSchemePoints k F LY ⧸ RationalSubgroup k F LY)]
    (νX : Measure (AdelicSchemePoints k F LX ⧸ RationalSubgroup k F LX))
    [IsProbabilityMeasure νX] [SMulInvariantMeasure (AdelicSchemePoints k F LX) _ νX]
    (νY : Measure (AdelicSchemePoints k F LY ⧸ RationalSubgroup k F LY))
    [IsProbabilityMeasure νY] [SMulInvariantMeasure (AdelicSchemePoints k F LY) _ νY]
    -- (iii): ∫_{[N_X]} f(ug) χ(u)⁻¹ du ≠ 0, writing u = x.out⁻¹ for x ∈ N_X(𝔸)/N_X(F).
    (hnz : ∃ f ∈ V, ∃ g, (∫ x,
      f (BialgHom.mapDomain (j ≫ jX).hom x.out⁻¹*g) * (↑(χX x.out) : ℂ) ∂νX) ≠ 0) :
    -- Conclusion: ∫_{[N_Y]} f(ug) χ(u)⁻¹ du ≠ 0 for some f ∈ V and g ∈ G(𝔸).
    ∃ f ∈ V, ∃ g, (∫ y,
      f (BialgHom.mapDomain (j ≫ jY).hom y.out⁻¹*g) * (↑(χY y.out) : ℂ) ∂νY) ≠ 0 :=
  lemma8_1_canonical_preimages k F bX bY hN hNsplit hK j hjclosed χX χY hrestr hχXc hχYc
    hχX hχY ψ hp hψc hψ β hβ hcomm V hVper hVsmooth νX νY hnz

omit [Algebra.FiniteType F N] [Algebra.FiniteType F K] in
/-- Sanity check of the construction of N_X: on R-valued points, for **every**
F-algebra R, a point g ∈ N(R) lies in N_X(R) iff its image in (X ⊕ Y)(R) lies in X(R). -/
theorem preimage_points_left (hN : IsShortExact p i) (hK : SplitGaFiltered K)
    (R : Type) [CommRing R] [Algebra F R] (g : WithConv (N →ₐ[F] R)) :
    (∃ x : WithConv (SymmetricAlgebra F MX →ₐ[F] R),
      BialgHom.mapDomain p.hom g = BialgHom.mapDomain (vectorProductLeft F).hom x) ↔
      ∃ l : WithConv (LX →ₐ[F] R), BialgHom.mapDomain (jX).hom l = g :=
  preimage_points (vectorProductLeft F) (vectorProductLeft_surjective F) hN hK R g

include bX in
/-- Sanity check of the measures in Lemma 8.1: the invariant probability measure
on [N_X] = N_X(F)\N_X(𝔸) exists and is unique (similarly for N_Y). -/
theorem quotientMeasure_existsUnique (hN : IsShortExact p i) (hK : SplitGaFiltered K)
    [MeasurableSpace (AdelicSchemePoints k F LX ⧸ RationalSubgroup k F LX)]
    [BorelSpace (AdelicSchemePoints k F LX ⧸ RationalSubgroup k F LX)] :
    ∃! ν : Measure (AdelicSchemePoints k F LX ⧸ RationalSubgroup k F LX),
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure (AdelicSchemePoints k F LX) _ ν :=
  existsUnique_vectorExtension_adelicQuotientProbability k F bX
    (preimage_exact (vectorProductLeft F) (vectorProductLeft_surjective F) hN) hK

end Lemma8_1

/-! ## Lemma 11.1 (pp. 146–148), part (1): proved generically

> Let G be a split, simple, simply connected group with a pinning and maximal
> torus T_G, [...] let m be a ∆-stable set of simple roots such that the
> restrictions of the fundamental weights ϖ_i, i ∈ m, generate X*(Z(G)), [...] and
> let J := (G × G_m^m)/Z(G), z ∈ Z(G) embedded as (z, (ϖ_i(z)⁻¹)_{i∈m}). [...]
> (1) J is a split reductive group with derived group G and center G_m^m, where the
> inclusion of Z(G) in the center is z ↦ (ϖ_i(z))_{i∈m}, and any coroot is
> primitive in X_*(T_J).

In Lean, `centralEnlargementAlgebra G T χ` is J = (G × T)/Z(G) for an **arbitrary**
affine group G of finite type over a field k (any characteristic), an arbitrary
commutative affine group T, and an arbitrary homomorphism Z(G) → T, given on
coordinate rings by `χ : T ⟶ centerAlgebra G`. Z(G) is embedded by the antidiagonal
graph z ↦ (z, χ(z)⁻¹); the paper's case is χ = (ϖ_i)_{i ∈ m}. The hypotheses are:

* `hχ : Function.Surjective χ.hom`: Z(G) → T is a closed immersion. For the
  paper's characters this follows from the generation condition on the ϖ_i
  (`selected_weights_closed_immersion` below).
* `hG : semisimpleCommHopfAlgProperty …` (for reductivity): G is semisimple.
* `IsSimpleAlgebraicGroup G` with smoothness and geometric connectedness (for the
  derived group): G is noncommutative and has no nontrivial proper smooth connected
  normal closed subgroup. That the paper's split simple simply connected G
  satisfies this is **not formalized**.
* `hT`: T is a torus (resp. a split torus).

**Open (not stated here):** maximality of the torus image T_J, primitivity of the
coroots, the instantiation T = G_m^m with the fundamental weights, the pinning and ∆.
-/

section Lemma11_1
universe u
variable {k : Type u} [Field k]
variable (G T : _root_.CommHopfAlgCat.{u} k)
  [Algebra.FiniteType k G] [Algebra.FiniteType k T] [Coalgebra.IsCocomm k T]
variable (χ : T ⟶ centerAlgebra G)

omit [Algebra.FiniteType k G] [Algebra.FiniteType k T] in
/-- G ⊂ J is a closed subgroup (when Z(G) → T is a closed immersion). -/
theorem enlargement_left_closed (hχ : Function.Surjective χ.hom) :
    Function.Surjective (centralEnlargementLeft G T χ).hom :=
  centralEnlargementLeft_surjective G T χ hχ

omit [Algebra.FiniteType k G] [Algebra.FiniteType k T] in
/-- T ⊂ J is a closed subgroup (no hypothesis on χ needed). -/
theorem enlargement_right_closed : Function.Surjective (centralEnlargementRight G T χ).hom :=
  centralEnlargementRight_surjective G T χ

omit [Algebra.FiniteType k G] [Algebra.FiniteType k T] in
/-- The inclusion of Z(G) in the center: inside J, the image of z ∈ Z(G) under G ⊂ J
equals the image of χ(z) under T ⊂ J, up to the inverse built into the graph, i.e.
z ↦ (ϖ_i(z))_{i ∈ m} for the paper's χ. Valid on points over every k-algebra A. -/
theorem enlargement_graph_relation {A : Type u} [CommRing A] [Algebra k A]
    (z : WithConv (centerAlgebra G →ₐ[k] A)) :
    BialgHom.mapDomain (centralEnlargementLeft G T χ).hom
      (BialgHom.mapDomain (_root_.CommHopfAlgCat.mkQuotient G (centerDefiningIdeal G)).hom z) =
      (BialgHom.mapDomain (centralEnlargementRight G T χ).hom (BialgHom.mapDomain χ.hom z))⁻¹ :=
  centralEnlargement_graph_relation G T χ z

/-- J is smooth (any characteristic). -/
theorem enlargement_smooth [Algebra.Smooth k G] [Algebra.Smooth k T] :
    Algebra.Smooth k (centralEnlargementAlgebra G T χ) :=
  centralEnlargement_smooth G T χ

/-- J is geometrically connected. -/
theorem enlargement_geometricallyConnected
    (hG : geometricallyConnectedCommHopfAlgProperty k G)
    (hT : geometricallyConnectedCommHopfAlgProperty k T) :
    geometricallyConnectedCommHopfAlgProperty k (centralEnlargementAlgebra G T χ) :=
  centralEnlargement_geometricallyConnected G T χ hG hT

/-- J is reductive, in arbitrary characteristic (for G semisimple, T a torus). -/
theorem enlargement_reductive (hχ : Function.Surjective χ.hom)
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    (hT : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k T)) :
    letI : Algebra.FiniteType k (centralEnlargementAlgebra G T χ) :=
      centralEnlargement_finiteType G T χ
    reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.of k (centralEnlargementAlgebra G T χ)) :=
  centralEnlargement_reductive G T χ hχ hG hT

omit [Algebra.FiniteType k G] [Algebra.FiniteType k T] in
/-- The scheme-theoretic center of J is exactly T: the quotient J ↠ Z(J) composed with
the isomorphism Z(J) ≅ T is the inclusion T ⊂ J. (Nonreduced centers included.) -/
theorem enlargement_center (hχ : Function.Surjective χ.hom) :
    _root_.CommHopfAlgCat.mkQuotient (centralEnlargementAlgebra G T χ)
        (centerDefiningIdeal (centralEnlargementAlgebra G T χ)) ≫
      (centralEnlargement_centerIso G T χ hχ).hom = centralEnlargementRight G T χ :=
  centralEnlargement_centerIso_comp G T χ hχ

omit [Algebra.FiniteType k G] [Algebra.FiniteType k T] in
/-- The scheme-theoretic derived subgroup of J is exactly G, for G simple in the sense
of `IsSimpleAlgebraicGroup` (see the caveat above). -/
theorem enlargement_derived [Algebra.FiniteType k G] (hχ : Function.Surjective χ.hom)
    (hs : IsSimpleAlgebraicGroup G)
    (hsmooth : Algebra.Smooth k G) (hconn : geometricallyConnectedCommHopfAlgProperty k G) :
    _root_.CommHopfAlgCat.mkQuotient (centralEnlargementAlgebra G T χ)
        (TauCeti.CommHopfAlgCat.derivedDefiningIdeal (R := k) (centralEnlargementAlgebra G T χ)) ≫
      (centralEnlargement_derivedIso G T χ hχ hs hsmooth hconn).hom =
        centralEnlargementLeft G T χ :=
  centralEnlargement_derivedIso_comp G T χ hχ hs hsmooth hconn

/-- The image in J of T_G × T, for a split maximal torus `U` of G, is a split torus
(that it is a *maximal* torus of J is not yet proved). -/
theorem enlargement_torus_split {r : ℕ} (U : SplitMaximalTorus k G r)
    (hT : splitTorusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k T)) :
    letI := centralEnlargementTorus_finiteType G T χ U
    splitTorusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.of k (centralEnlargementTorusAlgebra G T χ U)) :=
  centralEnlargementTorus_split G T χ U hT

end Lemma11_1

section SelectedWeights
universe u
variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ} (U : SplitMaximalTorus k H r)
  (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
  {M : Type u} [CommGroup M] (W : M →* Multiplicative (ULift.{u} (Fin r) →₀ ℤ))

/-- The paper's generation condition gives the closed immersion G ⊂ J. Here `W` sends
generators of M (the paper's ℤ^m) to characters of the split maximal torus `U` (the
paper's ϖ_i), and `hw` says that their restrictions generate X*(Z(G)) = X*(T_G)/Q.
The graph is z ↦ (W(z)⁻¹), as in (11.1). Instantiating W with the fundamental weights
of a pinned simply connected G is open. -/
theorem selected_weights_closed_immersion
    (hw : Function.Surjective ((QuotientGroup.mk' (actualRootLattice U)).comp W)) :
    Function.Surjective (centralEnlargementLeft H
      (_root_.CommHopfAlgCat.of k (MonoidAlgebra k M)) (actualWeightGraph U hH W)).hom :=
  actualWeightEnlargementLeft_surjective U hH W hw

end SelectedWeights

/-! ## Lemma 11.1(1) on the paper's data (p. 147)

> (1) J is a split reductive group with derived group G and center G_m^m, where the
> inclusion of Z(G) in the center is z ↦ (ϖ_i(z))_{i∈m}, and any coroot is primitive in X_*(T_J).

`J = liuJ G U hred ϖ` is `(G × G_m^m)/Z(G)` with `z ↦ (z, (ϖ_i(z)⁻¹)_i)`, see
`Lemma11_1Geometry.lean`. Proved: J reductive and split (the image of `T_G × G_m^m` is a split
**maximal** torus of rank `r + m`), `G ⊂ J` and `G_m^m ⊂ J` closed, center = `G_m^m` with
`z ↦ (ϖ_i(z))`, derived group = `G`, in every characteristic.
The split maximal torus has rank `r + m` (`centralEnlargementTorus_splitMaximal_rank`).
The last clause, "any coroot is primitive in X_*(T_J)", is proved in the lattice model below
(`isPrimitive_cocharOfG_coroot`); for the coroots of the actual root datum of `J` it is
`isPrimitive_coroot_liuJ` (`Lemma11_1RootsJCorootActual.lean`).
Hypotheses on G instead of "split simple simply connected": semisimple, with a split maximal
torus `U`. Both hold for the paper's G. Perfectness `D(G) = G` is proved, in every
characteristic, by `derivedDefiningIdeal_eq_bot_of_semisimple` (`Lemma11_1Perfect.lean`). -/
section Lemma11_1Part1
universe u
variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k G]
  {r : ℕ} {m : ℕ} {ϖ : Fin m → (ULift.{u} (Fin r) →₀ ℤ)}

theorem lemma11_1_part1
    (U : SplitMaximalTorus k G r)
    (hG : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k G))
    -- the restrictions ϖ_i|Z(G) generate X^*(Z(G))
    (hgen : LiuGenerates G U ϖ) :
    Lemma11_1Part1 G U hG.reductive ϖ :=
  LiuV3.lemma11_1_part1_of_semisimple U hG hgen

end Lemma11_1Part1

/-! ## Lemma 11.1(2)–(4): lattice model (pp. 147–148)

These are proved **for character and cocharacter lattices only**, not attached to the group
scheme `J` above. (Partial bridge: `actualEnlargementTorusCharacterIso` identifies the character
group of the actual torus image in `J` with the same kind of kernel lattice, for general `W`.) `G` is the split simply connected group of any valid Dynkin type `t`, with
`X^*(T_G) = ℤ^rank` in fundamental-weight coordinates, `X^*(T_J) = {(μ, e) : μ − Σ e_k ϖ_{ν k} ∈ Q}`
(`characterLattice`), and `m` given by `ν : κ → Fin t.rank`; Δ is one diagram symmetry `σ` with
`ν ∘ τ = σ ∘ ν`. Files `Lemma11_1Lattice*.lean`:

* (2) `characterBasis` (simple roots and `χ_k = (ϖ_{ν k} − n_k α_{ν k}, ε_k)`, `n_k = ⌈⟨ϖ, ρ∨⟩⌉`
  by `ceilRho_eq_ceil`), `deltaAct_characterBasis` (Δ permutes it), `restrictionEquiv` and
  `restrictionEquiv_deltaOn` (`T_J = S × G_m^m` compatibly with Δ), `characterBasisS`,
  `adjointEquiv` (`S ≅` maximal torus of `G_ad`). `X^*(S)` is defined as `X^*(T_J)/⟨χ_k⟩`.
* (3) `existsUnique_kappa`, `kappa_deltaOn`, `two_smul_kappa` (`2κ = 2ρ∨ + ζ`),
  `zeta_eq_zero_iff_rhoPairing`, `two_smul_kappa_eq_iff` and `kappa_eq_cocharOfG`
  (`κ = ρ∨ ⇔ ρ∨ ∈ X_*(T_G)`, stated via `2κ = 2ρ∨` in the torsion-free `X_*(T_J)`).
  Numbers: `twoRhoCheck_D4/E6/E7/E8/F4/G2`, `ceilRho_D4 = 3`, `ceilRho_E6 = 8`, `ceilRho_E7 = 14`,
  `zeta_E7`, `rhoCheck_mem` (D4, E6, E8, F4, G2), `rhoCheck_not_mem_E7`; the paper's choices of
  `m` satisfy the generation condition (`sup_eq_top_D4/E6/E7`) and are Δ-stable.
* (1), last clause: `isPrimitive_cocharOfG_coroot` (every coroot of `G`, i.e. every coroot of
  `J`, is primitive in `X_*(T_J)`).
* (4), lattice part only: `cocharOfG_injective`, `cokerEquiv` (`X^*(A) = X_*(J/G)`),
  `free_coker`, `finrank_coker` (`dim A = #m`). Not formalized: the dual group `Ĵ` itself,
  simple connectedness of its derived group, surjectivity of `Ĵ → Ĝ` and centrality of `A`.
-/

/-! ## Lemma 11.1, complete statement (`Lemma11_1Main.lean`)

**Start here.** `LiuV3.lemma11_1 e ν hgen : Lemma11_1 e ν` bundles every clause of Lemma 11.1(1)–(4)
for the actual J, with only the paper's hypotheses (G split simple simply connected of type t via
`e`; `hgen`: the ϖ_i generate X^*(Z(G))). `lemma11_1_delta` (root-datum level) and `lemma11_1_delta_group` (action on J) give the Δ-clauses, and
`lemma11_1_types` the type-specific remarks (D4, E6, E7, E8, F4, G2). An `example` instantiates
`lemma11_1` for `SL_2`. The sections below describe the pieces.
-/

/-! ## Lemma 11.1(1)–(3) on the actual J for G of Dynkin type t (pp. 146–148)

`Lemma11_1ActualAssembly.lean`: `lemma11_1_actual (hgen : LiuGenerates G U (selectedWeights e ν))`
(the paper's generation hypothesis; `liuGenerates_iff` relates it to `Q ⊔ ⟨ϖ_{ν i}⟩ = ⊤`)
(and `lemma11_1_actual_D4/E6/E7` for the paper's choices of m). The hypothesis on G is `PinnedSimplyConnectedOfType U hred t ht`: an
isomorphism of the actual root datum of (G, U) with the simply connected root datum of the
irreducible Dynkin type t (G split, simple, simply connected; semisimplicity is derived). The
selected characters are the actual fundamental weights `selectedWeights e ν`. Conclusions: all of
`Lemma11_1Part1`; on `X^*(T_J)` (group-like elements of the actual torus of J, rank r + m) the
basis of simple roots and `χ_i = (ϖ_i − n_i α_i, ε_i)`; `X^*(T_J) ≅ X^*(S) × ℤ^m`; the simple roots
are a basis of `X^*(S)`; `Q ≅ X^*(S)`; every coroot of G is primitive in `X_*(T_J)`; the unique κ
with `2κ = 2ρ∨ + ζ` and `κ = ρ∨ ⇔ ρ∨ ∈ X_*(T_G)`.
In `Lemma11_1Actual`, `X^*(S)` is the character quotient `X^*(T_J)/⟨χ_i⟩`; the group-scheme
version is `lemma11_1_torusS_actual` below.

Δ (`Lemma11_1Delta*.lean`), **root-datum level**: Δ is a subgroup of the diagram symmetries of t
(which correspond to pinned automorphisms of G by the isomorphism theorem for pinned groups, not
formalized here) with `ν (τΔ δ k) = δ (ν k)` (m Δ-stable). `liuDeltaAutHom` is a faithful action of
Δ on the actual root datum of J (`liuDeltaAutHom_injective`), compatible with restriction to G
(`liuRootRestriction_liuDelta`) and with the permutation action on `G_m^m`; it permutes the simple
roots (`liuDelta_simpleIndex`) and the `χ_j` (`liuDelta_liuTJChi`, with `pullback_liuTJChi` the
defining formula `(ϖ_j − n_j α_j, ε_j)`), `T_J = S × G_m^m` is Δ-compatible
(`restrictionEquiv_liuDelta`), κ is Δ-fixed (`liuTJKappa_liuDelta`), and the induced automorphism
of the torus `T_J` preserves the subgroup scheme S (`map_liuSIdeal_liuDeltaTJ`). Group level (`Lemma11_1DeltaGroup*.lean`, `lemma11_1_delta_group`): given Δ acting on G
(`φΔ : Δ →* Aut G`, preserving T_G and acting on X^*(T_G) by the diagram symmetries; this is all
that is used of "pinned"), the induced action `liuDeltaJAut : Δ →* Aut J` makes G ⊂ J and
G_m^m ⊂ J equivariant, preserves T_J and S, makes T_J ≅ S × G_m^m equivariant, and induces the
root-datum action above on characters (`liuTJCharEquiv_liuDeltaX`).

S and G_ad as group schemes (`Lemma11_1TorusS*.lean`, `lemma11_1_torusS_actual (hgen)`):
S = ker(χ : T_J → G_m^m) is a closed subgroup scheme of the actual T_J (`liuSIdeal`, generated by
the `χ_i − 1`); the simple roots give `S ≅ G_m^rank` (`liuSSimpleRootIso`); multiplication gives
`T_J ≅ S × G_m^m` (`liuTJProductIso`); `S ≅ T_ad := T_G/Z(G)` via `S ⊂ T_J → T_ad`
(`liuSAdjointIso`); `T_ad ⊂ G_ad = G/Z(G)` is a closed immersion and a split maximal torus
(`liuTad_splitMaximal`); `S ⊂ T_J ⊂ J → G_ad` is that closed immersion (`liuS_toGad`); and
`J/Z(J) ≅ G_ad` (`liuJCenterQuotientIso`).

Roots of J (`Lemma11_1RootsJ*.lean`): `nontrivialAdjointWeights_liuSigma` and
`mem_range_rootDatum_root_liuJ`: the roots of the actual root datum `rootDatum hJ S` of J are
exactly the `(α, 0)`, α a root of G, in every characteristic (`lemma11_1_rootsJ_actual`);
`liuRootBase` gives the root conditions of a base. Coroots of J (`Lemma11_1RootsJCoroot*.lean`):
`coroot_liuJ_eq`: every coroot of `rootDatum hJ S` is the pushforward of the corresponding coroot of
G; `liuRootDatumEquivJ : (rootDatum hJ S).Equiv (rootDatumJ t ht ν)` identifies the actual root
datum of J with the lattice model; `isPrimitive_coroot_liuJ (hgen)`: every coroot of J is
primitive.

Non-vacuity (`Lemma11_1ExampleSL.lean`): `SL_{r+1}` with its diagonal torus satisfies
`PinnedSimplyConnectedOfType` for type `A_r` over every field (`pinnedSimplyConnectedOfType_SL`),
`ϖ_1` generates `X/Q` (`sup_eq_top_A`), and `lemma11_1_actual_SL` / `lemma11_1_actual_SL2`
apply the theorem with no remaining hypotheses (`J ≅ GL_{r+1}` itself is not formalized).

## Lemma 11.1(4) (p. 147)

`Lemma11_1DualGroupAssembly.lean`: **`lemma11_1_part4 (hgen)`**, for the actual J, with only the
paper's hypotheses (`k : Type`, as required by upstream `DualGroup`): J is reductive with split
maximal torus S, and for all dual groups `Jd` of J and `Gd` of G:
* `Ĵ` has simply connected derived group (`lemma11_1_part4_dualGroup`);
* a pinned homomorphism `φ : Ĵ → Ĝ` over `f = liuDualHom` exists, where `f` is the dual of `G ⊂ J`
  (`liuDualHom_weightMap`: on characters it is the actual restriction `ρ : X^*(S) → X^*(T_G)`);
* every such φ is surjective (faithfully flat; `PinnedHom.injective_coordHom`);
* its kernel A is central (`lemma11_1_part4_kernel`) and `1 → D(C) → Ĵ → Ĝ → 1` is exact, so
  A ≅ D(C) is a torus with `X^*(A) = C = coker(X_*(T_G) → X_*(S))`;
* `C ≃ Dual ℤ (ker ρ) = X_*(J/G)` canonically (`liuCokerEquiv_mk`), free of rank `#m`, and
  `dim A = #m` (`lemma11_1_part4_kernelDim`).
The key step "kernel ⊆ torus" is `isCentral_of_isNormal_of_le_of_ringKrullDim_eq`: in characteristic 0
a normal subgroup containing a central subgroup of the same dimension is central.
-/

end LiuV3.Statements
