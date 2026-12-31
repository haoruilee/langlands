# Checkpoint 08 — actual center, derived group, and split torus image

Liu v3 Lemma 11.1(1), pp. 146–148. Three additional modules prove
scheme-level geometric conclusions for the existing actual central
graph quotient J = (G × T)/Z(G), stated generically for arbitrary G, T and
closed immersion Z(G) → T; instantiation with the paper's G_m^m is open.

## Center equals the supplementary torus

The images of the two factors of a point of the product multiply to
its image in J. The supplementary torus is universally central.
If a product point maps to the center of J, its first component
commutes universally with G: use the closed embedding of G into J
from the original selected-character generation condition, then
cancel the central second component. The graph relation identifies
the image of z in Z(G) with the inverse of the graph character in T,
i.e. the selected character restrictions (their instantiation as fundamental
weights is still open) rather than their inverse. Thus all such central points of J represented by product
points belong to T. The proof compares the extended Hopf ideals
on **all** commutative value algebras and contracts faithfully flat
along the quotient. It proves
`centralEnlargement_centerIso` and the compatibility of its map with
the original closed torus inclusion. This includes nonreduced
scheme-theoretic centers; it is not just equality of geometric points.

## Derived group equals G

The intrinsic meaning of simple algebraic group here is a
noncommutative group with no nontrivial proper smooth geometrically
connected normal closed subgroup (a property implied by the paper's split simple G;
this implication is not yet formalized). This is made explicit by
`IsSimpleAlgebraicGroup`, not by assuming G is perfect. Smoothness,
geometric connectedness and normality of the scheme-theoretic derived
subgroup prove perfection directly: simplicity leaves only the whole
group or the identity subgroup, and a trivial derived subgroup would
make G commutative. This works in every characteristic.

The derived Hopf ideal of G × T is then the kernel of projection to
G: the T factor is commutative and G is proved perfect. Dominant
coordinate maps carry scheme-theoretic derived ideals by contraction,
so the faithfully flat graph quotient yields
`centralEnlargement_derivedIso` with the original embedding of G.
The Lean assumptions are `IsSimpleAlgebraicGroup` for G and
surjectivity of the graph character map (the selected-character generation condition); no characteristic-zero
semisimple perfection theorem is used. In particular this does not yet
instantiate every root-datum formulation of the simple-group input.

## Split torus image

The actual subgroup that is the scheme-theoretic image of
T_G × T → J is now constructed. Its coordinate algebra embeds
in that of the actual split product torus, hence its group-like
elements span the coordinate algebra and it is a torus; therefore
it is a split torus. The image map is faithfully flat, and the inclusion
is a closed immersion. This does **not yet** prove that this image
is maximal, nor identify its character lattice with the explicit
lattice of Lemma 11.1(2).

## Verification

- CentralGraphCenter.lean: 9 audited declarations.
- CentralGraphDerived.lean: 5 audited declarations.
- CentralGraphTorus.lean: 5 audited declarations.
- `lake build Functoriality.LiuV3.CentralGraphCenter`: 13494 jobs, success.
- `lake build Functoriality.LiuV3.CentralGraphDerived Functoriality.LiuV3.CentralGraphTorus`: 13688 jobs, success.
- Each module independently passed `lake env lean --trust=0`; every
  printed transitive axiom set is restricted to the three standard
  axioms. Combined historical logs cover 175 declarations. No fresh
  aggregate Audit replay is claimed.

## Remaining scope

Prove maximality of the actual split torus image, identify the actual
character lattice and roots/coroots, derive the fundamental-weight
generation/basis and equivariance/ceiling constructions, the
exceptional-root-system computations, and the dual-group statement.
Lemma 8.1 remains as in checkpoint 06, awaiting independent semantic
review. Lemma 11.1 is not yet complete.
