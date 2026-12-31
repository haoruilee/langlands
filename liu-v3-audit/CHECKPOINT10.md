# Checkpoint 10 — actual torus character lattice and self-centralizer

Liu v3 Lemma 11.1(1)–(2), pp. 146–148.

## Self-centralizing actual split torus

`CentralGraphTorusMaximal.lean` establishes four declarations.
Naturality of the product torus coordinate map and the actual quotient
construct the image in J of every point of the original torus of G.
For any point of G × T whose image in J is in the centralizer of the
image torus S, universal commutation with those points, the closed
embedding of G and cancellation of the central supplementary factor
imply that its first component centralizes the original maximal torus.
The arbitrary-characteristic centralizer theorem for that torus then
places the first component in the torus. Comparison on every commutative
value algebra and faithfully flat Hopf-ideal contraction proves

  C_J(S) = S

as an equality of closed subgroup schemes, not merely of rational
points. Geometric maximality still needs the base-change bridge.

## Character lattice of the actual torus

`ActualTorusCharacters.lean` establishes eight declarations.
The center restriction used as an intermediate input in checkpoint 09
is constructed canonically from the actual center coordinate isomorphism
and the quotient of the original character lattice by the actual root
lattice. Its compatibility is proved, not assumed. Denote those character
groups multiplicatively by X and Z = X/Q, the supplementary lattice by
M and the weight map by W : M → X. For the lift q : X → X/Q the graph
restriction on the actual product torus is

  ρ(x,m) = q(x) q(W(m))⁻¹.

The product group algebra map and the actual restricted graph map
are identified on their generating group-like monomials.
The diagonalizable-group exact sequence for ker ρ → X × M → Z
has the same actual middle algebra and scheme-theoretic kernel as
checkpoint 09. The universal property of a faithfully flat quotient
then gives the actual identification

  O(S) ≅ k[ker ρ],

and its pullback to the product torus is precisely the inclusion of
the annihilating characters. All this is in arbitrary characteristic.
The weight map is still general: identifying the selected fundamental
weights, the shifted root-basis splitting and the pinning automorphism
equivariance in the paper are further obligations.

## Verification

Both new modules built successfully with Lake and passed
`lake env lean --trust=0` independently (exit 0).
The 12 newly listed declarations depend only on the three standard
Lean axioms. Combined historical records pass the allowlist for 192.
The independent checkpoint-08 aggregate and full dependency replay
continues to cover its original 175; it has not been re-run for the new 17.

## Remaining scope

Geometric maximality, actual root/coroot data, primitive coroots,
selected fundamental-weight basis and equivariance, exceptional
cocharacter calculations, dual groups. The full Lemma 11.1 is not
claimed. Lemma 8.1 retains the independent semantic review qualification.
