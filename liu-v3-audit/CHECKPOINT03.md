# Checkpoint 03 (work in progress, 2026-12-31)

New verified progress on Lemma 8.1:
1. Actual compact Haar Fourier uniqueness: `vectorAdeleQuotient_rational_fourier_unique_haar` derives separation of the quotient from the closed diagonal and compact Haar finiteness/positivity. No extra topological or measure assumptions beyond the actual Borel Haar measure are used.
2. The exact one-sided pairing hypothesis (ii) implies the required Fourier test: `pairing_coefficients_surjective` and `vectorAdeleQuotient_pairing_fourier_unique_haar` use surjectivity from X(F) to Y(F)^*, not perfectness or injection on X.
3. Actual algebraic group lifting: `ga_isDescentCoboundary` proves scalar additive fppf cocycle descent by the already proven Amitsur exactness. `hasTrivialDescentCocycles_extension` proves the nonabelian extension step; `SplitGaFiltered.hasTrivialDescentCocycles` derives triviality by induction through Ga-extensions of actual group schemes. `mapDomain_surjective_of_splitGaFiltered_kernel` gives surjectivity of every base-algebra-valued point map, and `exists_splitGaFiltered_quotient_section` gets an actual scheme morphism section by lifting the universal point of the affine quotient, rather than assuming a section. For the paper's connected F-split unipotent groups, the Ga filtration is the defining mathematical splitness data; matching the final group-scheme statements to this definition remains part of full assembly.
4. `quotientSectionPoints_mul_bijective` and `quotientSectionPoints_homeomorph` prove the algebraic and topological point-space product decomposition over actual base algebras, from the section. No homomorphism-section assumption.
5. `SplitGaFiltered.hasAdelicCompactCover` and `SplitGaFiltered.compactSpace_leftRationalQuotient` prove compact fundamental sets and compactness of the actual left rational quotient of the adelic points. This does not require parabolic radical or reductivity assumptions.

Remaining for Lemma 8.1: implement the paper's exact N,N',X,Y,N_X,N_Y, the compatible character extensions and commutator formula; construct/prove the specific quotient invariant Haar normalizations for these groups and the measure-disintegration/Fubini identities, then prove the nonvanishing implication with the original V and quantifiers. In particular an integral over all characters is not assumed to vanish, and right-translation closure of V is not imposed.

The paper's complete Lemmas 8.1 and 11.1 are not claimed proved. All new declarations listed in Audit.lean have actual individual strict-mode logs in checkpoint03-logs; combined logs preserve the earlier check. See the audit output for the exact count.

## Advance on Lemma 11.1
- `centerDefiningIdeal_eq_kerOfSurjective`, `centerCoordinateIso`,
  `mkQuotient_comp_centerCoordinateIso_hom`: the actual scheme-theoretic
  center is the diagonalizable group defined by the quotient of the
  maximal torus character lattice by roots, **in arbitrary characteristic**.
  This adapts Deicyde's characteristic-zero center proof using its
  proven arbitrary-characteristic centralizer of a split maximal torus.
  In particular no characteristic-zero restriction was added.
- `actualCenterCoordinateIso` chooses the canonical quotient by the
  closure of the nontrivial adjoint weights, so the identification of
  the center is derived, not supplied as an additional premise.
- `selectedWeightGraph`, `selectedWeightGraph_surjective`,
  `selectedWeightEnlargementLeft_surjective` and the canonical
  `actualWeightGraph`, `actualWeightEnlargementLeft_surjective`
  implement the inverse character restrictions in the antidiagonal
  graph and deduce a closed immersion of the original group into the
  central enlargement from generation of the actual center lattice.
  The remaining gap is to instantiate these selected characters as
  the actual indexed fundamental weights of the pinned split simple
  simply connected group and the free supplementary torus lattice,
  then prove the rest of the conclusions in the paper.

These nine listed declarations were compiled and checked individually with
`--trust=0`. Total **73** listed declarations pass the strict axiom allowlist
in the combined log (17 initial + 21 checkpoint 02 + 35 additional).
The supplied formalization remains incomplete: arbitrary characteristic
reductivity of the central quotient, derived group and center identities,
primitive coroots, pinning and Δ action, shifted-root basis/cocharacter κ,
exceptional numerical cases, dual groups, and complete Lemma 8.1 assembly.

For the next proof stage, do not reuse characteristic-zero-only reductive
image or semisimple perfectness results. For the finite central quotient
over arbitrary characteristic, use faithful-flat exactness and geometric
reducedness/smoothness of the quotient, then the reduced identity component
of the normal preimage of its unipotent radical over an algebraic closure.
A connected smooth solvable normal subgroup of the reductive source is a
torus; showing its quotient image is the unipotent radical gives a route
to triviality. This is a proposed proof route, **not a verified result**.
For Lemma 8.1, the quotient integration/Fubini identities are the next
major gap. TauCeti's finite-covolume unimodularity results and lattice
fundamental-domain API provide a route to the invariant quotient measures;
the general kernel/quotient integration and conjugation identities still
need proofs. No assumptions on their existence/compatibility may be
inserted in the final declarations.
