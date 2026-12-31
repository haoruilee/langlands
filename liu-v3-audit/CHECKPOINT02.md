# 2026-12-31 checkpoint 02: actual rational frequencies (work in progress)

The previous 17-declaration aggregate trust-0 audit remains in
`checkpoint01-axioms.log`. The cloud instance restarted between runs, so
the earlier verified source archive was restored exactly and the pinned
dependencies were fetched again. New modules were compiled independently
and checked with `lake env lean --trust=0 <module>.lean`; the individual
logs are in `checkpoint02-logs/`.

## Advance on Lemma 8.1
The scalar global-field rational-frequency step (Weil 1964 no. 29,
as used here for the compact quotient) is now proved, not postulated:
- `finiteField_mulShift_bijective` and
  `existsUnique_linearFunctional_of_addChar` derive linearization of any
  additive character on a vector space over the *finite exact constant field*.
- `exists_weilDifferential_of_bounded_character` and
  `repartitionCharacter_rational_frequency` use actual function-field
  repartitions and TauCeti's proof that Weil differentials are
  one-dimensional over F. Boundedness is an intermediate premise only,
  not a new assumption on the final adelic statement.
- `repartitionToAdele`, `repartitionToAdele_mul`,
  `denseRange_repartitionToAdele` embed the actual repartitions and prove
  density in the full restricted product over all places, not just finite
  adeles of a chosen affine model.
- `finiteRange_adele_character`, `isOpen_adele_character_kernel`,
  `exists_divisor_box_subset` and
  `bounded_repartition_of_continuous_adele_character` derive the
  boundedness and nontriviality detection needed to apply the differential
  argument. A nontrivial constant-field character is constructed from
  Mathlib's finite character cardinality theorem.
- `adele_character_rational_frequency`: for any nontrivial continuous
  additive character ψ₀ on A trivial on F, every continuous additive
  character χ on A trivial on F satisfies
  χ(a)=ψ₀(ca) for some c∈F. No asserted self-duality or frequency
  data is taken as an extra assumption.
- `vector_adele_character_rational_frequency`: the same actual classification
  for finite-dimensional additive adelic groups (coordinates for Ga^r).
  For every continuous χ trivial on F^r there exists b∈F^r with
  χ(a)=ψ₀(Σᵢ bᵢaᵢ).

This is a faithful prerequisite, not the entire root-exchange lemma.
The exact root-exchange nonvanishing theorem must still establish actual
split-unipotent group quotients, sections and rational lifts, the specific
quotient Haar measures/disintegration, the conjugation/character relation
and Fourier coefficient identities for the paper's V. The one-sided
pairing assumption must not be strengthened. Lemma 11.1 is still incomplete
as well; do not conflate any building block with the final statements.

The final integration for this checkpoint has also passed:
- `scalarRationalFrequency` and `rationalFrequency` construct the actual
  functions on the quotient A/F and its finite powers.
- `vectorAdeleQuotient_character_rational_frequency` identifies every
  continuous character of the actual compact vector adelic quotient with
  a rational-frequency function.
- `vectorAdeleQuotient_rational_fourier_unique` combines the classification
  and Bochner integral Fourier uniqueness: if the integral against
  every rational frequency vanishes, the locally constant function is zero.

All five of these declarations passed compilation and an independent
`lean --trust=0` invocation. The checkpoint has **38** listed declarations
with only the three permitted axioms (17 from checkpoint 01 and 21 new).
The combined log is a concatenation of the actual earlier aggregate and
new per-module strict-check outputs, not a claim of having rerun the entire
aggregate after restoration. `verify.sh` runs the aggregate audit in a
reproducible pinned checkout. No new results are assumed without proof.
