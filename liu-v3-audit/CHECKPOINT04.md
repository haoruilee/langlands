# Checkpoint 04 (work in progress, 2026-12-31)

## Lemma 8.1: actual invariant integration

The source overlay now derives the probability measure and integration
machinery on the paper's split-unipotent adelic groups, rather than
postulating an averaging operation.

* `LocallyEllipticExtension.lean`: proves local ellipticity of a topological
  group extension with locally elliptic kernel and quotient and continuous
  pointed section. For a compact set, bound the quotient coordinates and
  the section defects, bound their conjugates inside a compact open
  kernel subgroup, then intersect conjugates to obtain the stable compact
  open subgroup of the full extension.
* `SplitUnipotentLocallyElliptic.lean`: proves that an actual split Ga
  filtration of Hopf-algebraic groups gives local ellipticity of their
  actual adelic points. Ga uses a compact open additive subgroup and
  contraction uniformly on compact sets by adelic units near zero.
  Extensions use the real scheme section proved in checkpoint 03 and
  the homeomorphic identification of the actual kernel. Thus a compact
  open subgroup meeting every left rational coset is a theorem, not an
  extra hypothesis such as being a parabolic radical.
* `SplitUnipotentMeasure.lean`: discreteness and closedness of the
  diagonal rational subgroup, cutoff measure of finite covolume,
  unimodularity of the adelic group, normalized probability on periodic
  functions, integrability, and right-translation invariance.
* `SplitUnipotentQuotientMeasure.lean`: pushes the normalized cutoff
  to the actual coset space; inversion identifies Mathlib's right cosets
  with the left cosets used in the paper. Proves probability and action
  invariance. This is not an assumed Haar measure on a non-group quotient.
* `QuotientMean.lean`: existence and uniqueness of the actual invariant
  probability measure, equality of the compact-open mean with its
  integral, averaging in stages for actual group-scheme morphisms,
  and compatibility of the mean with a surjective map to a compact
  quotient group (by pushforward of Haar probability).
* `VectorSchemePoints.lean` and `VectorSchemeQuotient.lean`: bridge the
  paper's actual affine vector groups Spec(Sym M) to finite-dimensional
  coordinates, natural in every value algebra, and prove that the map to
  the compact vector quotient is a continuous open surjection whose
  kernel is exactly the diagonal rational points. This connects the
  actual schemes to the Fourier test proved in checkpoints 02/03.
* `WeightedMean.lean`: proves genuine character-weighted integration in
  stages, equivariance under kernel translation, invariance under right
  symmetries of the original function, and rational-normalizer change of
  variables using continuous group automorphisms. These results depend
  on proven mean identities rather than assuming them as fields.

* `SchemeWeightedMean.lean`: explicitly instantiates weighted integration
  in stages and weighted kernel translation for the actual group-scheme
  point maps, and constructs conjugation by an adelic point as a continuous
  automorphism of the actual scheme kernel. It derives invariance of the
  partial Fourier coefficient under rational points of the larger group
  from the extension of the character to that group, without assuming
  character conjugation invariance separately.

## Remaining obligations

The complete nonvanishing proposition in Lemma 8.1 is still open:
instantiate the original subgroup schemes N, N', N_X, N_Y and their
preimages in the two actual vector groups, the compatible characters
and commutator formula, prove descent of the twisted function to the
vector quotient and its local constancy, and combine the Fourier
coefficients with the actual pairing hypothesis and the original
quantifiers over V and g. No right-translation closure of V or stronger
pairing hypothesis may be added.

There is no new claim for Lemma 11.1 beyond checkpoint 03. Its actual
central quotient, characters and embeddings are proved there, while
arbitrary-characteristic reductivity, the derived and center identities,
the primitive coroots, the fundamental weight and pinning/Delta
specializations, kappa and its numerical cases, and the actual dual
group sequence remain separate proof obligations.

Strict checks: **112 listed declarations** (73 earlier plus 39 new). Each newly listed declaration is independently checked by
`lake env lean --trust=0` in the named source module. The combined
allowlist log preserves earlier checkpoint logs and adds the new ones.
The complete aggregate command in verify.sh is reproducible but has not
been rerun after the cloud-machine reset. The two complete original
lemmas are not certified by this intermediate result audit.
