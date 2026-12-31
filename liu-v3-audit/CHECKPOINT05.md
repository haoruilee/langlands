# Checkpoint 05: actual root exchange on preimage diagrams

Source: Jihao Liu, liuxiv:2612.0205v3, Lemma 8.1, p. 93. The
mathematical argument has been assembled on actual affine algebraic
groups, their adelic points, rational subgroups and quotient integrals.
The presentation specifies the preimages by short exact commuting
diagrams. This is not a claim that every geometric object has been
constructed canonically from a smaller input signature in Lean.

## New modules

- `ExactPreimage.lean`: verifies on **every** algebra-valued point
  that a commuting short exact diagram over the same split kernel
  represents the inverse image of the vector summand. This uses the
  proved split-unipotent descent theorem to lift the quotient point,
  rather than an assumed lifting map.
- `WeightedDescent.lean`: derives the open quotient map from a scheme
  section; derives its kernel as a rational lift times a kernel adelic
  point; proves right-stabilizer local constancy, character-weighted
  invariance and descent to the actual vector quotient.
- `VectorExtension.lean`: proves compact-open exhaustion and compact
  rational-coset coverage of the actual extensions of vector groups.
  The continuity of a complex character implies local constancy, by
  van Dantzig's theorem and the no-small-subgroups theorem for complex
  units. Thus local constancy and the preimage groups' compact-open
  covering conditions are not independent hypotheses. Derives the
  unique normalized invariant quotient probability and proves the
  weighted mean equals the quotient integral.
- `SchemeRootExchange.lean`: derives the translation/commutator
  exchange identity and the nonvanishing implication for one fixed
  function. Vanishing of all Y-periods forces all rational Fourier
  coefficients of the descended partial coefficient to vanish; the
  one-sided surjective pairing suffices. Then the partial coefficient
  vanishes, contradicting the X-period witness. No V translation closure,
  finite quotient hypothesis or two-sided perfect pairing is asserted.

- `ActualRootExchange.lean`: represents the actual vector product
  via the tensor product of its symmetric coordinate Hopf algebras;
  proves its adelic commutativity, the actual commutator lift to N',
  and scalar extension of the paper's bilinear pairing. The declarations
  `lemma8_1_preimage_diagram` and `lemma8_1_quotient_integrals`
  give the existential nonvanishing implication for a space V of
  left-rational-periodic, right-smooth functions on G(A). The same
  witness function works on the Y side. The latter uses actual
  normalized invariant measures on the rational quotients.

## Scope

The canonical construction of both preimage coordinate Hopf algebras
from a single input exact sequence remains a separate semantic
formalization obligation; the proved exact-diagram preimage theorem
verifies the meaning of the diagrams on all base algebras. We do not
equate a successful kernel axiom audit with independent verification
that the Lean interface exactly matches all original geometric data.
The 11.1 arbitrary-characteristic enlargement proof is unchanged
from checkpoint 03/04 and remains incomplete.

All files preserve upstream pinned versions and Apache-2.0 licensing.
The publisher's PDF is not included.

## Verification

Successful targeted Lake build: `Functoriality.LiuV3.ActualRootExchange` (10920 jobs). The individual new modules are audited with `lean --trust=0`; combined logs also contain the previously audited declarations. This is a source-only overlay, not a compiled dependency bundle.

Combined audit: 138 declarations, 38 implementation modules and Audit.lean. All 26 new declarations passed individual strict kernel checks. The entire combined aggregate was not rerun in this restored environment.
