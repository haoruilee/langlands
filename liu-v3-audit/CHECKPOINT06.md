# Checkpoint 06 — canonical preimages for Lemma 8.1

Version 3, Lemma 8.1 (p. 93). The single given quotient is an actual
short exact sequence of affine group schemes with split unipotent kernel.
For the coordinate projection e from the product of the vector groups
onto either factor, let I be its Hopf ideal kernel. The preimage is the
closed subgroup whose coordinate algebra is O(N)/(I O(N)). TauCeti's
proved generic base-change exactness theorem supplies the short exact
sequence, and the canonical quotient/kernel isomorphisms identify its
two endpoints with the original factor and N'. No new mathematical
assumption is used for the preimage sequences. The two product
projections are proved surjective using tensors with the unit.

## New declarations
- CanonicalPreimage.lean: 5 audited declarations; closed embedding,
  commuting squares, exactness, finite type.
- CanonicalRootExchange.lean: 3 audited declarations; both coordinate
  projections are surjective and the nonvanishing result
  `LiuV3.lemma8_1_canonical_preimages` follows from the main proof in
  checkpoint 05. Neither preimage, its exact sequence, nor the
  compatibility squares are independent hypotheses of this theorem.
- Existing results prove existence and uniqueness of the invariant
  probability measures used in the statement. Their normalization is
  harmless for a nonvanishing claim. Borel measurable structures are
  the standard structures determined by the quotient topology.

## Verification
- `lake build Functoriality.LiuV3.CanonicalPreimage`: 7797 jobs, success.
- `lake build Functoriality.LiuV3.CanonicalRootExchange`: 10928 jobs,
  success (including the entire 8.1 implementation closure).
- Separate `lake env lean --trust=0` checks for both new modules passed.
  Their eight printed transitive axiom sets are exactly
  `propext, Classical.choice, Quot.sound`.
- Combined historical strict-check outputs: 146 listed declarations.
  The aggregate Audit module was not rerun from a clean environment;
  the logs record each new module's individual strict replay. No
  disallowed axiom is present in any listed dependency closure.

## Remaining scope
Lemma 8.1's canonical actual-group nonvanishing statement is now
proved. Independent statement review is still required before claiming
author acceptance. Lemma 11.1 remains incomplete: split reductivity of
the actual central enlargement, its derived group, center and maximal
torus, fundamental weights, primitive coroots, equivariant splitting,
cocharacter formula and exceptional cases, and dual group.
