# Checkpoint 09 — scheme-theoretic graph on the product torus

Liu v3 Lemma 11.1(1)–(2), pp. 146–148.

The new module `CentralGraphTorusExact.lean` proves the relation between
the actual graph inside G × T and its restriction to T_G × T.  In detail:

* `productTorusCoordinateMap_surjective`: the map of coordinate rings
  of the closed product of tori is surjective.
* `restrictedCentralGraphMap_comp`: restriction through the product
  torus is the original graph coordinate map, when the chosen center
  restriction agrees with restriction from G.
* `restrictedCentralGraphMap_surjective` and
  `restrictedCentralGraphIdeal`: the restricted graph is a closed
  subgroup scheme, and its Hopf ideal is the image of the original graph
  ideal. These statements are not just identities on field-valued points.
* `centralEnlargementTorus_exact`: the actual split torus image from
  checkpoint 08 fits into the short exact sequence with the original
  restricted graph, with faithfully flat quotient projection and the
  scheme-theoretic kernel computed explicitly.

The compatibility of the center restriction is an explicit input to
this **intermediate** exactness theorem. The previous canonical center
identification provides the intended construction; that connection
and the identification of this quotient torus with the annihilating
character lattice still require the next bridge and its Lean replay.
The module does not assert the full paper lemma under an extra
assumption. It applies in arbitrary characteristic.

## Verification

The new module passed `lake env lean --trust=0` (exit 0).
The five printed declarations have only `propext`,
`Classical.choice`, and `Quot.sound` among their transitive axioms.
Combined historical logs pass the allowlist for 180 listed
declarations. No fresh aggregate Audit replay is claimed.

## Remaining scope

Canonical center restriction, actual character-lattice identification,
geometric maximality, root/cocharacter maps, fundamental-weight basis
and pinning equivariance, numerical exceptional cases, dual groups.
Lemmas 8.1 and 11.1 retain the review and completion qualifications from
checkpoint 08.

Lake also built the new module successfully in the combined build (see build excerpt in checkpoint09-logs).
