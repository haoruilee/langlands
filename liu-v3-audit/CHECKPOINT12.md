# Checkpoint 12 — rank of the actual torus and root-lattice bridge

Liu v3, Lemma 11.1(1)–(2), pp. 146–148.
This checkpoint extends the user's 231-declaration assembled geometry
and Dynkin-lattice development at 56fa3944b86c702f91a3f50f394dc5412ac42df3.
It does not replace that work.

## Actual rank r + m

`ActualTorusRank.lean` fills the rank obligation left open in
`Lemma11_1Geometry.lean`.

* `splitTorusCoordinate_krullDim`: the coordinate algebra of a
  split torus has Krull dimension equal to its rank.
* `actualEnlargementTorus_krullDim`: for a semisimple original group,
  the restricted graph is finite even when it is nonreduced.
  The actual torus quotient map is therefore an isogeny, and
  the actual torus image has dimension r + m.
* `actualEnlargementTorus_rank`: any parametrization whose defining
  ideal equals that of the actual torus image has rank precisely r + m.
* `actualEnlargement_splitMaximalTorus_rank`: the paper's generating
  selected characters produce an actual split maximal torus
  parametrization of rank r + m, preserving its original defining ideal.
  This uses the actual geometric-maximality result
  `centralEnlargementTorus_splitMaximal` from the user's extension.

## Root-lattice bridge

`ActualRootLatticeBridge.lean` identifies the root lattice used to
construct the **actual** center with the integral root span of
`Functoriality.SplitMaximalTorus.rootDatum`, the actual group's
root datum constructed from its adjoint weights:

* `actualRootLattice_toAddSubgroup_eq_rootSpan`
* `actualRootLattice_mem_iff_of_rootDatumEquiv`

The latter transports membership along an isomorphism of actual root
data. It is a bridge for the Dynkin-type lattice model, not an assumption
that the actual group already satisfies the conclusions of the paper.
Identifying a pinned simply connected group's root datum with its
Dynkin model and transporting the selected weight map remain open.

## Verification

Both modules built successfully with Lake and individually passed
`lake env lean --trust=0` (exit 0). Six new declarations depend only
on the prescribed three standard axioms. The user's prior aggregate
231-declaration, full-dependency-closure leanchecker replay is preserved.
Its log concatenated with the two new strict checks passes the
allowlist for 237 listed declarations. There is no new claim of a full
237-declaration closure replay.

Remaining: actual Dynkin/root-data and selected fundamental-weight
identifications, coroot primitivity, the actual equivariant shifted
torus decomposition and cocharacter results, and actual dual-group
short exact sequence. The full Lemma 11.1 is not claimed.
