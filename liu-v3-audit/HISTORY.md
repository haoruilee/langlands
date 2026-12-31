# Development history (checkpoints 01–09, the 2026-12-31 replay, and the tidy-up)

This file condenses the former `CHECKPOINT02.md` … `CHECKPOINT09.md`. The
per-checkpoint strict-check logs are kept as they were: `checkpoint01-axioms.log`
and `checkpointNN-logs/`. `axioms.log` is the concatenation of
`checkpoint01-axioms.log` and all `checkpointNN-logs/*trust0.log`. It is a historical
record, **not** the output of one aggregate run. Until the 2026-12-31 replay, each
checkpoint was checked per module with `lake env lean --trust=0 <module>.lean`,
because the cloud machine was reset between runs. The verified source archive was
restored exactly each time, and the pinned dependencies were fetched again. Several
names in these historical logs were later removed in the tidy-up (see the end of this file).

| CP | Main content | New audited decls | Running total |
|---|---|---|---|
| 01 | Fourier expansion and uniqueness on compact abelian groups and on the vector adelic quotient; central graph quotient J and its embeddings; abstract torus lattices | 17 (single aggregate run of the then `Audit.lean`) | 17 |
| 02 | Rational frequencies (Weil 1964, no. 29) on the actual adeles | 21 | 38 |
| 03 | Haar Fourier uniqueness, one-sided pairing, split-unipotent descent, sections, compactness; center of G in arbitrary characteristic; selected-weight graph | 35 | 73 |
| 04 | Local ellipticity, invariant quotient measures, compact-open means, vector-group bridge, weighted means | 39 | 112 |
| 05 | Root exchange on exact preimage diagrams (`lemma8_1_quotient_integrals`) | 26 | 138 |
| 06 | Canonical preimages: `lemma8_1_canonical_preimages` | 8 | 146 |
| 07 | J smooth, geometrically connected, central isogeny, reductive (any characteristic) | 10 | 156 |
| 08 | Center of J = T, derived group of J = G, split torus image | 19 | 175 |
| 09 | Exactness of the restricted graph on the product torus | 5 | 180 |

## Checkpoint 01
Eight implementation modules were built, and `lake env lean --trust=0
Functoriality/LiuV3/Audit.lean` exited 0 (`checkpoint01-axioms.log`). It covered
17 declarations: the finite-character Fourier bridge on compact abelian groups
(constructed finite quotient, not supplied data), Bochner-integral Fourier uniqueness
for a finite full-support measure, its form on the actual vector adelic quotient
`VectorAdeleQuotient`, and the actual central graph quotient
(`centralGraphMap_surjective`, `centralGraphIdeal_isCentral`,
`centralEnlargement_exact`, `centralEnlargement_finiteType`, and the two closed
embeddings `centralEnlargementLeft_surjective` (given a closed immersion Z(G) → T)
and `centralEnlargementRight_surjective` (unconditional)). It also covered the
abstract lattice results `graphCharacterRestriction_surjective`,
`enlargementCharacters_eq_ker`, `enlargementCharacterEquiv`,
`enlargementCoordinateEquiv(_center_single)`, `torusGraph_exact` and the F₂ test
`rankOneTorusGraph_exact_charTwo`.

## Checkpoint 02: rational frequencies (Lemma 8.1)
The scalar global-field rational-frequency step is proved, not postulated:
linearization of additive characters over the finite exact constant field
(`finiteField_mulShift_bijective`, `existsUnique_linearFunctional_of_addChar`).
Actual repartitions and TauCeti's one-dimensionality of Weil differentials over F
give `exists_weilDifferential_of_bounded_character` and
`repartitionCharacter_rational_frequency`. Boundedness is an intermediate premise
only. The repartitions embed densely in the full restricted product over **all**
places (`repartitionToAdele…`). Boundedness and nontriviality detection follow
(`finiteRange_adele_character`, `isOpen_adele_character_kernel`,
`exists_divisor_box_subset`, `bounded_repartition_of_continuous_adele_character`);
a nontrivial constant-field character comes from Mathlib's character count. Hence
`adele_character_rational_frequency`: for any nontrivial continuous ψ₀ on 𝔸 trivial
on F, every continuous χ on 𝔸 trivial on F is a ↦ ψ₀(ca) for some c ∈ F. No
self-duality is assumed. The vector version is `vector_adele_character_rational_frequency`,
and `vectorAdeleQuotient_rational_fourier_unique` combines it with Fourier uniqueness.

## Checkpoint 03: descent and compactness (8.1); center (11.1)
* `vectorAdeleQuotient_rational_fourier_unique_haar`: separation of the quotient from
  the closed diagonal and compact Haar finiteness/positivity, with no extra
  topological or measure assumptions.
* `pairing_coefficients_surjective`, `vectorAdeleQuotient_pairing_fourier_unique_haar`:
  hypothesis (ii) is used exactly as stated (surjectivity X(F) → Y(F)^*). Neither
  perfectness nor injectivity on X is assumed.
* fppf descent: `ga_isDescentCoboundary` (additive Amitsur exactness),
  `hasTrivialDescentCocycles_extension` (nonabelian extension step),
  `SplitGaFiltered.hasTrivialDescentCocycles`. Hence surjectivity on points over every
  base algebra (`mapDomain_surjective_of_splitGaFiltered_kernel`) and an actual scheme
  section (`exists_splitGaFiltered_quotient_section`), lifted from the universal point
  rather than assumed. For the paper's connected F-split unipotent groups, the G_a
  filtration (`SplitGaFiltered`) is the defining splitness data.
* `quotientSectionPoints_mul_bijective`, `quotientSectionPoints_homeomorph`: the
  algebraic and topological product decomposition of points. The section is not
  assumed to be a homomorphism.
* `SplitGaFiltered.hasAdelicCompactCover`: compact fundamental sets for split-unipotent
  adelic points, with no parabolic-radical or reductivity assumptions.
* 11.1: `centerDefiningIdeal_eq_kerOfSurjective`, `centerCoordinateIso`: the
  scheme-theoretic center is the diagonalizable group of X*(T)/(roots) **in arbitrary
  characteristic**. This adapts Deicyde's characteristic-zero proof (file
  `CenterCharacters.lean`) using its arbitrary-characteristic centralizer theorem.
  `actualCenterCoordinateIso` picks the canonical quotient. `selectedWeightGraph…`,
  `actualWeightGraph`, `actualWeightEnlargementLeft_surjective`: generation of the
  center lattice by the selected characters gives the closed immersion G ⊂ J.
  Instantiating these with the fundamental weights of a pinned simply connected G
  remains open.

## Checkpoint 04: invariant integration (8.1)
Local ellipticity of topological extensions with continuous pointed section
(`LocallyEllipticExtension`) and of split-unipotent adelic points
(`SplitUnipotentLocallyElliptic`): a compact open subgroup meeting every rational
coset is a theorem, not a hypothesis. The measure files (`SplitUnipotentMeasure`,
`SplitUnipotentQuotientMeasure`, `QuotientMean`) gave discreteness and closedness of
rational points, finite covolume, unimodularity, an explicit coset probability
measure, existence and uniqueness of the invariant probability measure, and the
identification of the compact-open mean with the quotient integral. Most of them were
later found unused by the final theorem; see the tidy-up. `VectorSchemePoints`/`VectorSchemeQuotient`: Spec(Sym M) points are
coordinates over every algebra, and the map to the compact vector quotient is a
continuous open surjection with kernel the rational points. `WeightedMean`,
`SchemeWeightedMean`: character-weighted means in stages, kernel equivariance,
rational-normalizer change of variables, conjugation automorphisms. These are
proved, not assumed as structure fields.

## Checkpoint 05: root exchange on exact diagrams (8.1)
`ExactPreimage`: a commuting short exact diagram over the same split kernel is the
inverse image on **every** algebra-valued point (via descent, no assumed lift).
`WeightedDescent`: the open quotient map, its kernel, local constancy and descent to
the vector quotient. `VectorExtension`: compact-open exhaustion of vector-group
extensions. Continuity of a complex character implies local constancy (van Dantzig
and no small subgroups of ℂˣ). The unique normalized invariant quotient probability
is constructed, and the weighted mean equals the quotient integral. `SchemeRootExchange`:
the commutator exchange identity and nonvanishing for one function. All
Y-periods vanishing forces all rational Fourier coefficients to vanish (one-sided
pairing suffices). `ActualRootExchange`: the vector product as a tensor product of
symmetric Hopf algebras, the commutator lift to N′, scalar extension of the pairing,
and `lemma8_1_quotient_integrals`. No translation closure of V, finite-quotient
hypothesis or perfect pairing is used. At this stage the preimages were inputs
(exact diagrams). Build: `ActualRootExchange` 10920 jobs.

## Checkpoint 06: canonical preimages (8.1)
For the coordinate projection e of X ⊕ Y onto a factor, with Hopf kernel I, the
preimage has coordinate algebra O(N)/(I·O(N)). TauCeti's base-change exactness gives
its exact sequence, and the canonical quotient/kernel isomorphisms identify the
endpoints with X (resp. Y) and N′. The two projections are surjective (tensor with
1). `lemma8_1_canonical_preimages` follows from checkpoint 05. Neither preimage, nor
its exact sequence, nor the squares is a hypothesis. Existence and uniqueness of the
invariant probability measures used in the statement are proved
(`existsUnique_vectorExtension_adelicQuotientProbability`). Their normalization is
harmless for a nonvanishing claim, and the Borel structures are the standard ones.
Builds: `CanonicalPreimage` 7797 jobs, `CanonicalRootExchange` 10928 jobs.

## Checkpoint 07: reductivity of J (11.1(1))
J is smooth, geometrically connected and reductive with no characteristic
assumption. The graph of the full scheme-theoretic center gives a central isogeny
G × T → J. The kernel is finite because the center of a semisimple group is finite,
not because it is reduced. Proof route: let T′ be the normal-coinvariant quotient of
T by the embedded center. T′ → T is faithfully flat and finite, and T′ is a torus.
G_ad is semisimple (TauCeti's arbitrary-characteristic central-isogeny theorem).
G × T → G_ad × T′ kills the graph, hence factors through J. The map J → G_ad × T′ is
finite and faithfully flat. TauCeti's isogeny-cover theorem then gives reductivity
of J. Builds: `CentralGraphGeometry` 13876 jobs, `CentralGraphReductivity` 15462 jobs.

## Checkpoint 08: center, derived group, split torus image (11.1(1))
Stated generically for arbitrary G, T and a closed immersion Z(G) → T. The
instantiation with G_m^m is open.
* Center: T is universally central in J. A product point that is central in J has
  first component universally commuting with G (via G ⊂ J). The graph relation
  identifies the image of z ∈ Z(G) with the inverse graph character in T, i.e. the
  selected character restrictions themselves (their instantiation as fundamental
  weights is open). Extended Hopf ideals are compared over **all** value algebras and
  contracted along the faithfully flat quotient. Result: `centralEnlargement_centerIso`
  and its compatibility with T ⊂ J, including nonreduced centers.
* Derived group: `IsSimpleAlgebraicGroup` means noncommutative with no nontrivial
  proper smooth geometrically connected normal closed subgroup. The paper's split simple
  G should satisfy this, but **the implication is not formalized**. Smoothness,
  geometric connectedness and normality of the scheme-theoretic derived subgroup give
  perfection directly in every characteristic (no characteristic-zero perfection
  theorem). The derived ideal of G × T is the kernel of projection to G, and is carried
  through the faithfully flat quotient: `centralEnlargement_derivedIso`.
* Torus: the scheme-theoretic image of T_G × T in J is a split torus (its coordinate
  algebra embeds in that of the split product torus). The image map is faithfully flat,
  and the inclusion is a closed immersion. Maximality and the character lattice of
  11.1(2) are **not** proved.
Builds: `CentralGraphCenter` 13494 jobs; `CentralGraphDerived`+`CentralGraphTorus` 13688 jobs.

## Checkpoint 09: restricted graph on the product torus (11.1(1)–(2))
`productTorusCoordinateMap_surjective`, `restrictedCentralGraphMap_comp`,
`restrictedCentralGraphMap_surjective`, `restrictedCentralGraphIdeal`,
`centralEnlargementTorus_exact`: the split torus image of checkpoint 08 is the quotient
of T_G × T by the restricted graph, as a scheme-theoretic short exact sequence. The
compatibility of the center restriction is an explicit input to this
**intermediate** theorem. Connecting it to the canonical center identification, and
identifying this torus with the character lattice of 11.1(2), remain open.

## 2026-12-31 fresh replay (`replay-20261231/`)
This replay covers the checkpoint-08 set of 175 declarations, in a fresh pinned
checkout after `bootstrap-cache.sh`. `lake build Functoriality.LiuV3.Audit`
completed (18245 jobs). The `--trust=0` aggregate run gave 175 rows, and `audit.py`
passed. The full dependency closure was exported with `leanexport` and accepted by
`leanchecker --from-export`, and the export contains exactly propext,
Classical.choice and Quot.sound. The five checkpoint-09 declarations were then checked
per module only.

## 2026-12-31 tidy-up (readability)
No statement of a kept declaration changed. The type of `lemma8_1_canonical_preimages`
was compared with the pre-tidy-up build: it has the same expression hash and the same
`pp.all` text, and every overlay definition its type depends on also has the same
hash. The following changes were made.
* Merged files: `AdditiveDescent` → `SplitUnipotentDescent`; `CompactFourier`,
  `FourierUniqueness` → `AdelicFourier`; `ExactPreimage` → `CanonicalPreimage`;
  `QuotientMean` → `WeightedMean`; `SplitUnipotentTopology` → `SplitUnipotentSection`;
  the two abbreviations `AdelicSchemePoints`, `RationalSubgroup` of
  `SplitUnipotentMeasure` → `SchemeWeightedMean`.
* Deleted, unused by any final theorem (they were superseded intermediate versions):
  the file `SplitUnipotentQuotientMeasure` (explicit coset measure), the cutoff-measure
  part of `SplitUnipotentMeasure`, `lemma8_1_preimage_diagram` (weighted-mean form,
  superseded by `lemma8_1_quotient_integrals`), and 24 audited declarations in all:
  `mapDomain_surjective_of_ga_kernel`, `vectorAdeleQuotient_fourier`,
  `SplitGaFiltered.{existsUnique_adelicQuotientProbability, compactOpenMean_eq_adelicQuotientIntegral}`,
  `splitGaFiltered_compactOpenMean_compactOpenMean`, `schemeWeightedMean_stages`,
  `SplitGaFiltered.compactSpace_leftRationalQuotient`, `discreteTopology_rationalSubgroup`,
  `isClosed_rationalSubgroup`, `SplitGaFiltered.{exists_isCompact_rational_mul_eq_univ,
  isFiniteMeasure_adelicCutoff, isMulRightInvariant_adelicHaar,
  isProbabilityMeasure_adelicQuotientCutoff, integrable_adelicQuotientCutoff,
  integral_adelicQuotientCutoff_mul_right, isProbabilityMeasure_adelicCosetMeasure,
  smulInvariantMeasure_adelicCosetMeasure}`, `continuous_leftCosetProjection`,
  `leftCosetProjection_rational_mul`, `leftCosetProjection_mul_right`,
  `exists_splitGaFiltered_point_decomposition`, `exists_splitGaFiltered_points_homeomorph`,
  `vectorSchemeQuotientMap_surjective`, `lemma8_1_preimage_diagram`. The unaudited
  `isDiscrete_range_algebraMap` was also deleted.
* Kept on purpose although not used by the final proof, because they confirm that the
  statement means what it should: `schemeExactDiagram_preimage_points`, the new
  `preimage_points` (the canonical N_X is the inverse image on all algebra-valued points)
  and `existsUnique_vectorExtension_adelicQuotientProbability`.
* Added `Statements.lean`, the reader's entry point, with 13 restatements. Each has a
  type syntactically identical to the original theorem's. Audit set: 180 − 24 + 1
  (`preimage_points`) + 13 = 170 declarations.
* The eight `CHECKPOINT0x.md` files were condensed into this file.

## Checkpoint 10 (2026-12-31): actual torus character lattice and self-centralizer

Liu v3 Lemma 11.1(1)–(2), pp. 146–148.

### Self-centralizing actual split torus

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

### Character lattice of the actual torus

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

### Verification

Both new modules built successfully with Lake and passed
`lake env lean --trust=0` independently (exit 0).
The 12 newly listed declarations depend only on the three standard
Lean axioms. Combined historical records pass the allowlist for 192.
The independent checkpoint-08 aggregate and full dependency replay
continues to cover its original 175; it has not been re-run for the new 17.

### Remaining scope

Geometric maximality, actual root/coroot data, primitive coroots,
selected fundamental-weight basis and equivariance, exceptional
cocharacter calculations, dual groups. The full Lemma 11.1 is not
claimed. Lemma 8.1 retains the independent semantic review qualification.

## 2026-12-31: Lemma 11.1 extension (merged with checkpoint 10: 231 declarations)

* `Lemma11_1GeometryMaximal.lean`: the image of T_G × T in J is a split **maximal** torus
  (`centralEnlargementTorus_splitMaximal`). Upstream results for central extensions by tori do
  not apply, because G × T → J has finite kernel Z(G); instead, a geometric point of the
  centralizer lifts to G × T, and C_G(T_G) = T_G (`centralizerHopfIdeal_eq_definingIdeal`).
* `Lemma11_1Geometry.lean`: `lemma11_1_part1` assembles 11.1(1) on the paper's data
  T = G_m^m with the graph z ↦ (ϖ_i(z)⁻¹), under G semisimple and perfect.
* `Lemma11_1Lattice*.lean`: 11.1(2), (3) and the lattice part of (4) in the lattice model,
  for every Dynkin type, with the numerical cases checked by `decide`.
* Each new file was reviewed by an independent referee against the paper. Verdicts:
  faithful with caveats; the caveats (rank of T_J, coroot primitivity, lattice model only,
  dual group) are recorded in README.md. `audit.py`: PASS, 231 declarations;
  `leanchecker` re-check of the full closure: see `replay-20261231-final/`.

## 2026-12-31: round 2

* `Lemma11_1Rank.lean`: the split maximal torus of J has rank r + m
  (`centralEnlargementTorus_splitMaximal_rank`). It uses `actualEnlargementTorusCharacterIso` and the finiteness of
  Z(G) for semisimple G (TauCeti, every characteristic), so ker ρ is free of rank r + m.
  `lemma11_1_part1` now states the rank.
* `Lemma11_1LatticePrimitive.lean`: every coroot is primitive in X_*(T_J), in the lattice model
  (`isPrimitive_cocharOfG_coroot`), by the paper's argument.
* `Lemma11_1PerfectRoot/Torus/Perfect.lean`: every semisimple G with a split maximal torus is perfect
  (`derivedDefiningIdeal_eq_bot_of_semisimple`), in every characteristic including 𝔽₂ and 𝔽₃. Root groups lie in D(G)
  by the commutator ⁅α∨(c), x_α(b)⁆ = x_α((c²−1)b) at a universal point over k[a][c][(c³−c)⁻¹]; the coroots then
  give T ⊂ D(G); upstream's generation theorem `RootGroups.eq_bot_of_le_ker` concludes.
  `lemma11_1_part1_of_semisimple` is 11.1(1) without the perfectness hypothesis. Referee verdict: faithful.

## Checkpoint 12 (2026-12-31, parallel session): actual torus rank and root-lattice bridge

Liu v3, Lemma 11.1(1)–(2), pp. 146–148.
This checkpoint extends the user's 231-declaration assembled geometry
and Dynkin-lattice development at 56fa3944b86c702f91a3f50f394dc5412ac42df3.
It does not replace that work.

### Actual rank r + m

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

### Root-lattice bridge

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

### Verification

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

Note: `Lemma11_1Rank.lean` (round 2) proves the same rank statement by a lattice argument; the two proofs are independent cross-checks, and `lemma11_1_part1` uses the former.

## 2026-12-31: round 3

* `Lemma11_1Bridge*.lean`, `Lemma11_1Actual*.lean`: Lemma 11.1(1)–(3) on the actual J for G whose actual
  root datum is the simply connected one of a Dynkin type (`lemma11_1_actual`); semisimplicity derived.
* `Lemma11_1DualGroup*.lean`: absolute root data of G and J in any characteristic; Ĵ_der simply connected in
  root-datum form; the lattice-model part of (4).
* Referees: sound, with caveats (character-level S and G_ad; coroots of J as images; Δ; dual group
  statements at root-datum level), recorded in README.md.

## 2026-12-31: round 4 (part 1)

* `Lemma11_1ExampleSL.lean`: non-vacuity. SL_{r+1} with its diagonal torus satisfies
  `PinnedSimplyConnectedOfType` for type A_r over every field (coroots derived by a uniqueness lemma,
  `coroot_eq_of_root_eq`); ϖ_1 generates X/Q; `lemma11_1_actual_SL2` has no remaining hypotheses.
  Referee: FAITHFUL.

## 2026-12-31: round 4 (part 2)

* `Lemma11_1DualGroupSC.lean`: Ĵ_der simply connected at group level (`lemma11_1_part4_dualGroup`).
* `Lemma11_1DualGroupSurj.lean`: a pinned homomorphism with injective coweight map is surjective
  (faithfully flat), over ℂ.
* `Lemma11_1DualGroupKernel.lean`: torus-level exact sequence; T_C central and in the kernel; group-level
  exact sequence assuming the kernel lies in the torus (open, `KernelLeTorus`).
* Referee: FAITHFUL-WITH-CAVEATS (surjectivity not yet applied to the actual J). The root-datum-level
  `lemma11_1_part4_dual_simplyConnected` is renamed `lemma11_1_part4_rootSpan`; `absoluteRootDataG` removed.

## 2026-12-31: round 4 (part 3)

* `Lemma11_1RootsJ*.lean`: roots of the actual root datum of J are the (α, 0) (dimension count, any
  characteristic); coroots are the pushforwards of G's (class-function argument); `liuRootDatumEquivJ`
  identifies J's actual root datum with the lattice model; every coroot of J is primitive. Hygiene:
  `lemma11_1_actual` takes the paper's `LiuGenerates` hypothesis. Referees: FAITHFUL(-WITH-CAVEATS, docstrings).
* `Lemma11_1TorusS*.lean`: S = ker χ as a closed subgroup scheme of T_J; S ≅ G_m^rank; T_J ≅ S × G_m^m;
  S ≅ T_ad = T_G/Z(G); T_ad a split maximal torus of G_ad; J/Z(J) ≅ G_ad. Referees: FAITHFUL-WITH-CAVEATS
  (docstrings, fixed).

## 2026-12-31: round 4 (part 4)

* `Lemma11_1DualGroupApply*/KernelDim*/KernelCentral/Assembly.lean`: all of Lemma 11.1(4) for the actual J
  (`lemma11_1_part4`): pinned Ĵ → Ĝ dual to G ⊂ J, surjective, kernel a central torus with
  X*(A) = X_*(J/G) canonically, dim A = #m. Key step: in char 0 a normal subgroup containing a central
  subgroup of the same dimension is central. Referees: FAITHFUL-WITH-CAVEATS (wording, fixed).
* `Lemma11_1Delta*.lean`: Δ at root-datum level: faithful action on J's actual root datum, permuting
  simple roots and χ_j, compatible with T_J = S × G_m^m, κ fixed, S preserved. Referee:
  FAITHFUL-WITH-CAVEATS (fixed). Not formalized: Δ acting on the group schemes.

## 2027-01-01: round 5 (completion)

* `Lemma11_1Main.lean`: `lemma11_1` bundles all of Lemma 11.1(1)–(4) for the actual J under the paper's
  hypotheses only; `lemma11_1_delta`, `lemma11_1_types`; SL_2 instance. Two independent final
  referees: FAITHFUL-WITH-CAVEATS (statement) and SOUND-WITH-CAVEATS (soundness, non-vacuity, SL_2
  spot checks); caveats (naming, stale docstrings, type remarks on the actual G) fixed.
* `Lemma11_1DeltaGroup*.lean`: Δ at group level: from an action of Δ on G compatible with T_G, the
  induced action on J with G ⊂ J, G_m^m ⊂ J, T_J, S and T_J ≅ S × G_m^m equivariant, inducing the
  root-datum action. Referee: FAITHFUL-WITH-CAVEATS (fixed).

* Clean-clone reproduction of 920aa73 (`prepare-upstream.sh`, `bootstrap-cache.sh`, `verify.sh`): PASS, 551
  declarations, standard axioms only.
