# Liu v3: verified building blocks for Lemmas 8.1 and 11.1
**Work in progress; Lemma 8.1 is proved with canonical actual scheme-theoretic preimages; independent statement review remains. Lemma 11.1 is not complete.**

Latest: [checkpoint 08](CHECKPOINT08.md) identifies the actual scheme-theoretic center and derived group of J and proves the image of the product torus is split. [Checkpoint 07](CHECKPOINT07.md) verifies smoothness, geometric connectedness, central isogeny and reductivity of the actual graph quotient in every characteristic. [Checkpoint 06](CHECKPOINT06.md) constructs the actual two preimage sequences from the single given quotient map and proves the nonvanishing implication as `LiuV3.lemma8_1_canonical_preimages`. Checkpoints 01–05 give earlier verified prerequisites; independent review of the statement against the source remains.

Target: Jihao Liu, [liuxiv:2612.0205v3](https://jihaoliu.org/abs/2612.0205v3/),
Lemma 8.1 (p. 93), Lemma 11.1 (pp. 146–148). Version 3, 531 pages.
The paper is not redistributed here. This is a source-only overlay onto
[Deicyde/Langlands](https://github.com/Deicyde/Langlands), not a separate
formalization of the entire paper.

## Acceptance policy

- The two final declarations must quantify over the actual objects and
  produce the original conclusions, with no extra mathematical hypotheses.
- Their dependencies must be restricted to `propext`,
  `Classical.choice`, `Quot.sound`. In particular, no `sorryAx`,
  custom postulates, or proof obligations encoded as assumed structure
  fields. Cited results are acceptable only when supplied by audited proofs.
- A passing axiom audit is necessary but not sufficient: semantic review of
  the original statement is also necessary. Intermediate theorems below are
  intentionally NOT named as the final lemmas. No claim of publication or
  author acceptance is made.

## Paper-to-Lean correspondence and remaining work

| Paper obligation | Lean correspondence / status |
|---|---|
| 8.1: actual global function field, adelic vector-group quotient | `LiuV3.VectorAdeleQuotient` (in `AdelicFourier.lean`; coordinates for Ga^r over the actual Deicyde adele ring and diagonal quotient). |
| 8.1: locally constant Fourier expansion and vanishing implies zero | Verified compact vector quotient, rational-frequency classification and genuine Haar Fourier uniqueness. |
| 8.1: N, N', N_X, N_Y as connected split-unipotent subgroup schemes and preimages | Specified as actual affine group schemes with exact diagrams. `schemeExactDiagram_preimage_points` proves the preimage property on every base algebra. The canonical construction from a single quotient map is verified using the extended Hopf ideal and quotient isomorphisms in `CanonicalPreimage` and `CanonicalRootExchange`. |
| 8.1: character restrictions, pairing and commutator identity | Verified commutator belongs to the actual kernel, rational-left scalar extension of the pairing, partial coefficient exchange, and one-sided rational-frequency surjectivity. |
| 8.1: all frequencies given by F-rational vectors (Wei64 no. 29) | **Verified** in checkpoint 02: `adele_character_rational_frequency`, `vectorAdeleQuotient_character_rational_frequency` and `vectorAdeleQuotient_rational_fourier_unique`. Actual full adeles and quotient via Weil differentials, not assumed duality. See CHECKPOINT02.md. |
| 8.1: quotient integral, rational translations, nonvanishing implication | Verified `lemma8_1_canonical_preimages` on the canonically constructed exact preimages and actual quotient integrals; derived the normalized invariant measures, local constancy, compact-open covering, integration in stages and Fourier descent. No translation closure of V needed. |
| 11.1: the antidiagonal graph and quotient J | `centralGraphMap_surjective`, `centralGraphIdeal_isCentral`, `centralEnlargement_exact`, `centralEnlargement_finiteType`. Actual affine-group-scheme quotient using normal coinvariant Hopf algebras; arbitrary characteristic. Checkpoint 03 derives the actual canonical center lattice and proves that generation by selected characters implies the needed closed immersion. Fundamental-weight indexing, pinning and Δ-stability still need to be instantiated. |
| 11.1 (1): inclusions G and supplementary torus into J | `centralEnlargementLeft_surjective` (when graph's second coordinate defines a closed immersion; this is now derived from the selected-character generation condition by `actualWeightEnlargementLeft_surjective`), `centralEnlargementRight_surjective` (unconditional). Contravariant maps are surjective, hence closed immersions. All algebra-valued points, including nonreduced group-scheme behavior. |
| 11.1 (1): reductivity, derived group exactly G, center exactly torus, primitive coroots | `centralEnlargement_reductive` verifies reductivity without any characteristic restriction; smoothness, geometric connectedness and the actual central isogeny are verified too. Checkpoint 08 proves, for the generic construction, that the center of J is the image of T and the derived group is G (for G satisfying `IsSimpleAlgebraicGroup`, whose relation to the paper's split simple G is not yet formalized); instantiation with T = G_m^m and the paper's characters is open. The actual image of the chosen product torus is split; its maximality, actual root data and primitive coroots remain open. |
| 11.1 (2): character lattice of T_J | `enlargementCharacters`, `enlargementCharacters_eq_ker`, `torusGraph_exact`: integral lattice kernel and an exact diagonalizable group-scheme sequence for an abstract lattice triple (not yet attached to T_J). `rankOneTorusGraph_exact_charTwo` tests the sequence over F₂, not the full SL₂ enlargement. Actual T_J identification and root data remain open. |
| 11.1 (2): basis using shifted weights, equivariant splitting | `enlargementCharacterEquiv`, `enlargementCoordinateEquiv`, `enlargementCoordinateEquiv_center_single`: integral splitting with a root-lattice shift, actual Hopf-algebra isomorphism, compatibility with the central torus. Need to instantiate the simple-root basis, chosen weights, n_i and Δ, then identify S→T_Gad. |
| 11.1 (3): unique Δ-fixed κ and 2κ=2ρ∨+ζ; exceptional cases | **Open:** actual cocharacter pairing, ceiling formula, stated root-system cases and numerical checks. |
| 11.1 (4): dual-group simply connected derived subgroup and central torus kernel | **Open:** actual dual groups and exactness, including central torus dimension and character group. |

## Prior work and pins

Existing abstract versions were checked before starting:
[Goldbach root exchange](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/59b8250cc2ef01dbe2e266d785c78417141bd206/lean/Conjectures/LanglandsBridges/V28Part1RationalRootExchange.lean)
and [Goldbach central enlargement](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/59b8250cc2ef01dbe2e266d785c78417141bd206/lean/Conjectures/LanglandsBridges/V211Part1CentralEnlargementRootData.lean).
They use abstract groups/averaging or coordinate lattices rather than the
complete algebraic group objects and adelic setup. Their results are credited
as prior work, not copied or represented as these new proofs.

- Deicyde/Langlands: `f87adee19535a35624028a8eb037f29617cfff54`
- Lean: `leanprover/lean4:v4.38.0-rc2`
- Mathlib: `3b556f815b813d7d43e156c4ffc2c07abb413ce0`
- TauCeti: `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`

## Reproduction

Checkout the above Deicyde/Langlands commit in a fresh directory. Copy
`Functoriality/LiuV3` and `liu-v3-audit` from this overlay to that checkout
without replacing unrelated files. Install the pinned Lean toolchain,
fetch the pinned dependencies from the existing upstream Lake manifest,
and obtain the necessary Mathlib/TauCeti build caches (or build from
source); this requires substantial disk space. Do not update the pinned
manifest. Run `bash liu-v3-audit/verify.sh` from that checkout.
Only audited targets are built rather than the entire upstream project.
The script checks pinned revisions and rejects a missing declaration
or any unexpected axiom in the listed declarations.

## Credit and license

Mathematical source: Jihao Liu. Project request and oversight: Haorui Li.
Formalization assistance: OpenAI ChatGPT (Dot assistant); the exact
underlying model checkpoint is not exposed in this session and is not
asserted. No other AI model was used in producing this overlay.
Deicyde/Langlands, TauCeti and Mathlib developers are credited for the
reused infrastructure; their licenses and copyright notices must be
preserved. Apache-2.0 applies to the overlay; prior work remains under
its respective license. Final contributor credit to be agreed together.

## Verified initial checkpoint: 2026-12-31

At checkpoint 01, the eight implementation modules then imported by `Audit.lean`
built successfully, and `lake env lean --trust=0 Functoriality/LiuV3/Audit.lean`
exited 0. The attached `checkpoint01-axioms.log` is the actual Lean output of this check.
All 17 declarations then listed passed the first allowlist check. Later checkpoints
add 158 declarations checked by per-module strict runs (CHECKPOINT02–08); `axioms.log`
is the concatenation of `checkpoint01-axioms.log` and those per-module logs, not a single aggregate run. The updated `axiom-audit.txt` additionally lists the new checked declarations. This does not independently replay all upstream
proof artifacts, nor certify the semantics or completion of the two
paper lemmas.

The characteristic-free center identification and chosen-character graph are now verified in checkpoint 03; the exact fundamental-weight basis and pinning instantiation remain open.

See [CHECKPOINT02.md](CHECKPOINT02.md) for the verified rational-frequency and Fourier results and new audit logs.

See [CHECKPOINT03.md](CHECKPOINT03.md) for split-unipotent descent, actual topological point decomposition, compactness, and the exact one-sided pairing Haar Fourier implication.

Optional targeted bootstrap in the fresh pinned checkout after placing
the overlay: `bash liu-v3-audit/bootstrap-cache.sh` materializes pinned
dependencies and fetches only the imported Mathlib cache closure and
TauCeti revision mappings. Then run `bash liu-v3-audit/verify.sh`.
The helper was tested end to end in a fresh pinned checkout on 2026-12-31
(see `replay-20261231/README.md`). It may need approximately 20 GB of workspace storage.

See [CHECKPOINT09.md](CHECKPOINT09.md) for the restricted graph exactness of the actual split torus image (180 audited declarations). The independent full dependency replay recorded in replay-20261231 covers the previous 175.

See [CHECKPOINT10.md](CHECKPOINT10.md) for the actual torus character lattice and scheme-theoretic self-centralizer (192 audited declarations).
