/- Copyright (c) 2026 Haorui Li and contributors.
   Released under Apache 2.0 license as described in the file LICENSE. -/
-- Reader entry point: Statements.lean. This file only collects the axiom audit:
-- `lake env lean --trust=0 Functoriality/LiuV3/Audit.lean`, checked by liu-v3-audit/audit.py.
-- It audits intermediate results; passing it does not by itself certify that the
-- Lean statements match Lemmas 8.1 and 11.1 of the paper.
import Functoriality.LiuV3.Statements
-- Lemma 8.1 closure (all imported by CanonicalRootExchange, through Statements).
import Functoriality.LiuV3.CanonicalRootExchange
-- Lemma 11.1 modules.
import Functoriality.LiuV3.CentralGraphReductivity
import Functoriality.LiuV3.CentralGraphCenter
import Functoriality.LiuV3.CentralGraphDerived
import Functoriality.LiuV3.CentralGraphTorusExact
import Functoriality.LiuV3.CanonicalCenter
import Functoriality.LiuV3.CharacteristicTwo
import Functoriality.LiuV3.Lemma11_1Geometry
import Functoriality.LiuV3.CentralGraphTorusMaximal
import Functoriality.LiuV3.ActualTorusCharacters
import Functoriality.LiuV3.Lemma11_1LatticeCases
import Functoriality.LiuV3.Lemma11_1LatticeDual
import Functoriality.LiuV3.Lemma11_1LatticePrimitive
import Functoriality.LiuV3.Lemma11_1Perfect
import Functoriality.LiuV3.Lemma11_1ActualAssembly
import Functoriality.LiuV3.Lemma11_1DualGroup
import Functoriality.LiuV3.Lemma11_1DualGroupJ
import Functoriality.LiuV3.Lemma11_1DualGroupSC
import Functoriality.LiuV3.Lemma11_1DualGroupSurj
import Functoriality.LiuV3.Lemma11_1DualGroupKernel
import Functoriality.LiuV3.Lemma11_1DualGroupAssembly
import Functoriality.LiuV3.Lemma11_1Main
import Functoriality.LiuV3.Lemma11_1DeltaGroupAssembly
import Functoriality.LiuV3.ActualTorusRank
import Functoriality.LiuV3.ActualRootLatticeBridge
import Functoriality.LiuV3.Lemma11_1ExampleSL
import Functoriality.LiuV3.Lemma11_1RootsJActual
import Functoriality.LiuV3.Lemma11_1RootsJCorootActual
import Functoriality.LiuV3.Lemma11_1TorusSAssembly
import Functoriality.LiuV3.Lemma11_1DeltaActual
import Functoriality.LiuV3.Lemma11_1DeltaTorusS

-- Reader-facing restatements (Statements.lean).
#print axioms LiuV3.Statements.lemma8_1
#print axioms LiuV3.Statements.preimage_points_left
#print axioms LiuV3.Statements.quotientMeasure_existsUnique
#print axioms LiuV3.Statements.enlargement_left_closed
#print axioms LiuV3.Statements.enlargement_right_closed
#print axioms LiuV3.Statements.enlargement_graph_relation
#print axioms LiuV3.Statements.enlargement_smooth
#print axioms LiuV3.Statements.enlargement_geometricallyConnected
#print axioms LiuV3.Statements.enlargement_reductive
#print axioms LiuV3.Statements.enlargement_center
#print axioms LiuV3.Statements.enlargement_derived
#print axioms LiuV3.Statements.enlargement_torus_split
#print axioms LiuV3.Statements.lemma11_1_part1
#print axioms LiuV3.Statements.selected_weights_closed_immersion

-- Intermediate declarations, in the order they were added (checkpoints 01-09).
#print axioms LiuV3.graphCharacterRestriction_surjective
#print axioms LiuV3.enlargementCharacters_eq_ker
#print axioms LiuV3.enlargementCharacterEquiv
#print axioms LiuV3.enlargementCoordinateEquiv
#print axioms LiuV3.enlargementCoordinateEquiv_center_single
#print axioms LiuV3.torusGraph_exact
#print axioms LiuV3.rankOneTorusGraph_exact_charTwo
#print axioms LiuV3.centralGraphMap_surjective
#print axioms LiuV3.centralGraphIdeal_isCentral
#print axioms LiuV3.centralEnlargement_exact
#print axioms LiuV3.centralEnlargement_finiteType
#print axioms LiuV3.centralEnlargementLeft_surjective
#print axioms LiuV3.centralEnlargementRight_surjective
#print axioms LiuV3.locallyConstant_mem_span_continuousCharacters
#print axioms LiuV3.locallyConstant_eq_zero_of_integral_mul_character
#print axioms LiuV3.vectorAdeleQuotient_fourier_unique

#print axioms LiuV3.finiteField_mulShift_bijective
#print axioms LiuV3.existsUnique_linearFunctional_of_addChar

#print axioms LiuV3.exists_weilDifferential_of_bounded_character
#print axioms LiuV3.repartitionCharacter_rational_frequency

#print axioms LiuV3.repartitionToAdele
#print axioms LiuV3.repartitionToAdele_mul
#print axioms LiuV3.denseRange_repartitionToAdele

#print axioms LiuV3.exists_nontrivial_constant_character
#print axioms LiuV3.finiteRange_adele_character
#print axioms LiuV3.isOpen_adele_character_kernel
#print axioms LiuV3.exists_divisor_box_subset
#print axioms LiuV3.bounded_repartition_of_continuous_adele_character
#print axioms LiuV3.adele_character_rational_frequency

#print axioms LiuV3.adeleCoordinate
#print axioms LiuV3.continuous_adeleCoordinate
#print axioms LiuV3.vector_adele_character_rational_frequency

#print axioms LiuV3.scalarRationalFrequency
#print axioms LiuV3.scalarRationalFrequency_mk
#print axioms LiuV3.rationalFrequency
#print axioms LiuV3.vectorAdeleQuotient_character_rational_frequency
#print axioms LiuV3.vectorAdeleQuotient_rational_fourier_unique

#print axioms LiuV3.isClosed_range_algebraMap
#print axioms LiuV3.t2Space_vectorAdeleQuotient
#print axioms LiuV3.vectorAdeleQuotient_rational_fourier_unique_haar

#print axioms LiuV3.rationalLinearForm
#print axioms LiuV3.pairing_coefficients_surjective
#print axioms LiuV3.vectorAdeleQuotient_pairing_fourier_unique_haar

#print axioms LiuV3.ga_isDescentCoboundary
#print axioms LiuV3.hasTrivialDescentCocycles_ga
#print axioms LiuV3.twist_isDescentCocycle
#print axioms LiuV3.HasTrivialDescentCocycles.of_iso
#print axioms LiuV3.hasTrivialDescentCocycles_extension
#print axioms LiuV3.mapDomain_surjective_of_trivialDescent_kernel
#print axioms LiuV3.SplitGaFiltered.hasTrivialDescentCocycles
#print axioms LiuV3.mapDomain_surjective_of_splitGaFiltered_kernel
#print axioms LiuV3.exists_splitGaFiltered_quotient_section

#print axioms LiuV3.quotientSectionPoints_rightInverse
#print axioms LiuV3.quotientSectionPoints_mul_bijective
#print axioms LiuV3.continuous_sectionPoints
#print axioms LiuV3.quotientSectionPoints_homeomorph
#print axioms LiuV3.hasAdelicCompactCover_ga
#print axioms LiuV3.hasAdelicCompactCover_extension
#print axioms LiuV3.SplitGaFiltered.hasAdelicCompactCover
#print axioms LiuV3.centerDefiningIdeal_eq_kerOfSurjective
#print axioms LiuV3.centerCoordinateIso
#print axioms LiuV3.mkQuotient_comp_centerCoordinateIso_hom

#print axioms LiuV3.selectedWeightGraph
#print axioms LiuV3.selectedWeightGraph_surjective
#print axioms LiuV3.selectedWeightEnlargementLeft_surjective

#print axioms LiuV3.actualCenterCoordinateIso
#print axioms LiuV3.actualWeightGraph
#print axioms LiuV3.actualWeightEnlargementLeft_surjective

#print axioms LiuV3.isLocallyElliptic_of_section

#print axioms LiuV3.SplitGaFiltered.isLocallyElliptic_adelicPoints
#print axioms LiuV3.SplitGaFiltered.exists_compactOpenSubgroup_rational_cover
#print axioms LiuV3.isLocallyElliptic_of_equiv
#print axioms LiuV3.isLocallyElliptic_multiplicativeAdele
#print axioms LiuV3.adelicKernelEquiv
#print axioms LiuV3.isLocallyElliptic_schemeExtension

#print axioms LiuV3.compactOpenMean_eq_integral_comp_surjective
#print axioms LiuV3.vectorSchemePointsMulEquiv
#print axioms LiuV3.vectorSchemePointsMulEquiv_mapValue
#print axioms LiuV3.vectorSchemePointsContinuousMulEquiv

#print axioms LiuV3.vectorSchemeQuotientMap_ker
#print axioms LiuV3.vectorSchemeQuotientMap_isOpenQuotientMap

#print axioms LiuV3.weightedMean_integrand_periodic
#print axioms LiuV3.weightedMean_mul
#print axioms LiuV3.weightedMean_right_invariant
#print axioms LiuV3.weightedMean_rational_normalizer
#print axioms LiuV3.weightedMean_stages

#print axioms LiuV3.schemeWeightedMean_mul
#print axioms LiuV3.kernelConjugation_apply
#print axioms LiuV3.schemeWeightedMean_rational_left

#print axioms LiuV3.schemeExactDiagram_preimage_points

#print axioms LiuV3.splitGaFiltered_isOpenQuotientMap
#print axioms LiuV3.schemeVectorQuotientMap_isOpenQuotientMap
#print axioms LiuV3.schemeVectorQuotientMap_ker_decomposition
#print axioms LiuV3.weightedMean_isLocallyConstant_of_right_open
#print axioms LiuV3.schemeWeightedMean_desc
#print axioms LiuV3.isLocallyConstant_of_comp_openQuotient
#print axioms LiuV3.schemeWeightedMean_desc_locallyConstant

#print axioms LiuV3.isLocallyElliptic_finitePi
#print axioms LiuV3.isLocallyElliptic_vectorSchemePoints
#print axioms LiuV3.hasAdelicCompactCover_vectorScheme
#print axioms LiuV3.isLocallyElliptic_vectorExtension
#print axioms LiuV3.exists_compactOpenSubgroup_vectorExtension_cover
#print axioms LiuV3.isLocallyConstant_adelicCharacter
#print axioms LiuV3.schemeWeightedMean_stages_vectorExtension
#print axioms LiuV3.existsUnique_vectorExtension_adelicQuotientProbability
#print axioms LiuV3.weightedMean_eq_vectorExtension_quotientIntegral

#print axioms LiuV3.rationalFrequency_vectorSchemeQuotientMap
#print axioms LiuV3.schemeWeightedMean_exchange_identity
#print axioms LiuV3.rootExchange_on_exact_diagrams

#print axioms LiuV3.vectorProduct_points_comm
#print axioms LiuV3.pairingOnAdeles_rational_left
#print axioms LiuV3.vectorQuotient_commutator_lifts
#print axioms LiuV3.actualRootExchange_fixed_function
#print axioms LiuV3.lemma8_1_quotient_integrals

#print axioms LiuV3.preimageInclusion_surjective
#print axioms LiuV3.preimageProjection_square
#print axioms LiuV3.preimageKernel_square
#print axioms LiuV3.preimage_exact
#print axioms LiuV3.preimage_finiteType
#print axioms LiuV3.preimage_points

#print axioms LiuV3.vectorProductLeft_surjective
#print axioms LiuV3.vectorProductRight_surjective
#print axioms LiuV3.lemma8_1_canonical_preimages

#print axioms LiuV3.centralEnlargement_isCentralIsogeny
#print axioms LiuV3.centralEnlargement_smooth
#print axioms LiuV3.centralEnlargement_geometricallyConnected

#print axioms LiuV3.torusGraphQuotient_exact
#print axioms LiuV3.torusGraphQuotient_isIsogeny
#print axioms LiuV3.graphProductQuotient_isIsogeny
#print axioms LiuV3.graphProductQuotient_kills_graph
#print axioms LiuV3.graphReductiveCoverMap_comp
#print axioms LiuV3.graphReductiveCoverMap_isIsogeny
#print axioms LiuV3.centralEnlargement_reductive

#print axioms LiuV3.centralEnlargement_point_decomposition
#print axioms LiuV3.centralEnlargementRight_central
#print axioms LiuV3.centralEnlargement_left_central_of_image
#print axioms LiuV3.centralGraph_point_coordinates
#print axioms LiuV3.centralEnlargement_graph_relation
#print axioms LiuV3.centralEnlargement_center_image_of_product
#print axioms LiuV3.centralEnlargement_centerDefiningIdeal
#print axioms LiuV3.centralEnlargement_centerIso
#print axioms LiuV3.centralEnlargement_centerIso_comp

#print axioms LiuV3.simple_derivedDefiningIdeal_eq_bot
#print axioms LiuV3.product_derivedDefiningIdeal_mem_iff
#print axioms LiuV3.centralEnlargement_derivedDefiningIdeal
#print axioms LiuV3.centralEnlargement_derivedIso
#print axioms LiuV3.centralEnlargement_derivedIso_comp

#print axioms LiuV3.centralEnlargementTorusInclusion_surjective
#print axioms LiuV3.centralEnlargementTorusProjection_faithfullyFlat
#print axioms LiuV3.centralEnlargementTorus_factor
#print axioms LiuV3.centralEnlargementTorus_finiteType
#print axioms LiuV3.centralEnlargementTorus_split

#print axioms LiuV3.productTorusCoordinateMap_surjective
#print axioms LiuV3.restrictedCentralGraphMap_comp
#print axioms LiuV3.restrictedCentralGraphMap_surjective
#print axioms LiuV3.restrictedCentralGraphIdeal
#print axioms LiuV3.centralEnlargementTorus_exact

-- Lemma 11.1(1) on the paper's data.
#print axioms LiuV3.centralizerPoints_le_torusPoints
#print axioms LiuV3.isMaximalTorus_baseChange_of_centralizerPoints_le
#print axioms LiuV3.centralEnlargementTorus_splitMaximal
#print axioms LiuV3.mapDomain_liuGraph
#print axioms LiuV3.lemma11_1_part1

-- Lemma 11.1(2)-(4): lattice model.
#print axioms LiuV3.Lemma11_1Lattice.cartanMatrix_mulVec_twoRhoCheck
#print axioms LiuV3.Lemma11_1Lattice.twoRhoCheck_comp
#print axioms LiuV3.Lemma11_1Lattice.characterBasis
#print axioms LiuV3.Lemma11_1Lattice.coe_characterBasis_inl
#print axioms LiuV3.Lemma11_1Lattice.coe_characterBasis_inr
#print axioms LiuV3.Lemma11_1Lattice.deltaAct_characterBasis
#print axioms LiuV3.Lemma11_1Lattice.adjointEquiv_apply
#print axioms LiuV3.Lemma11_1Lattice.characterBasisS_apply
#print axioms LiuV3.Lemma11_1Lattice.restrictionEquiv_apply
#print axioms LiuV3.Lemma11_1Lattice.restrictionEquiv_deltaOn
#print axioms LiuV3.Lemma11_1Lattice.ceilRho_eq_ceil
#print axioms LiuV3.Lemma11_1Lattice.zeta_eq_zero_iff_rhoPairing
#print axioms LiuV3.Lemma11_1Lattice.zeta_eq_zero_or_one
#print axioms LiuV3.Lemma11_1Lattice.existsUnique_kappa
#print axioms LiuV3.Lemma11_1Lattice.kappa_deltaOn
#print axioms LiuV3.Lemma11_1Lattice.two_smul_kappa
#print axioms LiuV3.Lemma11_1Lattice.zeta_eq_zero_iff
#print axioms LiuV3.Lemma11_1Lattice.two_smul_kappa_eq_iff
#print axioms LiuV3.Lemma11_1Lattice.kappa_eq_cocharOfG
#print axioms LiuV3.Lemma11_1Lattice.sup_eq_top_of_matrix
#print axioms LiuV3.Lemma11_1Lattice.twoRhoCheck_D4
#print axioms LiuV3.Lemma11_1Lattice.ceilRho_D4
#print axioms LiuV3.Lemma11_1Lattice.sup_eq_top_D4
#print axioms LiuV3.Lemma11_1Lattice.twoRhoCheck_E6
#print axioms LiuV3.Lemma11_1Lattice.ceilRho_E6
#print axioms LiuV3.Lemma11_1Lattice.sup_eq_top_E6
#print axioms LiuV3.Lemma11_1Lattice.twoRhoCheck_E7
#print axioms LiuV3.Lemma11_1Lattice.ceilRho_E7
#print axioms LiuV3.Lemma11_1Lattice.zeta_E7
#print axioms LiuV3.Lemma11_1Lattice.sup_eq_top_E7
#print axioms LiuV3.Lemma11_1Lattice.exists_two_smul_eq_iff
#print axioms LiuV3.Lemma11_1Lattice.rhoCheck_mem
#print axioms LiuV3.Lemma11_1Lattice.outerD4_triality
#print axioms LiuV3.Lemma11_1Lattice.endsE6_graphPerm
#print axioms LiuV3.Lemma11_1Lattice.rhoCheck_not_mem_E7
#print axioms LiuV3.Lemma11_1Lattice.cocharOfG_injective
#print axioms LiuV3.Lemma11_1Lattice.ker_restrictQuotient
#print axioms LiuV3.Lemma11_1Lattice.restrictQuotient_surjective
#print axioms LiuV3.Lemma11_1Lattice.cokerEquiv
#print axioms LiuV3.Lemma11_1Lattice.finrank_quotientCharacters
#print axioms LiuV3.Lemma11_1Lattice.finrank_dual_quotientCharacters
#print axioms LiuV3.Lemma11_1Lattice.free_coker
#print axioms LiuV3.Lemma11_1Lattice.finrank_coker

-- Lemma 11.1(1)-(2): actual torus of J (checkpoint 10).
#print axioms LiuV3.productTorusCoordinateMap_points
#print axioms LiuV3.originalTorusPoint_image
#print axioms LiuV3.centralizerImage_point_in_productTorus
#print axioms LiuV3.centralEnlargementTorus_selfCentralizing
#print axioms LiuV3.actualCenterTorusRestriction_comp
#print axioms LiuV3.actualGraphCharacterRestriction_surjective
#print axioms LiuV3.actualTorusGraph_characterMap
#print axioms LiuV3.actualAnnihilator_exact
#print axioms LiuV3.quotientIsoOfSameKernel
#print axioms LiuV3.quotientIsoOfSameKernel_hom_comp
#print axioms LiuV3.actualEnlargementTorusCharacterIso
#print axioms LiuV3.actualEnlargementTorusCharacterIso_comp
#print axioms LiuV3.Lemma11_1Lattice.isPrimitive_coroot
#print axioms LiuV3.Lemma11_1Lattice.isPrimitive_cocharOfG
#print axioms LiuV3.Lemma11_1Lattice.isPrimitive_cocharOfG_coroot
#print axioms LiuV3.nonempty_mulEquiv_of_finiteIndex
#print axioms LiuV3.splitMaximalTorusOfKer
#print axioms LiuV3.finite_actualCenterCharacters
#print axioms LiuV3.nonempty_actualEnlargementCharacters_mulEquiv
#print axioms LiuV3.centralEnlargementTorus_splitMaximal_rank

-- Perfectness of semisimple G in every characteristic; 11.1(1) without the perfectness hypothesis.
#print axioms LiuV3.rootPoints_eq_commutator
#print axioms LiuV3.derivedDefiningIdeal_le_ker_rootHom
#print axioms LiuV3.rootPoints_mem
#print axioms LiuV3.corootPoints_mem
#print axioms LiuV3.le_definingIdeal_of_rootHom
#print axioms LiuV3.coroots_detect_of_semisimple
#print axioms LiuV3.derivedDefiningIdeal_eq_bot_of_semisimple
#print axioms LiuV3.lemma11_1_part1_of_semisimple

-- Checkpoint 12: rank of the actual torus (Krull-dimension proof) and root-lattice bridge.
#print axioms LiuV3.splitTorusCoordinate_krullDim
#print axioms LiuV3.actualEnlargementTorus_krullDim
#print axioms LiuV3.actualEnlargementTorus_rank
#print axioms LiuV3.actualEnlargement_splitMaximalTorus_rank
#print axioms LiuV3.actualRootLattice_toAddSubgroup_eq_rootSpan
#print axioms LiuV3.actualRootLattice_mem_iff_of_rootDatumEquiv

-- Round 3: Lemma 11.1(1)-(3) on the actual J; Lemma 11.1(4) (root data; Ĵ_der simply connected).
#print axioms LiuV3.weightEquiv_liuWeights
#print axioms LiuV3.liuGenerates_of_sup_eq_top
#print axioms LiuV3.liuGenerates_D4
#print axioms LiuV3.liuGenerates_E6
#print axioms LiuV3.liuGenerates_E7
#print axioms LiuV3.semisimple_of_rootDatumEquiv
#print axioms LiuV3.pullback_liuTorusCharactersEquiv
#print axioms LiuV3.liuTJPullback_injective
#print axioms LiuV3.mem_actualEnlargementCharacters_iff
#print axioms LiuV3.liuCharacterEquiv
#print axioms LiuV3.pullback_liuCharacterEquiv
#print axioms LiuV3.liuCharacterWeights_spec
#print axioms LiuV3.actualSimpleRoot_eq
#print axioms LiuV3.liuCharacterWeights_basis_inl
#print axioms LiuV3.liuCharacterWeights_basis_inr
#print axioms LiuV3.exists_basis_liuTorusCharacters
#print axioms LiuV3.liuRestrictionEquiv_apply
#print axioms LiuV3.liuCharacterBasisS_apply
#print axioms LiuV3.bijective_liuAdjointMap
#print axioms LiuV3.liuCocharOfG_coweightEquiv
#print axioms LiuV3.liuCocharOfCenter_eq
#print axioms LiuV3.isPrimitive_liuCocharOfG_coroot
#print axioms LiuV3.actualTwoRhoCheck_eq_sum
#print axioms LiuV3.existsUnique_liuKappa
#print axioms LiuV3.two_smul_liuKappa
#print axioms LiuV3.two_smul_liuKappa_eq_iff
#print axioms LiuV3.liuKappa_eq_liuCocharOfG
#print axioms LiuV3.lemma11_1_actual
#print axioms LiuV3.lemma11_1_actual_D4
#print axioms LiuV3.lemma11_1_actual_E6
#print axioms LiuV3.lemma11_1_actual_E7
#print axioms LiuV3.Lemma11_1Lattice.rootDatumJ
#print axioms LiuV3.Lemma11_1Lattice.rootDatumHom
#print axioms LiuV3.Lemma11_1Lattice.rootSpan_rootDatumJ
#print axioms LiuV3.Lemma11_1Lattice.isTorsionFree_quotient_corootSpan_dual
#print axioms LiuV3.Lemma11_1Lattice.coweightMap_injective
#print axioms LiuV3.Lemma11_1Lattice.dual_root_mem_range
#print axioms LiuV3.Lemma11_1Lattice.lemma11_1_part4_rootDatum
#print axioms LiuV3.isTorsionFree_quotient_corootSpan_dual_actual
#print axioms LiuV3.absoluteRootDataOfSplit
#print axioms LiuV3.nonempty_base_rootDatum
#print axioms LiuV3.absoluteRootDataJ
#print axioms LiuV3.lemma11_1_part4_rootSpan
#print axioms LiuV3.hasRootDatum_rootDatum
#print axioms LiuV3.DualGroup.hasSimplyConnectedDerivedGroup_iff
#print axioms LiuV3.lemma11_1_part4_dualGroup
#print axioms LiuV3.IsPinnedBy.injective_of_injective
#print axioms LiuV3.PinnedHom.injective_coordHom
#print axioms LiuV3.PinnedHom.faithfullyFlat_coordHom
#print axioms LiuV3.PinnedHom.range_eq_ker_cokerMap
#print axioms LiuV3.PinnedHom.torus_isShortExact
#print axioms LiuV3.PinnedHom.finrank_coker_add
#print axioms LiuV3.PinnedHom.free_coker
#print axioms LiuV3.PinnedHom.definingIdeal_le_of_isCentral
#print axioms LiuV3.PinnedHom.definingIdeal_le_of_multiplicativeType
#print axioms LiuV3.PinnedHom.isCentral_torusCoker
#print axioms LiuV3.PinnedHom.kernelHopfIdeal_le_torusCoker
#print axioms LiuV3.PinnedHom.isShortExact_of_le_kernel
#print axioms LiuV3.coroot_eq_of_root_eq
#print axioms LiuV3.SLExample.reductive_SL
#print axioms LiuV3.SLExample.pinnedSimplyConnectedOfType_SL
#print axioms LiuV3.SLExample.nonempty_pinnedSimplyConnectedOfType_SL
#print axioms LiuV3.SLExample.sup_eq_top_A
#print axioms LiuV3.SLExample.lemma11_1_actual_SL
#print axioms LiuV3.SLExample.lemma11_1_actual_SL2
#print axioms LiuV3.lemma11_1_rootsJ_actual
#print axioms LiuV3.eq_of_liuRootRestriction_eq
#print axioms LiuV3.liuRootRestriction_root
#print axioms LiuV3.liuCenterCharRestriction_root
#print axioms LiuV3.liuRootBase
#print axioms LiuV3.liuSigma_eq_zero_iff
#print axioms LiuV3.liuSCharEquiv
#print axioms LiuV3.coordinateMap_eq_mapDomain_liuSigma
#print axioms LiuV3.nontrivialAdjointWeights_coordinateMap_eq_image
#print axioms LiuV3.ncard_nontrivialAdjointWeights_liuSigma
#print axioms LiuV3.nontrivialAdjointWeights_liuSigma
#print axioms LiuV3.pullback_liuSCharacter
#print axioms LiuV3.prodCharacter_inj
#print axioms LiuV3.mem_range_rootDatum_root_liuJ
#print axioms LiuV3.mem_of_mem_coordinateMap
#print axioms LiuV3.liuRootEquiv
#print axioms LiuV3.pullback_liuSCharacter_root
#print axioms LiuV3.liuSigma_surjective
#print axioms LiuV3.liuPiE_comp_projection
#print axioms LiuV3.mapDomain_fst_comp_liuPiE
#print axioms LiuV3.mapDomain_snd_comp_liuPiE
#print axioms LiuV3.liuJRight_eq
#print axioms LiuV3.isCentralPoint_liuJRight
#print axioms LiuV3.snd_eq_one_of_adjointWeightSpace_ne_bot
#print axioms LiuV3.exists_mem_nontrivialAdjointWeights_liuSigma
#print axioms LiuV3.sup_eq_top_of_liuGenerates
#print axioms LiuV3.liuGenerates_iff
#print axioms LiuV3.pairing_selectedWeights
#print axioms LiuV3.pairing_selectedWeights_actualTwoRhoCheck
#print axioms LiuV3.ceilRho_eq_actual
#print axioms LiuV3.ceilRho_eq_ceil_actual
#print axioms LiuV3.zeta_eq_actual
#print axioms LiuV3.liuKappa_spec
#print axioms LiuV3.liuGadAlgebra
#print axioms LiuV3.liuGadProjection
#print axioms LiuV3.centerDefiningIdeal_eq_comap
#print axioms LiuV3.kernelHopfIdeal_liuGadProjection_comp
#print axioms LiuV3.liuTadToGad
#print axioms LiuV3.liuTadToGad_comp
#print axioms LiuV3.kernelHopfIdeal_liuTadToGad
#print axioms LiuV3.liuTadToGad_surjective
#print axioms LiuV3.liuJToGad
#print axioms LiuV3.liuJToGad_comp
#print axioms LiuV3.liuJToGad_comp_torusInclusion
#print axioms LiuV3.liuS_toGad
#print axioms LiuV3.liuS_toGad_surjective
#print axioms LiuV3.actualCenterTorusRestriction_surjective
#print axioms LiuV3.liuZTorusIdeal
#print axioms LiuV3.liuTadAlgebra
#print axioms LiuV3.liuTadProjection
#print axioms LiuV3.liuRootLatticeMap
#print axioms LiuV3.liuRootLatticeMap_exact
#print axioms LiuV3.kernelHopfIdeal_liuRootLatticeMap
#print axioms LiuV3.liuTadIso
#print axioms LiuV3.liuTadIso_hom_comp
#print axioms LiuV3.liuRootToL
#print axioms LiuV3.liuRootCharacter_eq
#print axioms LiuV3.liuTJToTad
#print axioms LiuV3.liuTJToTad_comp
#print axioms LiuV3.liuTadCharacter
#print axioms LiuV3.liuTadProjection_liuTadCharacter
#print axioms LiuV3.liuAdjointChar
#print axioms LiuV3.liuAdjointChar_bijective
#print axioms LiuV3.liuSAdjointIso
#print axioms LiuV3.liuSAdjointIso_hom_character
#print axioms LiuV3.liuTJToTad_liuTadCharacter
#print axioms LiuV3.liuSAdjointIso_hom
#print axioms LiuV3.lemma11_1_torusS_actual
#print axioms LiuV3.liuTJIso
#print axioms LiuV3.liuTJIso_hom_val
#print axioms LiuV3.liuTJIso_inv_single
#print axioms LiuV3.liuChiAdd
#print axioms LiuV3.liuChiChar
#print axioms LiuV3.liuChiMap
#print axioms LiuV3.liuChiMap_single
#print axioms LiuV3.liuChiMap_single_single
#print axioms LiuV3.closure_range_ofAdd_single
#print axioms LiuV3.liuSIdeal
#print axioms LiuV3.liuSIdeal_toIdeal
#print axioms LiuV3.liuS
#print axioms LiuV3.mem_liuChiSpan_iff
#print axioms LiuV3.liuSRootCoord
#print axioms LiuV3.liuSRootCoord_apply
#print axioms LiuV3.liuSRootCoord_eq_zero_iff
#print axioms LiuV3.liuSRootCoord_surjective
#print axioms LiuV3.liuSRootCoord_simpleRoot
#print axioms LiuV3.liuSRootChar
#print axioms LiuV3.range_liuChiChar
#print axioms LiuV3.liuSRootChar_surjective
#print axioms LiuV3.liuSRootRestriction
#print axioms LiuV3.liuSRootRestriction_surjective
#print axioms LiuV3.kerOfSurjective_liuSRootRestriction
#print axioms LiuV3.liuSSimpleRootIso
#print axioms LiuV3.mkQuotient_comp_liuSSimpleRootIso_hom
#print axioms LiuV3.liuSSimpleRootIso_hom_mk
#print axioms LiuV3.liuSSimpleRootIso_inv_coord
#print axioms LiuV3.liuSSimpleRootIso_inv_single
#print axioms LiuV3.kernelHopfIdeal_liuJToGad
#print axioms LiuV3.kernelHopfIdeal_liuJToGad_eq_center
#print axioms LiuV3.liuJToGad_faithfullyFlat
#print axioms LiuV3.liuJCenterQuotientIso
#print axioms LiuV3.liuJCenterQuotientIso_hom_comp
#print axioms LiuV3.mem_range_algebraMap_of_pow_eq_one
#print axioms LiuV3.single_sub_one_mem_liuZTorusIdeal
#print axioms LiuV3.pow_mem_actualRootLattice
#print axioms LiuV3.eq_one_of_mem_liuZTorusIdeal
#print axioms LiuV3.liuGad_centralizerPoints_le
#print axioms LiuV3.liuTad_splitMaximal
#print axioms LiuV3.liuCenterRestriction
#print axioms LiuV3.liuTorusInclusion_comp_liuCenterRestriction
#print axioms LiuV3.liuCenterRestriction_val
#print axioms LiuV3.liuCharacterWeights_liuChiAdd
#print axioms LiuV3.liuChiMap_comp_liuCenterRestriction
#print axioms LiuV3.liuSplitChar
#print axioms LiuV3.liuSplitChar_bijective
#print axioms LiuV3.liuProductTensorIso
#print axioms LiuV3.liuProductTensorIso_hom_single
#print axioms LiuV3.liuTJProductIso
#print axioms LiuV3.liuTJProductIso_hom_val
#print axioms LiuV3.liuTJProductIso_hom_apply
#print axioms LiuV3.liuSLatticeEquiv
#print axioms LiuV3.toLinearMap_weightMap_coroot_of_equiv
#print axioms LiuV3.liuRootDatumEquivJ
#print axioms LiuV3.isPrimitive_coroot_liuJ
#print axioms LiuV3.toAdd_mem_span_of_mem_closure
#print axioms LiuV3.mem_span_root_liuJ
#print axioms LiuV3.mapsTo_preReflection_liuJ
#print axioms LiuV3.toLinearMap_coroot_liuJ
#print axioms LiuV3.liuRootHom
#print axioms LiuV3.coroot_liuJ_eq
#print axioms LiuV3.isGroupLikeElem_of_injective
#print axioms LiuV3.mem_classFunctions_of_isGroupLikeElem
#print axioms LiuV3.one_tmul_mem_coinvariants
#print axioms LiuV3.liuJCharacter
#print axioms LiuV3.isGroupLikeElem_liuJCharacter
#print axioms LiuV3.liuSigma_liuJCharacter
#print axioms LiuV3.apply_eq_of_mem_weylGroup_baseChange
#print axioms LiuV3.toLinearMap_coroot_eq_zero_of_isGroupLikeElem
#print axioms LiuV3.coordinateMap_liuJCharacter
#print axioms LiuV3.toLinearMap_coroot_liuJCharacter
#print axioms LiuV3.actualDiagramAutHom
#print axioms LiuV3.actualDiagramAutHom_weightEquiv_apply
#print axioms LiuV3.actualDiagramAut_simpleIndex
#print axioms LiuV3.liuDeltaAutHom
#print axioms LiuV3.liuSLatticeEquiv_liuDelta
#print axioms LiuV3.liuRootRestriction_liuDelta
#print axioms LiuV3.liuCenterCharRestriction_liuDelta
#print axioms LiuV3.liuDelta_simpleIndex
#print axioms LiuV3.liuDeltaAutHom_injective
#print axioms LiuV3.pullback_liuTJChi
#print axioms LiuV3.liuDelta_liuTJChi
#print axioms LiuV3.restrictionEquiv_liuDelta
#print axioms LiuV3.liuTJKappa_liuDelta
#print axioms LiuV3.liuSLatticeEquiv_root_simple
#print axioms LiuV3.liuTJKappa_root
#print axioms LiuV3.liuTJKappa_chi
#print axioms LiuV3.liuTJKappa_unique
#print axioms LiuV3.rootDatumAutCongr
#print axioms LiuV3.Lemma11_1Lattice.deltaEquiv
#print axioms LiuV3.Lemma11_1Lattice.deltaOn_rootJ
#print axioms LiuV3.Lemma11_1Lattice.deltaAutJ
#print axioms LiuV3.Lemma11_1Lattice.deltaAutJHom
#print axioms LiuV3.liuDeltaX
#print axioms LiuV3.liuDeltaX_liuCharacterBasis
#print axioms LiuV3.liuDeltaTJ
#print axioms LiuV3.liuDeltaTJ_val
#print axioms LiuV3.map_liuSIdeal_liuDeltaTJ
#print axioms LiuV3.lemma11_1_part4_surjective
#print axioms LiuV3.lemma11_1_part4_torusKernel
#print axioms LiuV3.lemma11_1_part4_actual
#print axioms LiuV3.baseJ
#print axioms LiuV3.liuDualHom
#print axioms LiuV3.liuDualHom_coweightMap_injective
#print axioms LiuV3.liuDualHomCokerEquiv
#print axioms LiuV3.liuDualHom_coker
#print axioms LiuV3.liuBaseG_support
#print axioms LiuV3.liuDualHom_weightMap_apply
#print axioms LiuV3.liuDualHom_weightMap
#print axioms LiuV3.toLinearMap_liuDualHom_coweightMap
#print axioms LiuV3.liuKerRestrictionEquiv
#print axioms LiuV3.coe_liuKerRestrictionEquiv
#print axioms LiuV3.liuCokerEquiv
#print axioms LiuV3.liuCokerEquiv_mk
#print axioms LiuV3.lemma11_1_part4
#print axioms LiuV3.centerQuotientCenterTrivial
#print axioms LiuV3.isCentral_of_isNormal_of_le_of_ringKrullDim_eq
#print axioms LiuV3.DualGroup.normalCentralOfDimEq
#print axioms LiuV3.lemma11_1_part4_kernel
#print axioms LiuV3.lemma11_1_part4_kernelDim
#print axioms LiuV3.lemma11_1_part4_kernel_le_torus_of
#print axioms LiuV3.DualGroup.ncard_nontrivialAdjointWeights
#print axioms LiuV3.DualGroup.ringKrullDim_coord
#print axioms LiuV3.PinnedHom.ringKrullDim_kernel
#print axioms LiuV3.PinnedHom.ringKrullDim_kernel_add_rank
#print axioms LiuV3.PinnedHom.ringKrullDim_torusCoker
#print axioms LiuV3.PinnedHom.kernelLeTorus_of_normalCentralOfDimEq
#print axioms LiuV3.lemma11_1
#print axioms LiuV3.lemma11_1_delta
#print axioms LiuV3.lemma11_1_types
#print axioms LiuV3.liuTorusPerm_mul
#print axioms LiuV3.liuDeltaJAct_mul
#print axioms LiuV3.liuDeltaJAct_one
#print axioms LiuV3.liuDeltaJAut
#print axioms LiuV3.liuDeltaJAut_hom
#print axioms LiuV3.liuTJCharEquiv
#print axioms LiuV3.liuSLatticeEquiv_liuTJCharEquiv
#print axioms LiuV3.liuTJCharEquiv_liuDeltaX
#print axioms LiuV3.lemma11_1_delta_group
#print axioms LiuV3.productMap_comp_centralGraphMap
#print axioms LiuV3.map_centralGraphIdeal_le
#print axioms LiuV3.centralEnlargementMap
#print axioms LiuV3.centralEnlargementMap_comp_projection
#print axioms LiuV3.centralEnlargementMap_comp
#print axioms LiuV3.centralEnlargementMapIso
#print axioms LiuV3.centralEnlargementMap_comp_left
#print axioms LiuV3.centralEnlargementMap_comp_right
#print axioms LiuV3.centralEnlargementMap_comp_torusRestriction
#print axioms LiuV3.Lemma11_1Lattice.comp_symm_mem_rootLattice
#print axioms LiuV3.Lemma11_1Lattice.weightMap_comp_symm
#print axioms LiuV3.liuWeightAut_mem
#print axioms LiuV3.liuWeights_comp_liuPermChar
#print axioms LiuV3.liuGraph_compat
#print axioms LiuV3.liuDeltaTJ_comp_projection
#print axioms LiuV3.liuDeltaTJ_comp_liuCenterRestriction
#print axioms LiuV3.liuDeltaS
#print axioms LiuV3.liuDeltaTJ_comp_liuTJProductIso
#print axioms LiuV3.liuCenterAut_compat
#print axioms LiuV3.liuDelta_map_centralGraphIdeal_le
#print axioms LiuV3.liuDeltaJ
#print axioms LiuV3.liuDeltaJ_comp_left
#print axioms LiuV3.liuDeltaJ_comp_right
#print axioms LiuV3.liuDeltaJ_comp_torusInclusion
#print axioms LiuV3.liuDeltaJ_preserves_torus_and_S
