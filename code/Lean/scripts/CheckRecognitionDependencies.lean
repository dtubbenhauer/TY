import TYSemigroups.TYEquivalenceLabels
import TYSemigroups.GrothendieckRigidSubcategory
import TYSemigroups.TYRigidity
import TYSemigroups.BlackUnitGroupEmbedding
import TYSemigroups.UnitalCategoricalFourier
import TYSemigroups.GrothendieckTensorUnit
import TYSemigroups.BlackGaugePivot
import TYSemigroups.BlackOrderTwoCrossings
import TYSemigroups.CategoricalFourierData
import TYSemigroups.GrothendieckTYObstruction
import TYSemigroups.TYChannelCoefficients
import TYSemigroups.BlackOrderTwoPowers
import TYSemigroups.BlackGaugeTurn
import TYSemigroups.TYChannelPentagon
import TYSemigroups.BlackPowerCellFactorization
import TYSemigroups.TwoRedGauge
import TYSemigroups.BlackClassification
import TYSemigroups.RedSquareAssociator
import TYSemigroups.BlackGaugeSumDuals
import TYSemigroups.BlackPowerColumns
import TYSemigroups.BlackDiagramBraidings
import TYSemigroups.BlackWeightedComb
import TYSemigroups.BlackWeightedJuxtaposition
import TYSemigroups.BlackPowerUnits
import TYSemigroups.BlackGaugeTensorUnit
import TYSemigroups.BlackGaugeDuality
import TYSemigroups.BlackGaugeMonoidal
import TYSemigroups.OneRedBicharacter
import TYSemigroups.ThreeRedAssociatorExtraction
import TYSemigroups.FusionSemisimplicityClosure
import TYSemigroups.DirectedReassociationBlocks
import TYSemigroups.FourStrandPairProjectors
import TYSemigroups.RedWeightedBlockTrace
import Lean.Util.FoldConsts

/-! Trace selected dependencies through *values* in the checked environment. Each edge
means that the next constant occurs in the proof or definition of the previous one.
Only project constants are expanded. A required path disappearing fails this check.
The independent, project-wide axiom audit additionally traverses declaration types. -/
open Lean
namespace RecognitionDependencyAudit

private def projectName (n : Name) : Bool :=
  `TYSemigroups |>.isPrefixOf (privateToUserName? n |>.getD n)

/-- Breadth-first traversal with predecessor chains. The printed path identifies which proof or definition
connects a categorical construction to its prerequisites. -/
private def path (env : Environment) (root goal : Name) : Option (List Name) := Id.run do
  let mut todo := #[[root]]
  let mut seen := ({} : NameSet).insert root
  let mut i := 0
  while h : i < todo.size do
    let chain := todo[i]
    i := i + 1
    let some n := chain.head? | continue
    if n == goal then return some chain.reverse
    let some info := env.checked.get.find? n | continue
    let some body := info.value? (allowOpaque := true) | continue
    for dep in body.getUsedConstants do
      if projectName dep && !seen.contains dep then
        seen := seen.insert dep
        todo := todo.push (dep :: chain)
  return none

open TYSemigroups TYSemigroups.Diagram in
run_cmd do
  let env ← getEnv
  let pairs := [
    (``BlackAssociator.coefficient_isCocycle, ``BlackAssociator.contract_pentagon),
    (``BlackAssociator.coefficient_isCocycle, ``BlackAssociator.fusion_change),
    (``BlackAssociator.contract_pentagon, ``Semigroupal.pentagon),
    (``BlackAssociator.associatorClass_independent, ``BlackAssociator.coefficient_change),
    (``BlackPresentation.Weighted.homEquivRoutes, ``BlackPresentation.Weighted.Move.sound),
    (``BlackPresentation.Weighted.homEquivRoutes, ``BlackPresentation.Weighted.decorate),
    (``BlackPresentation.Weighted.homEquivRoutes, ``BlackPresentation.Weighted.relations),
    (``BlackPresentation.Weighted.comb_normal_form, ``BlackPresentation.walk_comb),
    (``BlackPresentation.Weighted.positivePresentationEquivalence, ``BlackPresentation.Weighted.homEquivRoutes),
    (``BlackPresentation.Weighted.positivePresentationEquivalence, ``BlackPresentation.wordComparison),
    (``BlackPresentation.Weighted.positivePresentationEquivalence, ``Semigroupal.Comparison.onSums),
    (``BlackPresentation.Weighted.tensor_diagram, ``BlackPresentation.Weighted.juxtapose_weight),
    (``BlackPresentation.Reduced.monoidalPresentationEquivalence, ``BlackPresentation.Reduced.additiveEquivalence),
    (``BlackPresentation.Reduced.additiveEquivalence, ``BlackPresentation.Weighted.homEquivRoutes),
    (``BlackPresentation.Reduced.strictConstraints, ``BlackPresentation.Reduced.concat_coherence),
    (``BlackPresentation.Reduced.tensorMap_diagram, ``BlackPresentation.Weighted.juxtapose_weight),
    (``BlackPresentation.Reduced.tensorMap_diagram, ``BlackPresentation.Reduced.Reduction.forward_weight),
    (``BlackPresentation.Reduced.erase_reduction, ``BlackPresentation.Reduced.eraseVertices),
    (``BlackAssociator.semisimpleEquivalence, ``BlackAssociator.realization_isEquivalence),
    (``BlackAssociator.semisimpleEquivalence, ``BlackAssociator.lineComparison),
    (``BlackAssociator.exists_monoidal_equivalence, ``BlackAssociator.semisimpleEquivalence),
    (``BlackAssociator.exists_monoidal_equivalence, ``Semigroupal.Equivalence.coreMonoidal),
    (``BlackAssociator.exists_monoidal_equivalence, ``BlackCocycle.normalize_at_unit),
    (``BlackGraded.Gauge.gradedEquivalence_iff, ``BlackGraded.Gauge.class_eq_of_gradedEquivalence),
    (``BlackGraded.Gauge.class_eq_of_gradedEquivalence, ``BlackGraded.Gauge.one_summand_map),
    (``BlackGraded.Gauge.class_eq_of_gradedEquivalence, ``BlackGraded.Gauge.singletonIsoScalar),
    (``BlackGraded.Gauge.gradedMonoidalEquivalence_iff, ``Semigroupal.Equivalence.coreMonoidal),
    (``BlackGraded.Duality.tensorUnit_iff, ``BlackGraded.Duality.unitFromIdentity),
    (``BlackGraded.Duality.tensorUnit_iff, ``BlackGraded.Gauge.degree_eq_of_singleton_iso),
    (``BlackGraded.Duality.line_hasDual_iff, ``BlackGraded.Duality.nonunit_no_pairing),
    (``BlackGraded.Duality.line_hasDual_iff, ``BlackGraded.Duality.exactPair),
    (``BlackGraded.Duality.exactPair, ``BlackGraded.Duality.epsilon_inv),
    (``BlackGraded.Powers.powerBlocks, ``BlackGraded.Powers.degreeTupleEquiv),
    (``BlackGraded.Powers.power_finrank, ``BlackGraded.Powers.powerBlocks),
    (``BlackGraded.Powers.treePair_mul, ``BlackGraded.Powers.inclusion_projection),
    (``BlackPresentation.additiveBraidingEquiv, ``Semigroupal.Crossing.onSums_entries),
    (``BlackPresentation.crossing_fuse_split, ``BlackPresentation.Weighted.evaluation_diagram),
    (``BlackPresentation.crossing_fuse_split, ``Semigroupal.Equivalence.pull_app),
    (``BlackPresentation.crossing_fuse_split, ``BlackPresentation.crossingPath),
    (``BlackPresentation.reducedBraidingEquiv, ``BlackGraded.Crossings.gradedBraidingEquiv),
    (``FusionSemisimplicity.Grothendieck.redSquare_of_grothendieck, ``FusionSemisimplicity.Factors.desc_unique),
    (``FusionSemisimplicity.Grothendieck.redSquare_of_grothendieck, ``FusionSemisimplicity.Factors.exists_mono),
    (``FusionSemisimplicity.Grothendieck.redSquare_of_grothendieck, ``FusionSemisimplicity.Factors.unique),
    (``FusionSemisimplicity.Grothendieck.redSquare_of_grothendieck, ``FusionSemisimplicity.Factors.extension),
    (``FusionSemisimplicity.Grothendieck.redSquare_of_grothendieck, ``FusionSemisimplicity.Grothendieck.multiplicity),
    (``FusionSemisimplicity.tensor_closed_of_grothendieck, ``FusionSemisimplicity.Grothendieck.redSquare_of_grothendieck),
    (``BlackAssociator.blackClass_eq_one, ``BlackAssociator.pentagon_black_black_black_red),
    (``BlackAssociator.pentagon_black_black_black_red, ``BlackAssociator.contract_pentagon),
    (``BlackAssociator.oneRedCharacter_retraction, ``BlackAssociator.oneRedCharacter_mul_left),
    (``BlackAssociator.oneRedCharacter_retraction, ``BlackAssociator.oneRedCharacter_mul_right),
    (``BlackAssociator.oneRedCharacter_mul_left, ``BlackAssociator.contract_pentagon),
    (``BlackAssociator.oneRedCharacter_mul_right, ``BlackAssociator.contract_pentagon),
    (``BlackAssociator.coefficient_absorptionNormalizedVertices, ``BlackAssociator.absorptionCoefficient_normalized),
    (``BlackAssociator.coefficient_absorptionNormalizedVertices, ``BlackAssociator.coefficient_eq_absorption_coboundary),
    (``ThreeRedExtraction.associatorMatrix_inverse, ``ThreeRedExtraction.block_comp),
    (``DirectedReassociation.pentagon_iff, ``DirectedReassociation.associator_pentagon),
    (``DirectedReassociation.pentagon_iff, ``DirectedReassociation.sq_eq_one_of_four_red_pentagon),
    (``DirectedReassociation.associator_pentagon, ``DirectedReassociation.coefficient_pentagon),
    (``DirectedReassociation.associator_pentagon, ``DirectedReassociation.associator_pair),
    (``DirectedReassociation.four_red_not_iso, ``DirectedReassociation.four_red_multiplicities),
    (``FourStrandBlock.pairUnit_from_projectors, ``FourStrandBlock.sandwich_pair_trees),
    (``FourStrandBlock.pairUnit_from_projectors, ``FourStrandBlock.comb_split_eq_J),
    (``FourStrandBlock.pairUnit_from_projectors, ``FourStrandBlock.comb_fuse_eq_Q),
    (``RedPowerTrace.ambientClosure_eq_weighted_trace, ``RedPowerTrace.scalar_matrixUnit),
    (``RedPowerTrace.ambientClosure_eq_weighted_trace, ``PivotalTrace.right),
    (``RedPowerTrace.scalar_eq_weighted_trace, ``RedCells.allBlocks_matrixUnit),
    (``RedPowerTrace.scalar_rootProjector, ``RedCells.rootIdempotent_even),
    (``BlackAssociator.classification_iff, ``BlackAssociator.semisimpleEquivalence),
    (``BlackAssociator.classification_iff, ``BlackGraded.Gauge.gradedEquivalence_iff),
    (``ThreeRedExtraction.associator_from_grothendieck, ``FusionSemisimplicity.Grothendieck.redSquare_of_grothendieck),
    (``ThreeRedExtraction.associator_from_grothendieck, ``ThreeRedExtraction.associatorMatrix_inverse),
    (``BlackGraded.Duality.rigid_iff, ``BlackGraded.Duality.unitSupportedDuals),
    (``BlackGraded.Duality.rigid_iff, ``Semigroupal.UnitData.sumExactPairing),
    (``BlackGraded.Powers.existsUnique_column, ``RedCells.exists_simple_column),
    (``BlackGraded.Powers.existsUnique_column, ``BlackGraded.Powers.complete),
    (``BlackGraded.Powers.column_simple, ``BlackGraded.Powers.columnCoordinates_smul),
    (``BlackAssociator.exists_normalVertices, ``BlackAssociator.pentagon_black_black_red_red),
    (``BlackAssociator.exists_normalVertices, ``BlackAssociator.pentagon_black_red_red_black),
    (``BlackAssociator.exists_normalVertices, ``BlackAssociator.pentagon_red_red_black_black),
    (``BlackAssociator.pentagon_black_black_red_red, ``BlackAssociator.contract_pentagon),
    (``BlackAssociator.pentagon_red_red_black_black, ``BlackAssociator.rightChannel_change),
    (``BlackGraded.Powers.treeBasis_apply, ``BlackGraded.Powers.treePair_single),
    (``BlackGraded.Powers.right_action, ``BlackGraded.Powers.treeTranspose_pair),
    (``BlackGraded.Powers.cellFactorization_tmul, ``BlackGraded.Powers.cellFactorization_pair),
    (``TYChannels.component, ``TYChannels.component_all),
    (``TYChannels.component_all, ``ChannelAssociator.component_pentagon),
    (``ChannelAssociator.component_pentagon, ``RecouplingPaths.projection_pentagon),
    (``ChannelAssociator.component_pentagon, ``ChannelAssociator.fusion_change),
    (``TYChannels.component_all, ``TYChannels.different),
    (``TYChannels.component_all, ``TYChannels.same),
    (``TYChannels.component_all, ``TYChannels.resolve),
    (``TYChannels.component_all, ``TYChannels.entry_zero),
    (``TYChannels.component, ``VertexGauge.RawCoefficients.sumMiddle_eq_sum),
    (``BlackGraded.Powers.OrderTwo.group_blocks, ``BlackGraded.Powers.powerBlocks),
    (``BlackGraded.Powers.OrderTwo.group_blocks, ``BlackGraded.Powers.group_count),
    (``BlackGraded.Powers.OrderTwo.idempotent_blocks, ``BlackGraded.Powers.OrderTwo.idempotent_unit_size),
    (``BlackGraded.Powers.OrderTwo.idempotent_blocks, ``BlackGraded.Powers.total_count),
    (``BlackGraded.Duality.turnedMerge, ``Pivotal.mate),
    (``BlackGraded.Duality.turnedMerge, ``tensorExactPairing),
    (``BlackGraded.Duality.unitLine_closures, ``BlackGraded.Duality.pivotComponent),
    (``TYChannels.raw_component, ``TYChannels.component),
    (``TYChannels.raw_component, ``TYChannels.raw_scalar),
    (``TYChannels.raw_scalar, ``BlackAssociator.middleChannel_change),
    (``TYChannels.raw_scalar, ``ThreeRedExtraction.associatorMatrix_entry),
    (``TYChannels.exists_categorical_fourier_data, ``TYChannels.raw_component),
    (``TYChannels.exists_categorical_fourier_data, ``ChannelAssociator.component_pentagon),
    (``TYChannels.exists_categorical_fourier_data, ``BlackAssociator.exists_normalVertices),
    (``TYChannels.exists_categorical_fourier_data, ``ThreeRedExtraction.associatorMatrix_isUnit),
    (``TYChannels.exists_categorical_fourier_data, ``normalizedSolutions_iff),
    (``FusionSemisimplicity.Grothendieck.comm_and_order_of_grothendieck, ``FusionSemisimplicity.redSquare_splits),
    (``FusionSemisimplicity.Grothendieck.comm_and_order_of_grothendieck, ``TYChannels.comm_and_order),
    (``BlackGraded.Duality.unitGroupPivot, ``BlackGraded.Duality.merge_pivot),
    (``BlackGraded.Duality.merge_pivot, ``BlackGraded.Duality.doubleTurn_merge),
    (``BlackGraded.Duality.doubleTurn_merge, ``BlackGraded.Duality.turnedMerge),
    (``BlackGraded.Duality.unitGroupPivot_spherical, ``BlackGraded.Duality.unitLine_closures),
    (``BlackGraded.Powers.OrderTwo.cyclic_crossing, ``BlackPresentation.crossing_fuse_split),
    (``BlackGraded.Powers.OrderTwo.idempotent_crossing, ``BlackPresentation.crossing_fuse_split),
    (``BlackGraded.Powers.OrderTwo.idempotent_no_dual, ``BlackGraded.Duality.nonunit_no_pairing),
    (``TYChannels.exists_unital_categorical_fourier_data, ``BlackAssociator.exists_unital_normal_basis),
    (``TYChannels.exists_unital_categorical_fourier_data, ``TYChannels.raw_component),
    (``BlackAssociator.exists_unital_normal_basis, ``BlackAssociator.unitVertices_normalRightAbsorption),
    (``BlackAssociator.exists_unital_normal_basis, ``BlackAssociator.unit_rightChannel),
    (``FusionSemisimplicity.Grothendieck.unit_of_grothendieck, ``FusionSemisimplicity.Factors.exists_mono),
    (``BlackGraded.UnitSupport.monoidalForget, ``Semigroupal.Comparison.onSums),
    (``TYChannels.Realization.automaticRigid, ``TYChannels.red_selfDual),
    (``TYChannels.Realization.automaticRigid, ``exactPairingBiproduct),
    (``TYChannels.red_selfDual, ``TYChannels.exists_fourier_vertices),
    (``TYChannels.red_selfDual, ``SimpleSnake.slide),
    (``FusionSemisimplicity.Grothendieck.sumSubcategoryRigid, ``TYChannels.dualPattern),
    (``FusionSemisimplicity.Grothendieck.sumSubcategoryRigid, ``FusionSemisimplicity.Grothendieck.unit_of_grothendieck),
    (``FusionSemisimplicity.Grothendieck.sumSubcategoryRigid, ``FusionSemisimplicity.Grothendieck.redSquare_of_grothendieck),
    (``FusionSemisimplicity.Grothendieck.sumSubcategoryMonoidal, ``FusionSemisimplicity.tensor_closed_of_grothendieck),
    (``TYChannels.Realization.nonempty_iff, ``TYChannels.comm_and_order),
    (``TYChannels.Realization.nonempty_iff, ``TYChannels.Realization.diagram),
    (``TYChannels.Realization.nonempty_iff, ``TYBicharacter.normalizedData_nonempty_iff),
    (``TYChannels.Realization.blackGroupEquiv, ``TYChannels.Realization.labelMap_red),
    (``TYChannels.Realization.blackGroupEquiv, ``TYChannels.Realization.simple_label),
    (``TYChannels.Realization.blackGroupEquiv, ``TYChannels.Realization.blackLabel_mul)]
  let mut failures := #[]
  for (source,target) in pairs do
    let some p := path env source target |
      failures := failures.push (source,target)
      continue
    logInfo (String.intercalate " -> " (p.map (fun n => (privateToUserName? n |>.getD n).toString)))
  unless failures.isEmpty do
    throwError "Missing proof/definition paths: {failures}"
  logInfo m!"Verified {pairs.length} project dependency paths."
end RecognitionDependencyAudit
