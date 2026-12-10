import TYSemigroups.Examples.SmallRedBlocks
import TYSemigroups.Examples.IdempotentGradedRecognition
import TYSemigroups.Examples.OutsideAssociators
import TYSemigroups.Examples.ComplexChannelBends
import TYSemigroups.Examples.TwoMonoidRecouplings
import TYSemigroups.TYClassificationRelabelling
import TYSemigroups.SecondIndicator
import TYSemigroups.Examples.ComplexCyclicFourier
import TYSemigroups.Examples.ComplexCommutatorClosures
import TYSemigroups.Examples.ComplexLoopClosures
import TYSemigroups.Examples.ComplexThreeRedDrawing
import TYSemigroups.Examples.ComplexFourStrandProjector
import TYSemigroups.Examples.IsingBraidMatrices
import TYSemigroups.Examples.IsingPhaseTable
import TYSemigroups.Examples.ComplexCyclicAbsorption
import TYSemigroups.Examples.ComplexCyclicOperators
import TYSemigroups.Examples.IsingHexagonEntry
import TYSemigroups.Examples.SingletonComplexTwists
import TYSemigroups.Examples.OrderTwoMatrixUnitClosure
import TYSemigroups.Examples.OrderTwoReducedClosure
import TYSemigroups.Examples.OrderTwoSmallBlocks

/-! Release checks for proof-body paths to the diagram maps used in each computation. -/
open Lean
namespace PaperReleaseDependencies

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
      if (dep == goal || projectName dep) && !seen.contains dep then
        seen := seen.insert dep
        todo := todo.push (dep :: chain)
  return none

open TYSemigroups in
run_cmd do
  let env ← getEnv
  let pairs := [
    (``Examples.SmallRedBlocks.doubledOdd, ``Diagram.RedBlocks.oddCardEquiv),
    (``Examples.SmallRedBlocks.doubledEven, ``Diagram.RedBlocks.evenCardEquiv),
    (``Examples.SmallRedBlocks.idempotentMonoidPower, ``Diagram.mixedWord_finrank),
    (``Examples.SmallRedBlocks.even_two_simple_columns, ``Diagram.RedCells.even_simple_classification),
    (``Examples.SmallRedBlocks.two_column_sizes, ``Diagram.RedCells.odd_simple_finrank),
    (``Examples.SmallRedBlocks.two_column_sizes, ``Diagram.RedCells.even_simple_finrank),
    (``Examples.SmallRedBlocks.squareTwo_resolution, ``Examples.SmallRedBlocks.squareTwoBlocks_projectors),
    (``Examples.SmallRedBlocks.squareTwoBlocks_projectors, ``Diagram.BlackStrand.binarySpectrum),
    (``Examples.SmallRedBlocks.idempotentMonoidPower, ``Diagram.RedBlocks.finrank_end_redPower),
    (``Examples.SmallRedBlocks.idempotentMonoidPower, ``finrank_eq_one_iff_of_nonzero'),
    (``Examples.IdempotentGrading.equivalentGraded, ``Examples.IdempotentGrading.productIso),
    (``Examples.IdempotentGrading.equivalentGraded, ``BlackAssociator.exists_monoidal_equivalence),
    (``Examples.IdempotentGrading.gradedEquivalence_iff_class_eq, ``BlackGraded.Gauge.gradedMonoidalEquivalence_iff),
    (``Examples.IdempotentGrading.gradedEquivalence_iff_class_eq, ``Examples.IdempotentGrading.M₃.aut_eq_refl),
    (``Examples.BraidingOutsideIdeal.outside_sms_entry, ``Diagram.simpleAssociator_entry),
    (``Examples.BraidingOutsideIdeal.outside_smm_e_entry, ``Diagram.simpleAssociator_entry),
    (``Examples.BraidingOutsideIdeal.outside_smm_a_entry, ``Diagram.simpleAssociator_entry),
    (``Examples.IsingPhaseTable.channel_cup_slides, ``Diagram.VertexSlides.leftBend_projection),
    (``Examples.IsingPhaseTable.channel_cap_slides, ``Diagram.VertexSlides.rightCap_splitting),
    (``Examples.TwoMonoidRecouplings.Idempotent.redSquareLocal, ``Diagram.ErasedWord.simpleFusion_complete),
    (``Examples.TwoMonoidRecouplings.Idempotent.splitting_row, ``Diagram.ThreeRedTrees.change_left_splitting),
    (``Pivotal.secondIndicatorTurn, ``CategoryTheory.tensorLeftHomEquiv),
    (``Pivotal.secondIndicatorTurn, ``CategoryTheory.tensorRightHomEquiv),
    (``TYChannels.Realization.hasMonoidalInverse_of_core, ``CategoryTheory.Equivalence.inverseMonoidal),
    (``TYChannels.Realization.recognizeFusionRulesWithInverse, ``TYChannels.Realization.recognizeFusionRules),
    (``TYChannels.Realization.recognizeFusionRulesWithInverse, ``TYChannels.Realization.hasMonoidalInverse_of_core),
    (``TYChannels.Realization.classifyDataWithRelabelling, ``TYChannels.Realization.diagram_equivalence_preserves_data),
    (``TYChannels.Realization.classifyDataWithRelabelling, ``TYChannels.Realization.inducedStrandIso),
    (``TYChannels.Realization.classifyDataWithRelabelling, ``TYChannels.Realization.monoidalOfIsometry),
    (``TYChannels.Realization.classifyDataWithRelabelling, ``TYChannels.DiagramModel.raw_diagram),
    (``Examples.ComplexCyclic.C3_forward, ``Diagram.simpleAssociator_fourier),
    (``Examples.ComplexCyclic.C3_backward, ``Diagram.simpleAssociator_inverseFourier),
    (``Examples.ComplexCyclic.C4_forward, ``Diagram.simpleAssociator_fourier),
    (``Examples.ComplexCyclic.C4_backward, ``Diagram.simpleAssociator_inverseFourier),
    (``Examples.ComplexCyclic.C3_tree_changes, ``Diagram.ThreeRedTrees.change_left_splitting),
    (``Examples.ComplexCyclic.C3_tree_changes, ``Diagram.ThreeRedTrees.change_left_fusion),
    (``Examples.ComplexCyclic.C3_mixed_fusion, ``Diagram.recoupling_eq),
    (``Examples.ComplexCyclic.example6A9_as_printed, ``Diagram.ThreeRedTrees.triple_projector),
    (``Examples.ComplexCyclic.example6B7_as_printed, ``Diagram.ThreeRedTrees.triple_projector),
    (``Examples.ComplexCyclic.drawnSandwich_ne_printed_complex, ``Diagram.ThreeRedTrees.triple_projector),
    (``Examples.ComplexCyclic.drawnSandwich_ne_printed_complex, ``Diagram.ThreeRedTrees.evaluate_matrixUnit),
    (``Examples.ComplexCyclic.diagonalSandwich_complex, ``Diagram.ThreeRedTrees.repeated_projector),
    (``Examples.ComplexCyclic.fourStrand_polynomial_pairUnit, ``Examples.ComplexCyclic.fourStrand_rootPolynomial),
    (``Examples.ComplexCyclic.fourStrand_polynomial_pairUnit, ``Diagram.FourStrandBlock.pairUnit_from_projectors),
    (``Examples.ComplexCyclic.cubicCommutator_closure, ``Diagram.RedSites.u_adjacent),
    (``Examples.ComplexCyclic.cubicCommutator_closure, ``Diagram.RedPowerTrace.ambientClosure_eq_scalar),
    (``Examples.ComplexCyclic.cubicCommutator_closure, ``Pivotal.redDimension_positiveSign),
    (``Examples.ComplexCyclic.quarticCommutator_closure, ``Diagram.RedSites.adjacent_commutator),
    (``Examples.ComplexCyclic.quarticCommutator_closure, ``Diagram.RedPowerTrace.ambientClosure_eq_scalar),
    (``Examples.ComplexCyclic.quarticCommutator_closure, ``Pivotal.redDimension_positiveSign),
    (``Examples.ComplexCyclic.cubicCommutator_normalized, ``Diagram.RedPowerTrace.normalized_one),
    (``Examples.ComplexCyclic.quarticCommutator_normalized, ``Diagram.RedPowerTrace.normalized_one),
    (``Examples.ComplexCyclic.cubic_partial_channel, ``Diagram.PivotalClosure.partialPair_binaryProjector),
    (``Examples.ComplexCyclic.cubic_raw_loop, ``Diagram.RedDuality.loop),
    (``Examples.ComplexCyclic.absorption_projectors_closure, ``Diagram.AbsorptionComparison.close_comparison),
    (``Examples.ComplexCyclic.C3_matrixUnit_expansion, ``Diagram.ThreeRedTrees.IL_right_fourier),
    (``Examples.IsingClosure.first_splitting_matrix, ``Diagram.ThreeRedBraid.first_matrix),
    (``Examples.IsingClosure.second_on_unit_tree, ``Diagram.ThreeRedBraid.second_entry),
    (``Examples.IsingClosure.second_on_unit_tree, ``Diagram.ThreeRedTrees.endThreeEquiv_matrixUnit),
    (``Examples.IsingClosure.second_fourth_on_tree, ``Diagram.Braiding.placedRedCrossing_sq_eq_clock),
    (``Examples.IsingClosure.second_fourth_on_tree, ``Diagram.ThreeRedTrees.IL_right_fourier),
    (``Examples.IsingClosure.hexagon_unit_to_unit, ``Examples.IsingClosure.hexagon_recouple_entry),
    (``Examples.IsingClosure.hexagon_unit_to_unit, ``Diagram.Braiding.coordinate_rows),
    (``Examples.IsingPhaseTable.braiding_cases, ``Diagram.Braiding.diagramBraidingEquiv),
    (``Examples.IsingPhaseTable.braiding_cases, ``Examples.IsingPhaseTable.phase_square),
    (``Examples.IsingPhaseTable.red_crossing_table, ``Diagram.Braiding.redCrossing_eq_sum),
    (``Examples.IsingPhaseTable.red_twist_table, ``Diagram.Braiding.positiveBalance_red),
    (``Examples.IsingPhaseTable.red_twist_table, ``Examples.IsingPhaseTable.canonical_sign),
    (``Diagram.ErasedWord.secondIndicator_positive_red, ``Pivotal.secondIndicatorTurn_eq_cupRotation),
    (``Diagram.ErasedWord.secondIndicator_positive_red, ``Diagram.ErasedWord.rotateRedCup_trace),
    (``Diagram.ErasedWord.secondIndicator_positive_red, ``Diagram.ErasedWord.redUnitCup_finrank),
    (``Diagram.ErasedWord.includeTwoOutput_secondIndicator, ``Diagram.ErasedWord.includeTwoOutput_rotate),
    (``Examples.SingletonComplexTwists.crossing_sq_minus, ``Examples.SingletonComplexTwists.crossing),
    (``Diagram.OrderTwoSmallBlocks.projector_word_blocks, ``Diagram.FourStrandBlock.orderTwo_projector_word),
    (``Diagram.OrderTwoSmallBlocks.projector_word_blocks, ``Diagram.FourStrandBlock.evenEquiv_pairUnit),
    (``ComplexOrderTwo.offDiagonal_nilpotent, ``Diagram.ThreeRedTrees.matrixUnit_comp),
    (``ComplexOrderTwo.offDiagonal_nilpotent, ``Diagram.ThreeRedTrees.matrixUnits_independent),
    (``Diagram.RedSites.orderTwoTriple_sq_scalar, ``Diagram.RedSites.orderTwoTriple_sq)]
  let mut failures := #[]
  for (source,target) in pairs do
    let some p := path env source target |
      failures := failures.push (source,target)
      continue
    logInfo (String.intercalate " -> " (p.map (fun n => (privateToUserName? n |>.getD n).toString)))
  unless failures.isEmpty do
    throwError "Missing proof/definition paths: {failures}"
  logInfo m!"Verified {pairs.length} dependency paths."
end PaperReleaseDependencies
