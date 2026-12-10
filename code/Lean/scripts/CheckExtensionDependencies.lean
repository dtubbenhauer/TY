import TYSemigroups.AdjoinedUnitRedPowers
import TYSemigroups.AdjoinedUnitSupport
import TYSemigroups.AdjoinedUnitPairAssociator
import TYSemigroups.AdjoinedUnitOldChannels
import TYSemigroups.Examples.OrderTwoErasedDecompositions
import TYSemigroups.Examples.OrderTwoConjugatedPauli
import TYSemigroups.Examples.DoubledGroupAbsorption

/-! Trace selected proof-body dependencies for the unit extension,
the actual biproduct maps, and the doubled group's channel closures. -/
open Lean
namespace ExtensionDependencies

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
    (``AdjoinedUnit.vecPlusTY_redPower_oldIso, ``AdjoinedUnit.oddRedOldPaths),
    (``AdjoinedUnit.vecPlusTY_redPower_oldIso, ``AdjoinedUnit.evenRedOldPaths),
    (``AdjoinedUnit.vecPlusTY_redPower_oldIso, ``Diagram.additiveEvaluation_embedding),
    (``AdjoinedUnit.vecPlusTY_isZero_iff, ``AdjoinedUnit.vecPlusTY_finrank),
    (``AdjoinedUnit.vecPlusTY_finrank, ``Diagram.fixedComb_channel_card),
    (``AdjoinedUnit.vecPlusTY_unit_support, ``AdjoinedUnit.vecPlusTY_unit_obj),
    (``AdjoinedUnit.vecPlusTY_redPower_isZero, ``Diagram.fixedComb_channel_card),
    (``AdjoinedUnit.vecPlusTYMonoidal, ``AdjoinedUnit.splitMonoidal),
    (``AdjoinedUnit.vecPlusTYMonoidal, ``Diagram.ErasedWord.additiveEvaluationMonoidal),
    (``AdjoinedUnit.vecPlusTY_tensor_map, ``AdjoinedUnit.split_tensor_map),
    (``AdjoinedUnit.vecPlusTY_tensor_map, ``Diagram.ErasedWord.evaluation_tensor_map),
    (``AdjoinedUnit.vecPlusTY_unit_map, ``Diagram.ErasedWord.evaluation_unit_map),
    (``AdjoinedUnit.split_tensor_map, ``CompareTensorEquivalence.forward_tensor),
    (``AdjoinedUnit.vecPlusTY_associator_eq_prescribed, ``AdjoinedUnit.pairAssociator_eq_prescribed),
    (``AdjoinedUnit.vecPlusTY_associator_eq_prescribed, ``AdjoinedUnit.vecPlusTY_associator_map),
    (``AdjoinedUnit.pairAssociator_eq_prescribed, ``AdjoinedUnit.pairExtensionAssociator_square),
    (``AdjoinedUnit.pairExtensionAssociator_square, ``AdjoinedUnit.extensionAssociator_hom),
    (``AdjoinedUnit.pairExtensionAssociator_onSplit, ``AdjoinedUnit.restorePair_split),
    (``AdjoinedUnit.pairExtensionAssociatorMap, ``AdjoinedUnit.extensionAssociatorMap),
    (``AdjoinedUnit.extensionAssociator_hom, ``AdjoinedUnit.simpleAssociator_extensionEntry),
    (``AdjoinedUnit.extensionEntry, ``Diagram.simpleAssociator),
    (``AdjoinedUnit.newUnit_tree_overlap, ``Diagram.simpleAssociator_overlap),
    (``AdjoinedUnit.newUnit_tree_overlap, ``AdjoinedUnit.associator_newUnit_entry),
    (``AdjoinedUnit.associator_old_natural, ``AdjoinedUnit.associator_old_entry),
    (``AdjoinedUnit.old_tree_overlap, ``AdjoinedUnit.associator_old_entry),
    (``AdjoinedUnit.splitTensorIso_natural, ``AdjoinedUnit.splitTensorIso_old_basis),
    (``AdjoinedUnit.splitTensorIso_natural, ``AdjoinedUnit.splitTensorIso_new_basis),
    (``AdjoinedUnit.splitTensorIso, ``AdjoinedUnit.oldTensorCopies),
    (``AdjoinedUnit.splitTensorIso, ``AdjoinedUnit.newTensorCopies),
    (``Diagram.fixedCombIsBilimit, ``Diagram.fixedComb),
    (``Diagram.fixedCombIsoOfPaths, ``Diagram.FusionProjection.complete),
    (``Diagram.OrderTwoDecompositions.example6E4_biproducts, ``Diagram.fixedCombIsoOfPaths),
    (``Diagram.OrderTwoDecompositions.example6E4_reduced_biproducts, ``Diagram.ErasedWord.rootIsoOfRepresentative),
    (``Diagram.OrderTwoDecompositions.fourRedIso_centralProjectors, ``Diagram.RedCells.rootIdempotent_even),
    (``Diagram.RedDecomposition.oddConj_entry, ``Diagram.RedBlocks.oddEquiv_entry),
    (``Diagram.RedDecomposition.evenConj_entry, ``Diagram.RedBlocks.evenEquiv_entry),
    (``Diagram.RedDecomposition.evenConj_off, ``Diagram.RedDecomposition.strand_hom_eq_zero),
    (``Diagram.OrderTwoDecompositions.threeRedIso_clockShift, ``Diagram.OrderTwoDecompositions.threeRedIso_pauli),
    (``Diagram.OrderTwoDecompositions.threeRedIso_clockShift, ``Diagram.OrderTwoSmallBlocks.three_sites),
    (``Diagram.AbsorptionComparison.comparison_eq_iff, ``Diagram.AbsorptionComparison.comparison_eq_clock),
    (``Diagram.AbsorptionComparison.comparison_eq_iff, ``Diagram.BlackStrand.binary_clock_injective),
    (``Diagram.AbsorptionComparison.close_on_channel, ``Diagram.PivotalClosure.closePair_binaryProjector),
    (``Diagram.AbsorptionComparison.equal_iff_closed_channels, ``Diagram.strand_identity_ne_zero),
    (``Examples.DoubledGroup.closed_channels_iff, ``Diagram.AbsorptionComparison.equal_iff_closed_channels),
    (``Examples.DoubledGroup.closed_channels_iff, ``Diagram.AbsorptionComparison.comparison_eq_iff),
    (``Examples.DoubledGroup.forgetBit_not_full, ``Examples.DoubledGroup.boundary_hom_zero),
    (``Examples.DoubledGroup.boundary_hom_zero, ``Diagram.fixedTreeBasis)]
  let mut failures := #[]
  for (source,target) in pairs do
    let some p := path env source target |
      failures := failures.push (source,target)
      continue
    logInfo (String.intercalate " -> " (p.map (fun n => (privateToUserName? n |>.getD n).toString)))
  unless failures.isEmpty do
    throwError "Missing proof/definition paths: {failures}"
  logInfo m!"Verified {pairs.length} dependency paths."
end ExtensionDependencies
