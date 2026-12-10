import TYSemigroups.GrothendieckDiagramRecognition
import TYSemigroups.SixStrandRankOneClosure
import TYSemigroups.TYParameterRealizations
import TYSemigroups.TYCyclicClasses
import TYSemigroups.TYLocalGlobalDimension
import TYSemigroups.TYObstructionExamples

/-! Required proof-body paths from both directions of Theorem 4E.10 to the categorical pentagon,
finite-sum comparison, diagram recouplings, and intrinsic parameter scalars. -/
open Lean
namespace FourierEquivalenceDependencies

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

open TYSemigroups TYSemigroups.TYChannels in
run_cmd do
  let env ← getEnv
  let pairs := [
    (``Diagram.ErasedWord.localGlobalDimensionScalar_eq, ``Diagram.ErasedWord.localGlobalDimension),
    (``Diagram.ErasedWord.localGlobalDimensionScalar_eq, ``Diagram.ErasedWord.localPivotal_dimensions),
    (``Realization.card_cyclic_two, ``TYBicharacter.Cyclic.squares_two),
    (``Realization.card_cyclic_three, ``TYBicharacter.Cyclic.squares_three),
    (``Realization.card_cyclic_two, ``Realization.classParameterEquiv),
    (``Realization.card_cyclic_three, ``Realization.classParameterEquiv),
    (``ObstructionExamples.associative_uncategorifiable, ``FusionRules.tensor_assoc),
    (``ObstructionExamples.associative_uncategorifiable, ``Realization.necessary),
    (``ObstructionExamples.triangular_noPentagon, ``RecouplingRows.mixedScalar),
    (``ObstructionExamples.triangular_fourier_isUnit, ``TYBicharacter.fourier_mul_inverseFourier),
    (``ObstructionExamples.trivial_noIsomorphism, ``ThreeRedExtraction.entry_spec),
    (``Diagram.ErasedWord.localGlobalDimensionScalar_eq_zero_iff, ``Diagram.ErasedWord.localPivotal_dimensions),
    (``Diagram.ErasedWord.localGlobalDimensionScalar_eq, ``Pivotal.redDimension_sq),
    (``FusionSemisimplicity.Grothendieck.sumSubcategory_equivalent_diagram, ``Realization.recognizeFusionRules),
    (``FusionSemisimplicity.Grothendieck.sumSubcategory_equivalent_diagram, ``FusionSemisimplicity.Grothendieck.sumRealization),
    (``FusionSemisimplicity.Grothendieck.sumRealization, ``FusionSemisimplicity.Grothendieck.redSquare_of_grothendieck),
    (``FusionSemisimplicity.Grothendieck.sumRealization, ``FusionSemisimplicity.sumCoordinates),
    (``Realization.card_oneChannel_classes, ``Realization.classify_one_channel),
    (``Realization.oneChannelClassEquiv, ``Realization.realizeFourierModel),
    (``Realization.realizeFourierModel, ``Realization.exists_fourier_comparison),
    (``Realization.realizeFourierModel, ``exists_unital_categorical_fourier_data),
    (``Realization.realizeFourierModel, ``Realization.monoidalOfTable),
    (``Realization.realizeFourierModel, ``DiagramModel.raw_diagram),
    (``Realization.monoidalOfTable, ``Realization.extendBinary_natural),
    (``Realization.monoidalOfTable, ``Realization.simple_associativity_of_table),
    (``Realization.monoidalOfTable, ``Coherence.assoc_of_strands),
    (``Realization.monoidalOfTable, ``Realization.strandResolution),
    (``Realization.simple_associativity_of_table, ``Realization.associativity_of_channel_table),
    (``DiagramModel.raw_diagram, ``DiagramModel.diagram_overlap),
    (``DiagramModel.diagram_overlap, ``DiagramModel.positive_overlap),
    (``Realization.classifyData, ``Realization.diagram_equivalence_of_isometry),
    (``Realization.classifyData, ``Realization.diagram_isometry_of_equivalence),
    (``Realization.diagram_equivalence_of_isometry, ``Realization.associatorTable_reindex),
    (``Realization.diagram_equivalence_of_isometry, ``Realization.monoidalOfTable),
    (``Realization.diagram_equivalence_preserves_data, ``Realization.inducedGroupEquiv),
    (``Realization.diagram_equivalence_preserves_data, ``Realization.preservesParameters),
    (``Realization.diagram_equivalence_preserves_data, ``DiagramModel.raw_diagram),
    (``Realization.preservesParameters, ``TYParameters.mixed_scalar_transport),
    (``Realization.preservesParameters, ``TYParameters.unit_scalar_transport),
    (``Realization.inducedGroupEquiv, ``Realization.labelMap_red_all),
    (``Realization.existsUnique_fourier_data, ``Realization.parameters_eq_fourier),
    (``Realization.classParameterEquiv, ``Realization.classifyData),
    (``Realization.classParameterEquiv, ``Realization.realizeFourierModel),
    (``Realization.card_cyclic_five, ``Realization.classParameterEquiv),
    (``Realization.card_cyclic_five, ``TYBicharacter.Cyclic.squares_five),
    (``Realization.classify_cyclic, ``TYBicharacter.Cyclic.isometry_iff),
    (``Diagram.SixStrandPauli.rankOne_ambientClosures, ``Diagram.SixStrandPauli.rankOne_closures),
    (``Diagram.SixStrandPauli.rankOne_closures, ``Diagram.RedPowerTrace.scalar_matrixUnit),
    (``Realization.classifyRealizations, ``Realization.inducedGroupEquiv),
    (``Realization.classifyRealizations, ``Realization.preservesParameters),
    (``Realization.classifyRealizations, ``Realization.monoidalOfIsometry)]
  let mut failures := #[]
  for (source,target) in pairs do
    let some p := path env source target |
      failures := failures.push (source,target)
      continue
    logInfo (String.intercalate " -> " (p.map (fun n => (privateToUserName? n |>.getD n).toString)))
  unless failures.isEmpty do
    throwError "Missing proof/definition paths: {failures}"
  logInfo m!"Verified {pairs.length} project dependency paths."
end FourierEquivalenceDependencies
