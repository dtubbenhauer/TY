import TYSemigroups.Examples.HopfMatrix
import TYSemigroups.HopfLinks
import TYSemigroups.BraidClosureHopf
import TYSemigroups.BraidClosureFraming
import TYSemigroups.BraidClosureIsing
import TYSemigroups.QuadraticCoordinateBraidings
import TYSemigroups.Examples.KleinRibbonClosures
import Lean.Util.FoldConsts

/-! Trace selected dependencies through *values* in the checked environment. Each edge
means that the next constant occurs in the proof or definition of the previous one.
Only project constants are expanded. A required path disappearing fails this check.
The independent, project-wide axiom audit additionally traverses declaration types. -/
open Lean
namespace ClosureDependencyAudit

private def projectName (n : Name) : Bool :=
  `TYSemigroups |>.isPrefixOf (privateToUserName? n |>.getD n)

/-- Breadth-first traversal with predecessor chains. Long paths through library
internals are irrelevant to these diagram-to-formula checks. -/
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
    (``Hopf.link, ``PivotalTrace.right),
    (``Hopf.link, ``Hopf.monodromy),
    (``Hopf.monodromy, ``Braiding.localRestrictionEquiv),
    (``Hopf.link_red_red, ``Hopf.trace_channel),
    (``Hopf.link_red_red, ``ErasedWord.simpleFusion_cancel),
    (``Hopf.link_red_red, ``Hopf.crossing_on_split),
    (``Hopf.black_transparent_iff, ``ErasedWord.ambientSimpleResolution),
    (``Examples.HopfMatrix.transparent_iff_sum_of_units, ``ErasedWord.exists_simple_biproduct),
    (``BraidClosure.closePair_eq_trace, ``PivotalClosure.closePair_binaryProjector),
    (``BraidClosure.hopf_eq_two, ``Hopf.trace_channel),
    (``BraidClosure.braidPower, ``Braiding.redCrossingUnit),
    (``BraidClosure.power_expansion, ``Braiding.redCrossingUnit_inv_eq_sum),
    (``BraidClosure.value, ``PivotalTrace.right),
    (``BraidClosure.closure_eq_value, ``RedPowerTrace.ambientClosure_eq_scalar),
    (``BraidClosure.value_mod_four, ``BraidClosure.power_expansion),
    (``BraidClosure.value_mod_four, ``TYBicharacter.Refinement.q_pow_four),
    (``BraidClosure.trefoil_diagram, ``Braiding.balance_red),
    (``BraidClosure.trefoil_diagram, ``BraidClosure.power_expansion),
    (``QuadraticCoordinates.existsUnique_formula, ``QuadraticCoordinates.refinementEquiv),
    (``QuadraticCoordinates.refinementEquiv, ``TYBicharacter.characterEquiv),
    (``QuadraticCoordinates.refinement, ``QuadraticCoordinates.formula),
    (``QuadraticCoordinates.diagramEquiv, ``Braiding.diagramBraidingEquiv),
    (``QuadraticCoordinates.coordinate_red_crossing, ``Braiding.redCrossing_eq_sum),
    (``QuadraticCoordinates.coordinate_red_twist, ``Braiding.balance_red),
    (``Examples.KleinRibbon.trefoil_table, ``BraidClosure.power_expansion)]
  let mut failures := #[]
  for (source,target) in pairs do
    let some p := path env source target |
      failures := failures.push (source,target)
      continue
    logInfo (String.intercalate " -> " (p.map (fun n => (privateToUserName? n |>.getD n).toString)))
  unless failures.isEmpty do
    throwError "Missing proof/definition paths: {failures}"
end ClosureDependencyAudit
