import TYSemigroups.BraidingClassification
import TYSemigroups.ComplexOrderTwoData
import Mathlib.Algebra.Field.ZMod

/-! Valid TY data over the seven-element field with no categorical braiding. -/
namespace TYSemigroups.Examples.BraidingField
open ComplexOrderTwo Diagram Diagram.Braiding
abbrev K := ZMod 7
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def entry (a b : C₂) : Kˣ := if a=1 ∨ b=1 then 1 else -1
private def char (a : C₂) : C₂ →* Kˣ where
  toFun := entry a
  map_one' := by simp [entry]
  map_mul' b c := (by decide : ∀ a b c : C₂, entry a (b*c)=entry a b * entry a c) a b c

def pairing : TYBicharacter C₂ K where
  pairing := {
    toFun := char
    map_one' := MonoidHom.ext fun a => (by decide : ∀ a : C₂, entry 1 a=1) a
    map_mul' := fun a b => MonoidHom.ext fun c =>
      (by decide : ∀ a b c : C₂, entry (a*b) c = entry a c * entry b c) a b c }
  symmetric := by intro a b; change entry a b=entry b a; simp [entry,or_comm]
  nondegenerate := fun a h => ⟨g,(by decide : ∀ a : C₂, a≠1 → entry a g ≠ 1) a h⟩

theorem normalized : (Fintype.card C₂ : K)*(2:K)^2=1 := by decide

theorem no_refinement : IsEmpty pairing.Refinement := by
  constructor
  intro q
  have h := q.q_sq (by decide : ∀ a : C₂, a*a=1) g
  have sq : (q.q g : K)^2 = -1 := by
    rw [← Units.val_pow_eq_pow_val, h]
    decide
  exact (by decide : ∀ x : K, x^2 ≠ -1) _ sq

/-- The field obstruction rules out every braiding on the actual diagrams. -/
theorem no_diagram_braiding :
    IsEmpty (additiveSemigroupal (globalRelations (GroupIdeal.whole C₂) pairing (2:K))).Braiding :=
  ⟨fun c => no_refinement.false (((diagramBraiding_nonempty_iff _ pairing normalized).mp ⟨c⟩).2.2.some.toRefinement)⟩

end TYSemigroups.Examples.BraidingField
