import TYSemigroups.GroupIdeal
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Multiset.Bind

/-!
# The additive fusion rules (3C.6)

A multiset of labels records the simple summands of a formal direct sum,
including multiplicities. The label `none` is the red simple and `some s`
is black. Associativity here is equality of multiplicities. Choosing
reassociation isomorphisms and proving their pentagon are further steps.
-/

namespace TYSemigroups.FusionRules

variable {A S : Type*} [Group A] [Semigroup S] [Fintype A] (I : GroupIdeal A S)

/-- The simple summands of the tensor product of two labels. -/
def simple : Option S → Option S → Multiset (Option S)
  | some s, some t => {some (s * t)}
  | some _, none => {none}
  | none, some _ => {none}
  | none, none => (Finset.univ : Finset A).val.map (fun a => some (I.incl a))

/-- Tensor product extended additively in both inputs. -/
def tensor (X Y : Multiset (Option S)) : Multiset (Option S) :=
  X.bind fun x => Y.bind (simple I x)

@[simp] theorem singleton_tensor_singleton (x y : Option S) :
    tensor I {x} {y} = simple I x y := by simp [tensor]

theorem add_tensor (X Y Z : Multiset (Option S)) :
    tensor I (X + Y) Z = tensor I X Z + tensor I Y Z := by simp [tensor]

theorem tensor_add (X Y Z : Multiset (Option S)) :
    tensor I X (Y + Z) = tensor I X Y + tensor I X Z := by simp [tensor]

omit [Group A] in
private theorem reindex {β : Type*} (f : A → β) (p : A ≃ A) :
    (Finset.univ : Finset A).val.map (fun a => f (p a)) = Finset.univ.val.map f := by
  calc
    _ = (Finset.univ.val.map p).map f := (Multiset.map_map f p _).symm
    _ = _ := congrArg (Multiset.map f) (Multiset.map_univ_val_equiv p)

/-- The two possible bracketings have the same multiset of roots. -/
theorem simple_assoc (x y z : Option S) :
    (simple I x y).bind (fun t => simple I t z) =
      (simple I y z).bind (simple I x) := by
  cases x <;> cases y <;> cases z <;>
    simp [simple, Multiset.bind_map, mul_assoc]
  · rename_i s
    simpa only [Equiv.coe_mulRight, I.incl_mul_retraction] using
      reindex (fun a => some (I.incl a)) (Equiv.mulRight (I.retraction s))
  · rename_i s
    symm
    simpa only [Equiv.coe_mulLeft, I.incl_retraction_mul] using
      reindex (fun a => some (I.incl a)) (Equiv.mulLeft (I.retraction s))

/-- Associativity of the fusion rules for arbitrary finite formal sums. -/
theorem tensor_assoc (X Y Z : Multiset (Option S)) :
    tensor I (tensor I X Y) Z = tensor I X (tensor I Y Z) := by
  simp only [tensor, Multiset.bind_assoc]
  apply Multiset.bind_congr
  intro x _
  apply Multiset.bind_congr
  intro y _
  rw [Multiset.bind_bind (simple I x y) Z]
  apply Multiset.bind_congr
  intro z _
  exact simple_assoc I x y z

end TYSemigroups.FusionRules
