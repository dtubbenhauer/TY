import TYSemigroups.GlobalRecoupling
import TYSemigroups.WholeGroupIdeal

/-! The evaluation of a tensor pair restricted to a fusion channel.
All vertex maps are morphisms in the local TY diagram quotient. -/
namespace TYSemigroups.Diagram.DualChannels

noncomputable section

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]

def dualLabel (x : Option A) := x.map Inv.inv

def coefficient (τ : k) (x y : Option A) : k :=
  if x.isNone && y.isNone then τ⁻¹ else 1

omit [Fintype A] in
@[simp] theorem coefficient_reversed (τ : k) (x y : Option A) :
    coefficient τ (dualLabel y) (dualLabel x) = coefficient τ x y := by
  cases x <;> cases y <;> rfl

omit [Fintype A] in
@[simp] theorem dualLabel_dualLabel (x : Option A) : dualLabel (dualLabel x) = x := by
  cases x <;> simp [dualLabel]

variable (χ : TYBicharacter A k) {τ : k}
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "unitL" => some (1 : A)

abbrev out (x y t : Option A) := t ∈ outputs J x y

theorem reverse_channel {x y t : Option A} (h : out x y t) :
    out (dualLabel y) (dualLabel x) (dualLabel t) := by cases x <;> cases y <;> cases t <;> simp_all [out, outputs, FusionRules.simple, dualLabel, GroupIdeal.whole, mul_assoc, mul_left_comm, mul_comm]


end
end TYSemigroups.Diagram.DualChannels
