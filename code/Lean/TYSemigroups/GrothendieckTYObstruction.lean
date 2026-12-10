import TYSemigroups.CategoricalTYNecessity
import TYSemigroups.FusionSemisimplicityClosure

/-! # The group and characteristic obstructions of Proposition 4E.14
The category may have nonsplit extensions. All four product rules in this
statement are equations in its exact-sequence Grothendieck group. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.FusionSemisimplicity.Grothendieck
noncomputable section
variable {A C k : Type*} [Group A] [Fintype A] [Field k] [IsAlgClosed k]
    [Category C] [Abelian C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (X : Option A → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    [HasBiproduct (fun a : A => X (some a))]

theorem comm_and_order_of_grothendieck
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)
    (length : ∀ Y : C, ∃ s, Factors X Y s)
    (bb : ∀ a b, classOf (X (some a) ⊗ X (some b)) = classOf (X (some (a*b))))
    (bm : ∀ a, classOf (X (some a) ⊗ X none) = classOf (X none))
    (mb : ∀ b, classOf (X none ⊗ X (some b)) = classOf (X none))
    (mm : classOf (X none ⊗ X none) = ∑ a : A, classOf (X (some a))) :
    (∀ a b : A, a*b=b*a) ∧ (Fintype.card A : k) ≠ 0 := by
  have iso {Y : C} {a : Option A} (h : classOf Y = classOf (X a)) : Nonempty (Y ≅ X a) :=
    (factors_of_class X labels length (s := {a}) (by simpa [classSum] using h)).single_iso
  exact TYChannels.comm_and_order X (fun a b => (iso (bb a b)).some)
    (fun a => (iso (bm a)).some) (fun a => (iso (mb a)).some)
    (redSquare_of_grothendieck X labels length bb bm mm).some labels
end
end TYSemigroups.FusionSemisimplicity.Grothendieck
