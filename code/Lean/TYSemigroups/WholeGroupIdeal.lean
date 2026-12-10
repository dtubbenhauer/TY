import TYSemigroups.GroupIdeal

namespace TYSemigroups.GroupIdeal

/-- The ideal used for the local diagram category, with the group as its
own ambient monoid and its own identity as unit. -/
def whole (A : Type*) [Group A] : GroupIdeal A A where
  incl := MulHom.id A
  incl_injective := Function.injective_id
  left_closed s a := ⟨s * a, rfl⟩
  right_closed a s := ⟨a * s, rfl⟩

theorem whole_surjective (A : Type*) [Group A] :
    Function.Surjective (whole A).incl := Function.surjective_id

end TYSemigroups.GroupIdeal
