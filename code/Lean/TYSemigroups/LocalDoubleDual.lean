import TYSemigroups.PivotalDoubleDual
import TYSemigroups.LocalRigidity

/-! The pivotal problem for the actual additive group-ideal diagrams.
The chosen right dual of a finite sum of words is the matching sum of
reversed, inverted words. Its cups and caps are those of §7A. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations (GroupIdeal.whole A) χ τ
local notation "C" => Mat_ (Object D)
/-- The twice-bent diagram functor for the specified local cups and caps. -/
noncomputable abbrev localDoubleDual : C ⥤ C :=
  letI := additiveMonoidalCategory (GroupIdeal.whole A) χ hτ
  letI := groupIdealAdditiveRigid χ hτ
  Pivotal.doubleDual C

/-- The entire type of pivotal structures on the local additive category. -/
abbrev LocalPivotalStructure :=
  letI := additiveMonoidalCategory (GroupIdeal.whole A) χ hτ
  letI := groupIdealAdditiveRigid χ hτ
  Pivotal.Structure C

theorem localDoubleDual_obj (X : C) :
    (localDoubleDual χ hτ).obj X =
      dualSum (GroupIdeal.whole A) χ (dualSum (GroupIdeal.whole A) χ X) := rfl

theorem localDoubleDual_map {X Y : C} (f : X ⟶ Y) :
    letI := additiveMonoidalCategory (GroupIdeal.whole A) χ hτ
    letI := groupIdealAdditiveRigid χ hτ
    (localDoubleDual χ hτ).map f = (fᘁ)ᘁ := rfl

/-- Unfolding the selected dual pair recovers the §7A matrix of cups and
caps, with the summands paired on matching indices. -/
theorem localDoubleDual_pair (X : C) :
    letI := additiveMonoidalCategory (GroupIdeal.whole A) χ hτ
    letI := groupIdealAdditiveRigid χ hτ
    HasRightDual.exact (X := X) =
      (fullIdealSumPairings (GroupIdeal.whole A) χ hτ (GroupIdeal.whole_surjective A) X).1 := rfl

/-- The tensor comparison on a pair of actual local diagram sums is the
comparison of their nested duals followed by the mate of the inverse
single-dual comparison. -/
theorem localDoubleDual_tensor (X Y : C) :
    letI := additiveMonoidalCategory (GroupIdeal.whole A) χ hτ
    letI := groupIdealAdditiveRigid χ hτ
    Functor.LaxMonoidal.μ (localDoubleDual χ hτ) X Y =
      (Pivotal.singleComparison (Yᘁ) (Xᘁ)).hom ≫ ((Pivotal.singleComparison X Y).inv)ᘁ := by
  letI := additiveMonoidalCategory (GroupIdeal.whole A) χ hτ
  letI := groupIdealAdditiveRigid χ hτ
  exact Pivotal.tensorComparison_hom X Y

/-- At the local unit the comparison is the twice-bent identity from the
two standard unit pairings to the two selected local pairings. -/
theorem localDoubleDual_unit :
    letI := additiveMonoidalCategory (GroupIdeal.whole A) χ hτ
    letI := groupIdealAdditiveRigid χ hτ
    Functor.LaxMonoidal.ε (localDoubleDual χ hτ) = Pivotal.PairedTriple.map
      (Pivotal.PairedTriple.unit C) (Pivotal.PairedTriple.chosen (𝟙_ C)) (𝟙 (𝟙_ C)) := rfl

end TYSemigroups.Diagram.ErasedWord
