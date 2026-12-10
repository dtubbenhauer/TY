import TYSemigroups.ThreeRedAssociatorExtraction
import TYSemigroups.FusionSemisimplicityGrothendieck

/-! # The red associator from Grothendieck multiplication
The hypotheses specify simple labels, finite length, and the fusion rules in
the Grothendieck group. The red-square isomorphism, both absorptions, and the
invertible block of the given associator are outputs. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.ThreeRedExtraction
noncomputable section
variable {A C : Type*} [Fintype A] [Category C] [Preadditive C]
  {W : C} {X : A → C} [HasBiproduct X]

def splittingOfIso (i : W ≅ ⨁ X) : Splitting W X where
  proj a := i.hom ≫ biproduct.π X a
  incl a := biproduct.ι X a ≫ i.inv
  same a := by simp
  different {a b} h := by simp [biproduct.ι_π_ne X h]
  complete := by
    classical
    simp_rw [Category.assoc]
    rw [← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π X _)]
    have ht : (∑ a, biproduct.π X a ≫ biproduct.ι X a) = 𝟙 _ := by
      apply biproduct.hom_ext
      intro a
      rw [Preadditive.sum_comp, Finset.sum_eq_single a]
      · simp
      · intro b _ hne; simp [biproduct.ι_π, hne]
      · simp
    rw [← Preadditive.sum_comp, ht]
    simp

end
end TYSemigroups.ThreeRedExtraction

namespace TYSemigroups.ThreeRedExtraction
open FusionSemisimplicity FusionSemisimplicity.Grothendieck
noncomputable section
variable {A C k : Type*} [Group A] [Fintype A] [DecidableEq A]
    [Field k] [IsAlgClosed k] [Category C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
    (X : Option A → C) [∀ a, Simple (X a)]
    [HasBiproduct (fun a : A => X (some a))] [FiniteDimensional k (X none ⟶ X none)]

/-- The three-red change of basis of the given category, constructed all the
way from class identities. The matrix inverse is the block of the inverse
associator. Both matrices use the same chosen binary vertices. -/
theorem associator_from_grothendieck
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)
    (length : ∀ Y : C, ∃ s, Factors X Y s)
    (bb : ∀ a b, classOf (X (some a) ⊗ X (some b)) = classOf (X (some (a*b))))
    (bm : ∀ a, classOf (X (some a) ⊗ X none) = classOf (X none))
    (mb : ∀ b, classOf (X none ⊗ X (some b)) = classOf (X none))
    (mm : classOf (X none ⊗ X none) = ∑ a : A, classOf (X (some a))) :
    ∃ (s : Splitting (X none ⊗ X none) (fun a : A => X (some a)))
      (l : ∀ a : A, X (some a) ⊗ X none ≅ X none)
      (r : ∀ a : A, X none ⊗ X (some a) ≅ X none),
      associatorMatrix (k:=k) s l r * inverseAssociatorMatrix s l r = 1 ∧
      inverseAssociatorMatrix (k:=k) s l r * associatorMatrix s l r = 1 := by
  have iso {Y : C} (h : classOf Y = classOf (X none)) : Nonempty (Y ≅ X none) :=
    (factors_of_class X labels length (s := {none}) (by simpa [classSum] using h)).single_iso
  let s := splittingOfIso (redSquare_of_grothendieck X labels length bb bm mm).some
  let l := fun a => (iso (bm a)).some
  let r := fun a => (iso (mb a)).some
  exact ⟨s, l, r, associatorMatrix_inverse s l r⟩

end
end TYSemigroups.ThreeRedExtraction
