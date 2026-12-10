import TYSemigroups.TYClassificationRelabelling
import TYSemigroups.TYCyclicRoots
import TYSemigroups.FusionSemisimplicityGrothendieck

/-! Client tests of (4E.11) with a fixed relabelling, and of the ambient K₀ splitting. -/
open CategoryTheory CategoryTheory.Limits TYSemigroups
open TYSemigroups.TYChannels.Realization TYSemigroups.TYBicharacter.Cyclic
namespace PaperReleaseClient.Classification
noncomputable section
abbrev C₅ := Multiplicative (ZMod 5)
private abbrev two : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
private abbrev four : (ZMod 5)ˣ := ZMod.unitOfCoprime 4 (by decide)

/-- In Example 4E.13 the equivalence from exponent 1 to exponent 4
can be chosen to send every black label a to 2a. -/
theorem double_labels_mod_five (ω : ℂ) (hω : IsPrimitiveRoot ω 5)
    (τ : ℂ) (h : (Fintype.card C₅ : ℂ)*τ^2=1) :
    let M := diagram (unitParameters ω hω 1) τ h
    let N := diagram (unitParameters ω hω four) τ h
    ∃ E : M.C ≌ N.C, E.functor.Additive ∧ E.functor.Linear ℂ ∧ HasMonoidalInverse E ∧
      ∀ t, Nonempty (E.functor.obj (M.strand t) ≅ N.strand (t.map (relabelUnit two))) := by
  apply (classifyDataWithRelabelling _ _ _ _ _ _ _).2
  refine ⟨?_, rfl⟩
  let χ := (exists_pairing_of_primitive hω).choose
  have e := pullback_rescale χ four two
  rw [show four*two^2 = 1 by decide] at e
  exact fun a b => congrArg (fun P : TYBicharacter C₅ ℂ => P.value a b) e

/-- The same relabelling cannot act by a self-equivalence at exponent 1.
In particular, ordinary equivalence of the two objects of comparison would
lose information about the specified action on the simple labels. -/
theorem double_labels_not_autoequivalence (ω : ℂ) (hω : IsPrimitiveRoot ω 5)
    (τ : ℂ) (h : (Fintype.card C₅ : ℂ)*τ^2=1) :
    let M := diagram (unitParameters ω hω 1) τ h
    ¬∃ E : M.C ≌ M.C, E.functor.Additive ∧ E.functor.Linear ℂ ∧ HasMonoidalInverse E ∧
      ∀ t, Nonempty (E.functor.obj (M.strand t) ≅ M.strand (t.map (relabelUnit two))) := by
  intro M E
  have pair := ((classifyDataWithRelabelling (unitParameters ω hω 1) (unitParameters ω hω 1) τ τ h h (relabelUnit two)).1 E).1
  have eq := pair (generator 5) (generator 5)
  rw [relabelUnit_generator, generator_entry] at eq
  have gen : (unitParameters ω hω 1).value (generator 5) (generator 5) = ω := by
    simpa [show (1 : ZMod 5).val = 1 by rfl] using unitParameters_value ω hω 1 1 1
  rw [gen] at eq
  change ω ^ 4 = ω at eq
  have cube : ω ^ 3 = 1 := by
    apply mul_right_cancel₀ (hω.ne_zero (by decide))
    simpa [pow_succ] using eq
  exact (by decide : ¬5 ∣ 3) (hω.dvd_of_pow_eq_one 3 cube)

open TYSemigroups.FusionSemisimplicity TYSemigroups.FusionSemisimplicity.Grothendieck
open CategoryTheory.MonoidalCategory

/-- This is an isomorphism in the original abelian category. Splitting is
deduced before passing to the full subcategory of sums of simples. -/
theorem original_red_square {A C : Type*} [Group A] [Fintype A] [Category C] [Abelian C]
    [MonoidalCategory C] [RightRigidCategory C] (X : Option A → C)
    [∀ a, Simple (X a)] [HasBiproduct (fun a : A => X (some a))]
    (labels : ∀ {a b}, (X a ≅ X b) → a = b) (length : ∀ Y, ∃ s, Factors X Y s)
    (bb : ∀ a b, classOf (X (some a) ⊗ X (some b)) = classOf (X (some (a*b))))
    (bm : ∀ a, classOf (X (some a) ⊗ X none) = classOf (X none))
    (mm : classOf (X none ⊗ X none) = ∑ a : A, classOf (X (some a))) :
    Nonempty (X none ⊗ X none ≅ ⨁ fun a : A => X (some a)) :=
  redSquare_of_grothendieck X labels length bb bm mm

end
end PaperReleaseClient.Classification
