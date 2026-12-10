import TYSemigroups.AmbientDualObstruction

/-! Black labels of a proper group ideal also have no ambient dual. -/
open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

omit [Fintype A] [Fintype S] in
/-- An ideal label is an ambient unit precisely when the ideal fills the monoid. -/
theorem idealLabel_isUnit_iff_full (a : A) : IsUnit (I.incl a) ↔ Function.Surjective I.incl := by
  constructor
  · rintro ⟨u, hu⟩ s
    obtain ⟨b, hb⟩ := I.right_closed a (↑(u⁻¹) * s)
    exact ⟨b, by simpa [← hu, ← mul_assoc] using hb⟩
  · exact fun h => isUnit_of_full_ideal I h _

include hτ in
/-- Every candidate on either side is excluded, even an arbitrary finite direct sum. -/
theorem properIdealLabel_no_pairing (hI : ¬ Function.Surjective I.incl) (a : A) :
    letI := additiveMonoidalCategory I χ hτ
    let X := (Mat_.embedding (Object D)).obj ⟨strand (some (I.incl a))⟩
    ∀ Y : Mat_ (Object D), IsEmpty (ExactPairing X Y) ∧ IsEmpty (ExactPairing Y X) := by
  exact fun Y => excludedLabel_no_pairing I χ hτ (some (I.incl a)) (fun h => hI ((idealLabel_isUnit_iff_full I a).mp h)) Y

end TYSemigroups.Diagram.ErasedWord
