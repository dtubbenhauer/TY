import TYSemigroups.BlackDuality
import TYSemigroups.RedDuality
import TYSemigroups.TensorExactPairing
import TYSemigroups.WholeGroupIdeal

/-! Duals of arbitrary reduced diagram words. Reverse the boundary, leave each
red strand unchanged, and invert each black strand in the group ideal. -/

open CategoryTheory MonoidalCategory

namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ

/-- Reverse the reduced boundary and substitute the chosen dual strand for
each letter. This also specifies the dual of the empty boundary. -/
def reversedWord (d : ErasedLetter S → ErasedWord S) (w : ErasedWord S) : ErasedWord S :=
  w.reverse.flatMap d

omit [Fintype S] in
@[simp] theorem reversedWord_cons (d : ErasedLetter S → ErasedWord S)
    (x : ErasedLetter S) (xs : ErasedWord S) :
    reversedWord d (x :: xs) = reversedWord d xs ++ d x := by simp [reversedWord]

/-- Pairings in both orientations, built from the chosen pairings of the
letters by nesting their cups and caps. -/
noncomputable def reversedWordPairings (d : ErasedLetter S → ErasedWord S)
    (p : letI := monoidal I χ hτ
         ∀ x : ErasedLetter S, ExactPairing (Object.mk (R := D) [x]) ⟨d x⟩ ×
           ExactPairing (Object.mk (R := D) (d x)) ⟨[x]⟩)
    (w : ErasedWord S) :
    letI := monoidal I χ hτ
    ExactPairing (Object.mk (R := D) w) ⟨reversedWord d w⟩ ×
      ExactPairing (Object.mk (R := D) (reversedWord d w)) ⟨w⟩ := by
  letI := monoidal I χ hτ
  induction w with
  | nil =>
    exact ⟨exactPairingUnit, exactPairingUnit⟩
  | cons x xs ih =>
    rw [reversedWord_cons]
    let X : Object D := ⟨[x]⟩
    let X' : Object D := ⟨d x⟩
    let T : Object D := ⟨xs⟩
    let T' : Object D := ⟨reversedWord d xs⟩
    letI : ExactPairing X X' := (p x).1
    letI : ExactPairing X' X := (p x).2
    letI : ExactPairing T T' := ih.1
    letI : ExactPairing T' T := ih.2
    exact ⟨tensorExactPairing X X' T T', tensorExactPairing T' T X' X⟩

/-- Invert a black strand via the ideal and keep the red self-dual. In the
following duality theorem the ideal is all of the ambient monoid. -/
noncomputable def inverseStrand (x : ErasedLetter S) : ErasedWord S :=
  strand (x.val.map fun s => I.incl ((I.retraction s)⁻¹))

omit [Fintype S] [Fintype A] in
private theorem incl_one_of_surjective (h : Function.Surjective I.incl) : I.incl 1 = 1 := by
  obtain ⟨a,ha⟩ := h 1
  have he := I.localUnit_mul_incl a
  rwa [ha, mul_one] at he

/-- When the ideal fills the monoid, each black label is a unit with inverse
given by its inverse in the ideal. -/
private noncomputable def fullUnit (h : Function.Surjective I.incl) (s : S) : Sˣ where
  val := s
  inv := I.incl ((I.retraction s)⁻¹)
  val_inv := by
    obtain ⟨a,rfl⟩ := h s
    rw [I.retraction_incl, ← I.incl.map_mul, mul_inv_cancel, incl_one_of_surjective I h]
  inv_val := by
    obtain ⟨a,rfl⟩ := h s
    rw [I.retraction_incl, ← I.incl.map_mul, inv_mul_cancel, incl_one_of_surjective I h]

private noncomputable def fullStrandPairings (h : Function.Surjective I.incl)
    (x : ErasedLetter S) :
    letI := monoidal I χ hτ
    ExactPairing (Object.mk (R := D) [x]) ⟨inverseStrand I x⟩ ×
      ExactPairing (Object.mk (R := D) (inverseStrand I x)) ⟨[x]⟩ := by
  letI := monoidal I χ hτ
  rw [← strand_nonunit x.property]
  obtain ⟨_ | s,hx⟩ := x
  · exact ⟨redStrandPairing I χ hτ (incl_one_of_surjective I h),
      redStrandPairing I χ hτ (incl_one_of_surjective I h)⟩
  · let g := fullUnit I h s
    exact ⟨blackUnitPairing I χ hτ g,
      show ExactPairing (strandObject I χ (τ := τ) (some (↑g⁻¹:S)))
          (strandObject I χ (τ := τ) (some (g:S))) from
        by simpa only [inv_inv] using blackUnitPairing I χ hτ g⁻¹⟩

/-- When the ideal fills the monoid, inversion of the reversed word gives its
left and right dual in the presented diagram category. -/
noncomputable def fullIdealWordPairings (h : Function.Surjective I.incl)
    (w : ErasedWord S) :
    letI := monoidal I χ hτ
    ExactPairing (Object.mk (R := D) w) ⟨reversedWord (inverseStrand I) w⟩ ×
      ExactPairing (Object.mk (R := D) (reversedWord (inverseStrand I) w)) ⟨w⟩ :=
  reversedWordPairings I χ hτ _ (fullStrandPairings I χ hτ h) w

omit [Fintype A] in
/-- In the local group presentation the inverse boundary uses ordinary group
inversion and leaves the red label unchanged. -/
theorem inverseStrand_whole (x : ErasedLetter A) :
    inverseStrand (GroupIdeal.whole A) x = strand (x.val.map Inv.inv) := by
  obtain ⟨_ | a,h⟩ := x
  · rfl
  · have hr : (GroupIdeal.whole A).retraction a = a :=
      (GroupIdeal.whole A).retraction_incl a
    change strand (some (((GroupIdeal.whole A).retraction a)⁻¹)) = strand (some a⁻¹)
    rw [hr]

end TYSemigroups.Diagram.ErasedWord
