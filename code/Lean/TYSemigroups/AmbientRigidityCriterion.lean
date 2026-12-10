import TYSemigroups.AmbientDualObstruction
import TYSemigroups.LocalRigidity

/-! Proposition 7A.1 in the additive category of diagrams with global-unit erasure. -/

open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (Object D)

/-- A singleton additive summand labelled by a simple; the global black unit
is represented by the empty word. -/
noncomputable abbrev simpleSum (t : Option S) : C :=
  (Mat_.embedding (Object D)).obj ⟨strand t⟩

local notation "B" => simpleSum I χ (τ := τ)

/-- Include a pairing of two words as a one-entry pairing in the finite
additive envelope. -/
noncomputable def singletonSumPairing (X Y : Object D)
    (p : letI := monoidal I χ hτ; ExactPairing X Y) :
    letI := additiveMonoidalCategory I χ hτ
    ExactPairing ((Mat_.embedding _).obj X) ((Mat_.embedding _).obj Y) :=
  finiteSumExactPairing I χ hτ (fun _ : PUnit.{1} => X) (fun _ => Y) (fun _ => p)

/-- The explicit dual pair of an ambient black unit and its inverse, included
as singleton finite sums. -/
noncomputable def ambientBlackUnitPairing (u : Sˣ) :
    letI := additiveMonoidalCategory I χ hτ
    ExactPairing (B (some (u : S))) (B (some (↑u⁻¹ : S))) :=
  singletonSumPairing I χ hτ _ _ (blackUnitPairing I χ hτ u)

/-- The self-pairing of the red singleton sum when the global unit lies in the ideal. -/
noncomputable def ambientRedPairing (h : Function.Surjective I.incl) :
    letI := additiveMonoidalCategory I χ hτ
    ExactPairing (B none) (B none) := by
  have he : I.incl 1 = 1 := by
    obtain ⟨a, ha⟩ := h 1
    simpa [GroupIdeal.localUnit, ha] using I.localUnit_mul_incl a
  exact singletonSumPairing I χ hτ _ _ (redStrandPairing I χ hτ he)

/-- Either choice of handedness detects precisely the units of the ambient
monoid, allowing arbitrary finite sums as dual candidates. -/
theorem ambientBlackDuals_iff (s : S) :
    letI := additiveMonoidalCategory I χ hτ
    (Nonempty (HasRightDual (B (some s))) ↔ IsUnit s) ∧
      (Nonempty (HasLeftDual (B (some s))) ↔ IsUnit s) := by
  letI := additiveMonoidalCategory I χ hτ
  have f := black_dual_requires_unit I χ hτ s
  refine ⟨⟨fun h => f (Or.inl h), ?_⟩, ⟨fun h => f (Or.inr h), ?_⟩⟩
  · rintro ⟨u, rfl⟩
    exact ⟨{ rightDual := B (some (↑u⁻¹ : S)), exact := ambientBlackUnitPairing I χ hτ u }⟩
  · rintro ⟨u, rfl⟩
    refine ⟨{ leftDual := B (some (↑u⁻¹ : S)), exact := ?_ }⟩
    simpa only [inv_inv] using ambientBlackUnitPairing I χ hτ u⁻¹

/-- A red simple has a left or a right dual precisely in the full-ideal case. -/
theorem ambientRedDuals_iff :
    letI := additiveMonoidalCategory I χ hτ
    (Nonempty (HasRightDual (B none)) ↔ Function.Surjective I.incl) ∧
      (Nonempty (HasLeftDual (B none)) ↔ Function.Surjective I.incl) := by
  letI := additiveMonoidalCategory I χ hτ
  have f := red_dual_requires_full_ideal I χ hτ
  exact ⟨⟨fun h => f (Or.inl h), fun h => ⟨{ rightDual := B none, exact := ambientRedPairing I χ hτ h }⟩⟩,
    ⟨fun h => f (Or.inr h), fun h => ⟨{ leftDual := B none, exact := ambientRedPairing I χ hτ h }⟩⟩⟩

/-- A dual supplied with its cup and cap is isomorphic to the inverse strand. -/
noncomputable def ambientBlackRightDualIso (u : Sˣ) (Y : C)
    (p : letI := additiveMonoidalCategory I χ hτ; ExactPairing (B (some (u : S))) Y) :
    Y ≅ B (some (↑u⁻¹ : S)) := by
  letI := additiveMonoidalCategory I χ hτ
  exact rightDualIso p (ambientBlackUnitPairing I χ hτ u)

/-- The global additive category of reduced diagrams is rigid exactly
when the group ideal is the whole monoid. -/
theorem ambientRigid_iff :
    letI := additiveMonoidalCategory I χ hτ
    Nonempty (RigidCategory C) ↔ Function.Surjective I.incl := by
  letI := additiveMonoidalCategory I χ hτ
  constructor
  · rintro ⟨r⟩
    letI : RigidCategory C := r
    exact (ambientRedDuals_iff I χ hτ).1.mp ⟨inferInstance⟩
  · exact fun h => ⟨fullIdealAdditiveRigid I χ hτ h⟩

end TYSemigroups.Diagram.ErasedWord
