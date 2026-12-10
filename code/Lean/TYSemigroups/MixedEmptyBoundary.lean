import TYSemigroups.ErasedMixedDimension
import TYSemigroups.Example5E4

/-! Empty boundaries in Proposition 5E.3 and the last assertion of Example 5E.4.
An even positive red count selects all ideal roots. The empty boundary selects
only the global identity, so a proper group ideal gives a vanishing Hom in both
directions for every boundary containing red. -/

namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ

omit [Fintype A] [Fintype S] in
/-- The global identity belongs to the group ideal precisely when its local identity is global. -/
private theorem global_in_ideal_iff :
    (∃ a : A, I.incl a = (1 : S)) ↔ I.localUnit = 1 := by
  constructor
  · rintro ⟨a, ha⟩
    have h := I.localUnit_mul_incl a
    rwa [ha, mul_one] at h
  · exact fun h => ⟨1, h⟩

include hτ

open scoped Classical in
/-- Both orders of Hom between the empty word and any positive even boundary. -/
theorem finrank_empty_even (W : ErasedWord S) {r : ℕ} (hr : 0 < r)
    (hW : redCount W = 2 * r) :
    let d := if I.localUnit = 1 then Fintype.card A ^ (r - 1) else 0
    Module.finrank k (Hom D [] W) = d ∧ Module.finrank k (Hom D W []) = d := by
  classical
  dsimp only
  have hn : 2 * r ≠ 0 := by omega
  simp [mixedWord_finrank I χ τ hτ, mixedHomDimension, hW, hn, global_in_ideal_iff]

/-- For a proper ideal the global unit has no maps to or from any boundary
containing red. In particular this applies to all positive even red powers. -/
theorem finrank_empty_mixed_of_proper (hI : ¬ Function.Surjective I.incl)
    (W : ErasedWord S) (hW : 0 < redCount W) :
    Module.finrank k (Hom D [] W) = 0 ∧ Module.finrank k (Hom D W []) = 0 := by
  classical
  simp [mixedWord_finrank I χ τ hτ, mixedHomDimension, Nat.ne_of_gt hW,
    global_in_ideal_iff, localUnit_ne_one_of_proper I hI]

end TYSemigroups.Diagram.ErasedWord
