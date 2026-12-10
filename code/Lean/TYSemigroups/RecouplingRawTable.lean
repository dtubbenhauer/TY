import TYSemigroups.RecouplingPathRows

/-! # The eight entries of a multiplicity-free TY table

A permitted channel is determined by the labels and the output except in the
three-red block. The particular representatives below use the total output
for the second index of B, d, E, as in (4B.1). This construction does not
require the group to be commutative. -/
namespace TYSemigroups.VertexGauge.RawCoefficients
noncomputable section
variable {G k : Type*} [Group G] [Field k]

abbrev EntryTable (G k : Type*) := Option G → Option G → Option G → Option G → Option G → Option G → k

def Permitted (a b c t e j : Option G) : Prop :=
  admissible a b e ∧ admissible e c t ∧ admissible b c j ∧ admissible a j t

def SingleEntriesNonzero (F : EntryTable G k) : Prop :=
  ∀ a b c t e j, (a ≠ none ∨ b ≠ none ∨ c ≠ none) → Permitted a b c t e j → F a b c t e j ≠ 0

variable (F : EntryTable G k)
def ofEntries (hUnit : SingleEntriesNonzero F) : RawCoefficients G k where
  omega a b c := Units.mk0 (F (some a) (some b) (some c) (some (a*b*c)) (some (a*b)) (some (b*c)))
    (hUnit _ _ _ _ _ _ (by simp) (by simp [Permitted, admissible,mul_assoc]))
  u a b := Units.mk0 (F (some a) (some b) none none (some (a*b)) none)
    (hUnit _ _ _ _ _ _ (by simp) (by simp [Permitted,admissible]))
  v a b := Units.mk0 (F none (some a) (some b) none none (some (a*b)))
    (hUnit _ _ _ _ _ _ (by simp) (by simp [Permitted,admissible]))
  chi a b := Units.mk0 (F (some a) none (some b) none none none)
    (hUnit _ _ _ _ _ _ (by simp) (by simp [Permitted,admissible]))
  B a x := Units.mk0 (F (some a) none none (some x) none (some (a⁻¹*x)))
    (hUnit _ _ _ _ _ _ (by simp) (by simp [Permitted,admissible]))
  d a x := Units.mk0 (F none (some a) none (some x) none none)
    (hUnit _ _ _ _ _ _ (by simp) (by simp [Permitted,admissible]))
  E a x := Units.mk0 (F none none (some a) (some x) (some (x*a⁻¹)) none)
    (hUnit _ _ _ _ _ _ (by simp) (by simp [Permitted,admissible]))
  T j e := F none none none none (some e) (some j)

/-- Reinsert the zero convention of (4B.1). Every entry agrees with the
original table, including the three-red block with target rows and source columns. -/
theorem ofEntries_entry (hUnit : SingleEntriesNonzero F)
    (hZero : ∀ a b c t e j, ¬ Permitted a b c t e j → F a b c t e j = 0)
    (a b c t e j : Option G) : (ofEntries F hUnit).entry a b c t e j = F a b c t e j := by
  classical
  by_cases h : Permitted a b c t e j
  · unfold Permitted at h
    rw [entry,if_pos h]
    cases a <;> cases b <;> cases c <;> cases t <;> cases e <;> cases j <;>
      simp [admissible] at h
    all_goals
      simp [scalar, ofEntries]
    all_goals
      rcases h with ⟨_,_⟩ | _
      simp_all [mul_assoc]
  · have hz := hZero a b c t e j h
    unfold Permitted at h
    rw [entry, if_neg h,hz]

/-- A user may verify the categorical path equation with an ordinary
sum over all labels before packaging the eight coefficient types. -/
theorem ofEntries_componentPentagon [Fintype G] (hUnit : SingleEntriesNonzero F)
    (hZero : ∀ a b c t e j, ¬Permitted a b c t e j → F a b c t e j = 0)
    (pent : ∀ r s t w e f j l out,
      (∑ h, F s t w l h j * F r h w out f l * F r s t f e h) =
        F r s j out e l * F e t w out f j) :
    (ofEntries F hUnit).ComponentPentagon := by
  apply (componentPentagon_iff_sum _).mpr
  simpa only [ofEntries_entry F hUnit hZero] using pent

end
end TYSemigroups.VertexGauge.RawCoefficients
