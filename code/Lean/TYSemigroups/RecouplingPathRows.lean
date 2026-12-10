import TYSemigroups.RecouplingPathPentagon
import TYSemigroups.PentagonComponents

/-! The full sum over all possible intermediate simple labels in a categorical
pentagon agrees with (4B.2): one intermediate root for a black or mixed
product, and one term for every group label for a red square. -/
namespace TYSemigroups.VertexGauge.RawCoefficients
variable {G k : Type*} [Group G] [Field k] [Fintype G]

theorem sumMiddle_eq_sum (s t : Option G) (f : Option G → k)
    (vanish : ∀ h, ¬admissible s t h → f h = 0) :
    sumMiddle s t f = ∑ h, f h := by
  classical
  cases s with
  | none =>
    cases t with
    | none =>
      have h := vanish none (by simp [admissible])
      simp [sumMiddle, Fintype.sum_option,h]
    | some b =>
      have h (v : G) := vanish (some v) (by simp [admissible])
      simp [sumMiddle,Fintype.sum_option,h]
  | some a =>
    cases t with
    | none =>
      have h (v : G) := vanish (some v) (by simp [admissible])
      simp [sumMiddle,Fintype.sum_option,h]
    | some b =>
      have h := vanish none (by simp [admissible])
      rw [Fintype.sum_option,h,zero_add,Finset.sum_eq_single (a*b)]
      · rfl
      · intro i _ hi; exact vanish (some i) (by simpa [admissible] using Ne.symm hi)
      · simp

/-- The paper's masked middle-label sum is equivalent to the full finite
sum after inserting the zero convention into the entries. -/
theorem componentPentagon_iff_sum (R : RawCoefficients G k) :
    R.ComponentPentagon ↔ ∀ r s t w e f j l out,
      (∑ h : Option G, R.entry s t w l h j * R.entry r h w out f l *
        R.entry r s t f e h) = R.entry r s j out e l * R.entry e t w out f j := by
  have h (r s t w e f j l out : Option G) :=
    sumMiddle_eq_sum (k:=k) s t
      (fun h => R.entry s t w l h j * R.entry r h w out f l * R.entry r s t f e h)
      (fun h hn => by simp [entry,hn])
  simp only [ComponentPentagon,h]

end TYSemigroups.VertexGauge.RawCoefficients
