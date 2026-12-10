import TYSemigroups.BlackGaugeCohomology
import TYSemigroups.PivotalSigns
import TYSemigroups.AdjoinedUnit
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! # Degree-three cohomology for the two monoids of order two -/
namespace TYSemigroups.BlackCocycle.OrderTwo
variable {S H : Type*} [Monoid S] [CommGroup H]
open scoped Classical

noncomputable def table (g : S) (u : H) (a b c : S) : H :=
  if a = g ∧ b = g ∧ c = g then u else 1

theorem table_normalized {g : S} (hn : g ≠ 1) (u : H) : Normalized (table g u) := by
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;> simp [table, Ne.symm hn]

theorem eq_table {ω : S → S → S → H} (g : S) (all : ∀ a : S, a = 1 ∨ a = g)
    (h : Normalized ω) (a b c : S) : ω a b c = table g (ω g g g) a b c := by
  by_cases he : g = 1
  · subst g
    have h1 (x : S) : x=1 := (all x).elim id id
    simp [h1 a, h1 b, h1 c, table, h.1]
  · rcases all a with rfl|rfl <;> rcases all b with rfl|rfl <;> rcases all c with rfl|rfl <;>
      simp [table, Ne.symm he, h.1, h.2.1, h.2.2]

theorem table_isCocycle {g : S} (hn : g ≠ 1) (sq : g*g=1) (all : ∀ a : S, a = 1 ∨ a = g)
    {u : H} (hu : u^2 = 1) : IsCocycle (table g u) := by
  intro a b c d
  rcases all a with rfl|rfl <;> rcases all b with rfl|rfl <;> rcases all c with rfl|rfl <;>
    rcases all d with rfl|rfl <;> simp [table, sq, hn.symm, ← pow_two, hu]

private theorem normalizedRep (x : H3 S H) :
    ∃ w : Cocycle S H, classOf S H w = x ∧ Normalized w.val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (coboundaryHom S H).range x
  let z := unitGauge v.val
  let u : Cocycle S H := ⟨fun a b c => v.val a b c * coboundary z a b c, changeGauge v.property z⟩
  exact ⟨u, ((classOf_eq_iff v u).mpr ⟨z,fun _ _ _ => rfl⟩).symm, (normalize_at_unit v.property).2⟩

/-- The nontrivial triple of a cyclic order-two label parametrizes the
quotient by all 2-cochains. -/
noncomputable def cyclicH3 (g : S) (hn : g ≠ 1) (sq : g*g = 1) (all : ∀ a, a=1 ∨ a=g) :
    H3 S H ≃ {u : H // u^2=1} := by
  let tab (u : {u : H // u^2=1}) : Cocycle S H := ⟨table g u.val, table_isCocycle hn sq all u.property⟩
  apply Equiv.symm
  refine Equiv.ofBijective (fun u => classOf S H (tab u)) ⟨?_, ?_⟩
  · intro u v e
    obtain ⟨z,hz⟩ := (classOf_eq_iff (tab u) (tab v)).mp e
    obtain ⟨z', hu, hv⟩ := normalize_cochain (table_normalized hn u.val) (table_normalized hn v.val) z hz
    apply Subtype.ext
    have h := hv g g g
    simpa [table, coboundary, sq, hu] using h.symm
  · intro x
    obtain ⟨w, hw, h⟩ := normalizedRep x
    have hh := w.property g g g g
    have hu : (w.val g g g)^2 = 1 := by simpa [sq, h.1, h.2.1, h.2.2, pow_two] using hh
    refine ⟨⟨_,hu⟩, ?_⟩
    rw [← hw]
    apply congrArg (classOf S H)
    apply Subtype.ext
    funext a b c
    exact (eq_table g all h a b c).symm

theorem idempotentH3 {e : S} (sq : e*e=e) (all : ∀ a, a=1 ∨ a=e) : Subsingleton (H3 S H) := by
  have trivial (x : H3 S H) : x = 1 := by
    obtain ⟨w,hw,h⟩ := normalizedRep x
    have hh := w.property e e e e
    have he : w.val e e e = 1 := by
      rw [sq] at hh
      exact mul_left_cancel (show (w.val e e e * w.val e e e) * w.val e e e = _ * 1 by simpa using hh)
    have eq : w = 1 := by
      apply Subtype.ext
      funext a b c
      rw [eq_table e all h a b c, he]
      simp [table]
    rw [← hw, eq, map_one]
  exact ⟨fun a b => (trivial a).trans (trivial b).symm⟩

abbrev GroupTwo := Multiplicative (ZMod 2)
noncomputable def groupTwoH3 (k : Type*) [Field k] : H3 GroupTwo kˣ ≃ Pivotal.Sign k :=
  cyclicH3 (Multiplicative.ofAdd (1 : ZMod 2))
    (by decide) (by decide) (by intro a; change a.toAdd = 0 ∨ a.toAdd = 1; exact (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) a.toAdd)

theorem groupTwoH3_card (k : Type*) [Field k] :
    Nat.card (H3 GroupTwo kˣ) = if ringChar k = 2 then 1 else 2 :=
  (Nat.card_congr (groupTwoH3 k)).trans (Pivotal.card_sign k)

theorem idempotentTwoH3_card (H : Type*) [CommGroup H] : Nat.card (H3 (WithOne PUnit.{1}) H) = 1 := by
  letI := idempotentH3 (S := WithOne PUnit.{1}) (H := H) (e := ↑(1 : PUnit))
    (by rfl) (by intro a; cases a with | one => exact Or.inl rfl | coe x => cases x; exact Or.inr rfl)
  exact Nat.card_unique

end TYSemigroups.BlackCocycle.OrderTwo
