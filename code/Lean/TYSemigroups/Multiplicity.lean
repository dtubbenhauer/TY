import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets

/-!
# Multiplicity equations

Equation (3C.3) says that every left and right translation of the finite
semigroup preserves a natural-valued weight, when weights in each fiber
are added. This file works directly with those sums.
-/

open scoped BigOperators

namespace TYSemigroups

universe u

variable {S : Type u} [Fintype S]

/-- Sum of the multiplicities over the fiber at `t`. -/
noncomputable def fiberMass (f : S → S) (n : S → ℕ) (t : S) : ℕ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => f x = t), n x

theorem fiberMass_pos_iff {f : S → S} {n : S → ℕ} {t : S} :
    0 < fiberMass f n t ↔ ∃ x, f x = t ∧ 0 < n x := by
  classical
  unfold fiberMass
  constructor
  · intro ht
    by_contra h
    have hzero : (∑ x ∈ Finset.univ.filter (fun x => f x = t), n x) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact Nat.eq_zero_of_not_pos (fun hpos => h ⟨x, (Finset.mem_filter.mp hx).2, hpos⟩)
    exact (Nat.ne_of_gt ht) hzero
  · rintro ⟨x, hx, hpos⟩
    have hxmem : x ∈ Finset.univ.filter (fun y => f y = t) := by simp [hx]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun y _ => Nat.zero_le (n y)) hxmem)

/-- A fiber with only one possibly nonzero summand carries that weight. -/
theorem fiberMass_eq_of_unique_positive {f : S → S} {n : S → ℕ} {t a : S}
    (ha : f a = t) (huniq : ∀ x, f x = t → 0 < n x → x = a) :
    fiberMass f n t = n a := by
  classical
  unfold fiberMass
  apply Finset.sum_eq_single a
  · intro x hx hxa
    exact Nat.eq_zero_of_not_pos (fun hp => hxa (huniq x (Finset.mem_filter.mp hx).2 hp))
  · simp [ha]

/-- The positive support, with no algebraic structure assumed. -/
abbrev PositiveSupport (n : S → ℕ) := {x : S // 0 < n x}

variable [Semigroup S]

/-- Equation (3C.3), for both bracketings involving two red factors. -/
structure MultiplicityEquations (n : S → ℕ) : Prop where
  left (s t : S) : n t = fiberMass (s * ·) n t
  right (s t : S) : n t = fiberMass (· * s) n t

namespace MultiplicityEquations

variable {n : S → ℕ} (h : MultiplicityEquations n)
include h

theorem left_pos (s : S) (a : PositiveSupport n) : 0 < n (s * a.val) := by
  rw [h.left s (s * a.val)]
  exact fiberMass_pos_iff.mpr ⟨a.val, rfl, a.property⟩

theorem right_pos (a : PositiveSupport n) (s : S) : 0 < n (a.val * s) := by
  rw [h.right s (a.val * s)]
  exact fiberMass_pos_iff.mpr ⟨a.val, rfl, a.property⟩

/-- Left translation by an ambient element, restricted to the support. -/
def leftMap (s : S) (a : PositiveSupport n) : PositiveSupport n :=
  ⟨s * a.val, h.left_pos s a⟩

/-- Right translation by an ambient element, restricted to the support. -/
def rightMap (s : S) (a : PositiveSupport n) : PositiveSupport n :=
  ⟨a.val * s, h.right_pos a s⟩

theorem leftMap_surjective (s : S) : Function.Surjective (h.leftMap s) := by
  intro t
  have ht : 0 < fiberMass (s * ·) n t.val := (h.left s t.val) ▸ t.property
  obtain ⟨x, hx, hp⟩ := fiberMass_pos_iff.mp ht
  exact ⟨⟨x, hp⟩, Subtype.ext hx⟩

theorem rightMap_surjective (s : S) : Function.Surjective (h.rightMap s) := by
  intro t
  have ht : 0 < fiberMass (· * s) n t.val := (h.right s t.val) ▸ t.property
  obtain ⟨x, hx, hp⟩ := fiberMass_pos_iff.mp ht
  exact ⟨⟨x, hp⟩, Subtype.ext hx⟩

theorem leftMap_bijective (s : S) : Function.Bijective (h.leftMap s) := by
  classical
  have hs := h.leftMap_surjective s
  exact ⟨(Finite.injective_iff_surjective).mpr hs, hs⟩

theorem rightMap_bijective (s : S) : Function.Bijective (h.rightMap s) := by
  classical
  have hs := h.rightMap_surjective s
  exact ⟨(Finite.injective_iff_surjective).mpr hs, hs⟩

theorem weight_left (s : S) (a : PositiveSupport n) : n (s * a.val) = n a.val := by
  rw [h.left s (s * a.val)]
  apply fiberMass_eq_of_unique_positive rfl
  intro x hx hp
  have heq : h.leftMap s ⟨x, hp⟩ = h.leftMap s a := Subtype.ext hx
  exact congrArg Subtype.val ((h.leftMap_bijective s).1 heq)

theorem weight_right (a : PositiveSupport n) (s : S) : n (a.val * s) = n a.val := by
  rw [h.right s (a.val * s)]
  apply fiberMass_eq_of_unique_positive rfl
  intro x hx hp
  have heq : h.rightMap s ⟨x, hp⟩ = h.rightMap s a := Subtype.ext hx
  exact congrArg Subtype.val ((h.rightMap_bijective s).1 heq)

/-- To compare `a` with `b`, solve `x * a = b` on the support and use
invariance under left translation by `x`. -/
theorem constant_on_support (a b : PositiveSupport n) : n a.val = n b.val := by
  obtain ⟨x, hx⟩ := h.rightMap_surjective a.val b
  have hprod : x.val * a.val = b.val := congrArg Subtype.val hx
  exact (h.weight_left x.val a).symm.trans (congrArg n hprod)

end MultiplicityEquations
end TYSemigroups
