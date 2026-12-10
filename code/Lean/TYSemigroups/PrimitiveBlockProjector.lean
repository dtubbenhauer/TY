import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Algebra.Pi

/-! A single identity block in a product of full matrix algebras. -/

namespace TYSemigroups.Diagram.RedCells

/-- A nonzero central idempotent with no proper nonzero central sub-idempotent.
For central idempotents, the condition `q*z=q` is inclusion of their summands. -/
structure IsPrimitiveCentralIdempotent {B : Type*} [Ring B] (z : B) : Prop where
  ne_zero : z ≠ 0
  idempotent : z * z = z
  central : ∀ b, Commute z b
  minimal : ∀ q : B, q*q = q → (∀ b, Commute q b) → q*z = q → q = 0 ∨ q = z

variable {k T : Type*} [Field k] (J : T → Type*) [∀ t, Fintype (J t)]
open scoped Classical

private theorem scalar_of_central (q : (t : T) → Matrix (J t) (J t) k)
    (hc : ∀ b : (t : T) → Matrix (J t) (J t) k, Commute q b) (t : T) :
    ∃ c : k, Matrix.scalar (J t) c = q t := by
  classical
  apply Matrix.mem_range_scalar_iff_commute_stdBasisMatrix'.mpr
  intro i j
  have h := congrFun (hc (Pi.single t (Matrix.stdBasisMatrix i j 1))).symm.eq t
  simpa only [Pi.mul_apply, Pi.single_eq_same] using h

/-- Primitivity is also valid in the presence of empty blocks, provided the chosen
block occurs. -/
theorem single_identity_primitive [DecidableEq T] (t : T) [Nonempty (J t)] :
    IsPrimitiveCentralIdempotent (Pi.single t 1 : ((t : T) → Matrix (J t) (J t) k)) := by
  classical
  let z : ((t : T) → Matrix (J t) (J t) k) := Pi.single t 1
  change IsPrimitiveCentralIdempotent z
  constructor
  · intro h
    have h' := congrFun h t
    simp [z] at h'
  · funext s
    by_cases h : s = t
    · subst s; simp [z]
    · simp [z, Pi.single_eq_of_ne h]
  · intro b
    change z * b = b * z
    funext s
    by_cases h : s = t
    · subst s; simp [z]
    · simp [z, Pi.single_eq_of_ne h]
  · intro q hid hc hle
    have other (s : T) (h : s ≠ t) : q s = 0 := by
      simpa [z, Pi.single_eq_of_ne h] using (congrFun hle s).symm
    obtain ⟨c,hc'⟩ := scalar_of_central J q hc t
    have hc2 : c*c = c := by
      have hh := congrFun hid t
      change q t * q t = q t at hh
      rw [← hc', ← map_mul] at hh
      obtain ⟨i⟩ := ‹Nonempty (J t)›
      simpa [Matrix.scalar_apply] using congrFun (congrFun hh i) i
    have hc01 : c = 0 ∨ c = 1 := by
      rcases mul_eq_zero.mp (show c*(c-1) = 0 by rw [mul_sub,hc2,mul_one,sub_self]) with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hc01 with h | h
    · left
      funext s
      by_cases hs : s = t
      · subst s; simpa [h] using hc'.symm
      · exact other s hs
    · right
      funext s
      by_cases hs : s = t
      · subst s; simpa [z,h] using hc'.symm
      · simp [z, Pi.single_eq_of_ne hs, other s hs]

theorem IsPrimitiveCentralIdempotent.of_equiv {B C : Type*} [Ring B] [Ring C]
    (e : B ≃+* C) {z : B} (h : IsPrimitiveCentralIdempotent (e z)) :
    IsPrimitiveCentralIdempotent z := by
  refine ⟨fun hz => h.ne_zero (by rw [hz,map_zero]), e.injective (by simpa using h.idempotent), ?_, ?_⟩
  · intro b
    exact e.injective (by simpa using (h.central (e b)).eq)
  · intro q hq hc hle
    have hqc (b : C) : Commute (e q) b := by
      obtain ⟨a,rfl⟩ := e.surjective b
      exact (hc a).map e
    rcases h.minimal (e q) (by rw [← map_mul,hq]) hqc (by rw [← map_mul,hle]) with hz | hz
    · exact Or.inl (e.injective (by simpa using hz))
    · exact Or.inr (e.injective hz)

end TYSemigroups.Diagram.RedCells
