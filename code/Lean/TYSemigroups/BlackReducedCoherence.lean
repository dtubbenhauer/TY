import TYSemigroups.BlackUnitErasure
import TYSemigroups.BlackEvaluationJoin
import TYSemigroups.BlackCocycleNormalization

/-! The original cocycle and the evaluation of every unit-erasure walk in all
possible contexts. In particular removing the global unit never introduces a
scalar in either splitting or fusion. -/
namespace TYSemigroups.BlackPresentation.Reduced
open Weighted
variable {S H : Type*} [Monoid S] [CommGroup H]
variable (ω : S → S → S → H) (hn : BlackCocycle.Normalized ω)
include hn

theorem Reduction.forward_weight {u v : Word S} (h : Reduction u v) (x : Option S) :
    weight ω x h.forward = 1 := by
  induction h generalizing x with
  | same e => simp [Reduction.forward]
  | left a z => cases x <;> simp [Reduction.forward, mergeWeight, atSite, hn.2.1]
  | right a z => cases x <;> simp [Reduction.forward, mergeWeight, atSite, hn.2.2]
  | under a h ih => simp [Reduction.forward, ih]
  | thenDo h h' ih ih' => simp [Reduction.forward,ih,ih']

theorem Reduction.backward_weight {u v : Word S} (h : Reduction u v) (x : Option S) :
    weight ω x h.backward = 1 := by
  induction h generalizing x with
  | same e => simp [Reduction.backward]
  | left a z => cases x <;> simp [Reduction.backward, mergeWeight, atSite, hn.2.1]
  | right a z => cases x <;> simp [Reduction.backward, mergeWeight, atSite, hn.2.2]
  | under a h ih => simp [Reduction.backward, ih]
  | thenDo h h' ih ih' => simp [Reduction.backward,ih,ih']

theorem one_join (u : Word S) : Weighted.join ω 1 u = 1 := by
  rcases u with ⟨a,as⟩
  change combWeight ω (some 1) a as = 1
  induction as generalizing a with
  | nil => rfl
  | cons b bs ih => simp [combWeight, atSite, hn.1, ih]

theorem join_rep_erase (hω : BlackCocycle.IsCocycle ω) (a : S) (u : Word S) :
    Weighted.join ω a (rep (erase u)) = Weighted.join ω a u := by
  let h := eraseVertices u
  have eq := walk_change ω hω h.forward (some a)
  rw [Reduction.forward_weight ω hn, Reduction.forward_weight ω hn, one_mul, one_mul] at eq
  exact eq

omit hn in
theorem rep_erase_prod (u : Word S) : (rep (erase u)).prod = u.prod :=
  (eraseVertices u).forward.prod_eq.symm

omit hn in
theorem rep_concat_prod (u v : Boundary S) : (rep (u++v)).prod = (rep u).prod*(rep v).prod := by
  have eq := rep_erase_prod ((rep u).join (rep v))
  rw [erase_join, erase_rep, erase_rep] at eq
  refine eq.trans ?_
  change ((rep u).tail ++ (rep v).head :: (rep v).tail).foldl (· * ·) (rep u).head = _
  rw [List.foldl_append]
  exact Word.prod_pre (rep u).prod (rep v)

/-- The original tensor-comparison square continues to hold across the empty
boundary and erased global labels. -/
theorem concat_coherence (hω : BlackCocycle.IsCocycle ω) (p : S) (u v : Boundary S) :
    Weighted.join ω p (rep (u++v)) * Weighted.join ω (rep u).prod (rep v) =
      ω p (rep u).prod (rep v).prod * Weighted.join ω p (rep u) * Weighted.join ω (p*(rep u).prod) (rep v) := by
  have eq := join_rep_erase ω hn hω p ((rep u).join (rep v))
  simp only [erase_join, erase_rep] at eq
  rw [eq]
  exact join_coherence ω hω p (rep u) (rep v)

end TYSemigroups.BlackPresentation.Reduced
