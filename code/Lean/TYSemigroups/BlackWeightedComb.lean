import TYSemigroups.BlackWeightedCategory
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # The explicit basis of the black presentation (Lemma 2D.3)
The normal-form diagram first merges the two leftmost remaining strands,
then splits the target comb in reverse order. -/
open CategoryTheory
namespace TYSemigroups.BlackPresentation.Weighted

variable {S : Type*} [Semigroup S]

def fuseWalk : (a : S) → (z : List S) → Walk ⟨a,z⟩ (Word.one (Word.prod ⟨a,z⟩))
  | _, [] => .nil _
  | a, b :: z => .cons (.down (.first a b z)) (fuseWalk (a*b) z)

def splitWalk : (a : S) → (z : List S) → Walk (Word.one (Word.prod ⟨a,z⟩)) ⟨a,z⟩
  | _, [] => .nil _
  | a, b :: z => (splitWalk (a*b) z).append (split (.first a b z))

def combWalk (U V : Word S) (h : U.prod = V.prod) : Walk U V :=
  ((fuseWalk U.head U.tail).append (Walk.transport (congrArg Word.one h))).append (splitWalk V.head V.tail)

variable {k : Type*} [Field k] (ω : S → S → S → kˣ)

@[simp] theorem fuseWalk_weight (a : S) (z : List S) : weight ω none (fuseWalk a z) = 1 := by
  induction z generalizing a with
  | nil => rfl
  | cons b z ih => simp [fuseWalk,weight,edgeWeight,mergeWeight,atSite,ih]

@[simp] theorem splitWalk_weight (a : S) (z : List S) : weight ω none (splitWalk a z) = 1 := by
  induction z generalizing a with
  | nil => rfl
  | cons b z ih => simp [splitWalk,mergeWeight,atSite,ih]

@[simp] theorem combWalk_weight (U V : Word S) (h : U.prod = V.prod) : weight ω none (combWalk U V h) = 1 := by
  simp [combWalk]

noncomputable section
variable (hω : BlackCocycle.IsCocycle ω)

def combScalar (U V : Word S) : Hom ω U V →ₗ[k] k :=
  (total k).comp (homEquivRoutes ω hω U V).toLinearMap

theorem combScalar_injective (U V : Word S) : Function.Injective (combScalar ω hω U V) :=
  (total_injective k).comp (homEquivRoutes ω hω U V).injective

@[simp] theorem combScalar_diagram {U V : Word S} (p : Walk U V) :
    combScalar ω hω U V (diagram ω p) = (weight ω none p).val := by
  change total k (homEquivRoutes ω hω U V (diagram ω p)) = _
  rw [homEquivRoutes_diagram,total_single]

theorem comb_normal_form {U V : Word S} (h : U.prod = V.prod) (f : Hom ω U V) :
    f = combScalar ω hω U V f • diagram ω (combWalk U V h) := by
  apply combScalar_injective ω hω U V
  simp

include hω in
theorem hom_zero_of_prod_ne {U V : Word S} (h : U.prod ≠ V.prod) (f : Hom ω U V) : f = 0 := by
  apply combScalar_injective ω hω U V
  rw [map_zero]
  exact total_eq_zero_of_ne k _ h

/-- Coordinates on a matching boundary. The inverse at one is the actual
fuse/split diagram rather than an arbitrary basis vector. -/
def combScalarEquiv (U V : Word S) (h : U.prod = V.prod) : Hom ω U V ≃ₗ[k] k :=
  LinearEquiv.ofBijective (combScalar ω hω U V) ⟨combScalar_injective ω hω U V, by
    intro x; exact ⟨x • diagram ω (combWalk U V h),by simp⟩⟩

@[simp] theorem combScalarEquiv_symm (U V : Word S) (h : U.prod = V.prod) (x : k) :
    (combScalarEquiv ω hω U V h).symm x = x • diagram ω (combWalk U V h) := by
  apply (combScalarEquiv ω hω U V h).injective
  rw [LinearEquiv.apply_symm_apply]
  change x = combScalar ω hω U V _
  simp

open scoped Classical in
include hω in
theorem comb_finrank (U V : Word S) :
    Module.finrank k (Hom ω U V) = if U.prod = V.prod then 1 else 0 := by
  classical
  split_ifs with h
  · rw [(combScalarEquiv ω hω U V h).finrank_eq,Module.finrank_self]
  · letI : Subsingleton (Hom ω U V) := ⟨fun f g =>
      (hom_zero_of_prod_ne ω hω h f).trans (hom_zero_of_prod_ne ω hω h g).symm⟩
    exact Module.finrank_zero_of_subsingleton

/-- The left fusion comb and its reflected splitting comb cancel as actual quotient morphisms. -/
def fuseIso (U : Object ω hω) : U ≅ ⟨Word.one U.word.prod,rfl⟩ where
  hom := diagram ω (fuseWalk U.word.head U.word.tail)
  inv := diagram ω (splitWalk U.word.head U.word.tail)
  hom_inv_id := by
    apply (evaluation ω hω).map_injective
    apply Subtype.ext
    rw [Functor.map_comp,(evaluation ω hω).map_id,BlackGraded.Line.scalar_comp,evaluation_diagram,evaluation_diagram]
    simp
  inv_hom_id := by
    apply (evaluation ω hω).map_injective
    apply Subtype.ext
    rw [Functor.map_comp,(evaluation ω hω).map_id,BlackGraded.Line.scalar_comp,evaluation_diagram,evaluation_diagram]
    simp

end
end TYSemigroups.BlackPresentation.Weighted
