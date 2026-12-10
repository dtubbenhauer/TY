import Mathlib.Algebra.Group.Hom.Defs

/-!
# Retraction onto a group ideal

Section 3C of Cao and Tubbenhauer, *The Tambara–Yamagami calculus and finite
semigroups*. A group is represented by its injective multiplicative map into
the ambient semigroup. The proof works without finiteness, commutativity,
or an identity in the ambient semigroup.
-/

namespace TYSemigroups

universe u v

/-- An embedding of a group whose image is a two-sided ideal of a semigroup. -/
structure GroupIdeal (A : Type u) (S : Type v) [Group A] [Semigroup S] where
  incl : A →ₙ* S
  incl_injective : Function.Injective incl
  left_closed (s : S) (a : A) : ∃ b : A, incl b = s * incl a
  right_closed (a : A) (s : S) : ∃ b : A, incl b = incl a * s

namespace GroupIdeal

variable {A : Type u} {S : Type v} [Group A] [Semigroup S] (I : GroupIdeal A S)

/-- The identity of the ideal, viewed in the ambient semigroup. -/
def localUnit : S := I.incl 1

theorem localUnit_mul_incl (a : A) : I.localUnit * I.incl a = I.incl a := by
  change I.incl 1 * I.incl a = I.incl a
  rw [← I.incl.map_mul, one_mul]

theorem incl_mul_localUnit (a : A) : I.incl a * I.localUnit = I.incl a := by
  change I.incl a * I.incl 1 = I.incl a
  rw [← I.incl.map_mul, mul_one]

/-- The local identity commutes with every ambient element. -/
theorem mul_localUnit_comm (s : S) : s * I.localUnit = I.localUnit * s := by
  obtain ⟨a, ha⟩ := I.left_closed s 1
  obtain ⟨b, hb⟩ := I.right_closed 1 s
  change I.incl a = s * I.localUnit at ha
  change I.incl b = I.localUnit * s at hb
  calc
    s * I.localUnit = I.localUnit * (s * I.localUnit) := by
      rw [← ha, I.localUnit_mul_incl]
    _ = (I.localUnit * s) * I.localUnit := (mul_assoc _ _ _).symm
    _ = I.localUnit * s := by rw [← hb, I.incl_mul_localUnit]

private noncomputable def project (s : S) : A :=
  Classical.choose (I.left_closed s 1)

private theorem incl_project (s : S) : I.incl (I.project s) = s * I.localUnit :=
  Classical.choose_spec (I.left_closed s 1)

/-- The multiplicative retraction sending an ambient element to its product
with the local identity of the ideal. -/
noncomputable def retraction : S →ₙ* A where
  toFun := I.project
  map_mul' s t := by
    apply I.incl_injective
    calc
      I.incl (I.project (s * t)) = (s * t) * I.localUnit := I.incl_project _
      _ = s * I.incl (I.project t) := by rw [I.incl_project, mul_assoc]
      _ = (s * I.localUnit) * I.incl (I.project t) := by
        rw [mul_assoc, I.localUnit_mul_incl]
      _ = I.incl (I.project s * I.project t) := by
        rw [I.incl.map_mul, I.incl_project s]

theorem incl_retraction (s : S) : I.incl (I.retraction s) = s * I.localUnit :=
  I.incl_project s

/-- Restricting the retraction to the embedded group gives the identity. -/
theorem retraction_incl (a : A) : I.retraction (I.incl a) = a :=
  I.incl_injective ((I.incl_retraction _).trans (I.incl_mul_localUnit a))

/-- Action of an ambient black label on an ideal label, on the left. -/
theorem incl_retraction_mul (s : S) (a : A) :
    I.incl (I.retraction s * a) = s * I.incl a := by
  rw [I.incl.map_mul, I.incl_retraction, mul_assoc, I.localUnit_mul_incl]

/-- Action of an ambient black label on an ideal label, on the right. -/
theorem incl_mul_retraction (a : A) (s : S) :
    I.incl (a * I.retraction s) = I.incl a * s := by
  rw [I.incl.map_mul, I.incl_retraction, I.mul_localUnit_comm, ← mul_assoc,
    I.incl_mul_localUnit]

/-- When the ambient semigroup has a global unit, its image is the ideal's unit. -/
theorem retraction_one {M : Type*} [Monoid M] (J : GroupIdeal A M) :
    J.retraction 1 = 1 := by
  apply J.incl_injective
  rw [J.incl_retraction, one_mul]
  rfl

end GroupIdeal
end TYSemigroups
