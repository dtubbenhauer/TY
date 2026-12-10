import TYSemigroups.BlackCocycleNormalization
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Degree-three cohomology of a semigroup with trivial multiplicative
coefficients. There is no assumption of an identity in the semigroup. -/

namespace TYSemigroups.BlackCocycle

variable (S H : Type*) [Semigroup S] [CommGroup H]

/-- The subgroup of 3-cocycles. -/
def cocycles : Subgroup (S → S → S → H) where
  carrier := {ω | IsCocycle ω}
  one_mem' := by intro _ _ _ _; simp
  mul_mem' := by
    intro ω η h j r s t u
    simpa only [Pi.mul_apply, mul_comm, mul_left_comm, mul_assoc] using
      congrArg₂ (· * ·) (h r s t u) (j r s t u)
  inv_mem' := inverse_pentagon

abbrev Cocycle := ↥(cocycles S H)

/-- The coboundary is a group homomorphism from vertex rescalings. -/
def coboundaryHom : (S → S → H) →* Cocycle S H where
  toFun z := ⟨coboundary z, coboundary_isCocycle z⟩
  map_one' := by ext r s t; simp [coboundary]
  map_mul' z w := by
    apply Subtype.ext
    funext r s t
    simp only [Pi.mul_apply, Subgroup.coe_mul, coboundary, div_eq_mul_inv, mul_inv_rev,
      mul_comm, mul_left_comm, mul_assoc]

abbrev H3 := (Cocycle S H) ⧸ (coboundaryHom S H).range

def classOf : Cocycle S H →* H3 S H := QuotientGroup.mk' _

variable {S H}

/-- Equality in H³ corresponds to the precise coboundary convention (2A.2). -/
theorem classOf_eq_iff (ω η : Cocycle S H) :
    classOf S H ω = classOf S H η ↔
      ∃ z : S → S → H, ∀ a b c, η.val a b c = ω.val a b c * coboundary z a b c := by
  change QuotientGroup.mk ω = QuotientGroup.mk η ↔ _
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨z, h⟩
    refine ⟨z, fun a b c => ?_⟩
    have h' := congrArg (fun f : Cocycle S H => f.val a b c) h
    change coboundary z a b c = (ω.val a b c)⁻¹ * η.val a b c at h'
    rw [h', ← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨z, hz⟩
    refine ⟨z, Subtype.ext ?_⟩
    funext a b c
    change coboundary z a b c = (ω.val a b c)⁻¹ * η.val a b c
    rw [hz, inv_mul_cancel_left]

def restrict {T : Type*} [Semigroup T] (f : S →ₙ* T) (η : Cocycle T H) : Cocycle S H :=
  ⟨fun a b c => η.val (f a) (f b) (f c), by
    intro a b c d
    simpa only [map_mul] using η.property (f a) (f b) (f c) (f d)⟩

end TYSemigroups.BlackCocycle
