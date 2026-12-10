import TYSemigroups.Classification
import Mathlib.Algebra.Group.WithOne.Basic
import Mathlib.Data.Fintype.Option

/-!
# The adjoined-unit example

The label semigroup in Proposition 3C.9 is the old group with a *new*
identity. For the trivial group this recovers the idempotent monoid in
Examples 3B.1 and 3C.7. The calculations here concern the group ideal
and the multiplicities; they do not require an associator.
-/

namespace TYSemigroups.AdjoinedUnit

variable (A : Type*) [Group A]

/-- The old group sits inside `WithOne A` as a proper two-sided ideal. -/
def ideal : GroupIdeal A (WithOne A) where
  incl := WithOne.coeMulHom
  incl_injective _ _ h := WithOne.coe_inj.mp h
  left_closed s a := by
    induction s using WithOne.recOneCoe with
    | one => exact ⟨a, (one_mul _).symm⟩
    | coe b => exact ⟨b * a, rfl⟩
  right_closed a s := by
    induction s using WithOne.recOneCoe with
    | one => exact ⟨a, (mul_one _).symm⟩
    | coe b => exact ⟨a * b, rfl⟩

theorem localUnit_ne_one : (ideal A).localUnit ≠ 1 := WithOne.coe_ne_one

/-- The old and new identities have multiplicities d and 0, respectively. -/
theorem two_units (d : ℕ) :
    (ideal A).multiplicity d (ideal A).localUnit = d ∧
    (ideal A).multiplicity d 1 = 0 := by
  refine ⟨(ideal A).multiplicity_incl d 1, ?_⟩
  have h : (1 : WithOne A) ∉ Set.range (ideal A).incl := by
    rintro ⟨a, ha⟩
    exact WithOne.coe_ne_one ha
  simp [GroupIdeal.multiplicity, h]

/-- Enumerate the new unit together with the elements of the finite group. -/
scoped instance instFintypeWithOne [Fintype A] : Fintype (WithOne A) :=
  inferInstanceAs (Fintype (Option A))

variable [Fintype A]

theorem restrictedRule (d : ℕ) : MultiplicityEquations ((ideal A).multiplicity d) :=
  (ideal A).multiplicity_equations d

/-- Multiplying by an old label has no preimage at the new unit. In particular,
the unrestricted rule in Example 3B.1 fails its left multiplicity equation. -/
theorem fullRule_fails : ¬ MultiplicityEquations (fun _ : WithOne A => 1) := by
  intro eqs
  have hpos : 0 < fiberMass ((ideal A).incl 1 * ·) (fun _ => 1) (1 : WithOne A) :=
    (eqs.left ((ideal A).incl 1) 1) ▸ Nat.zero_lt_one
  obtain ⟨x, hx, _⟩ := fiberMass_pos_iff.mp hpos
  obtain ⟨b, hb⟩ := (ideal A).right_closed 1 x
  exact WithOne.coe_ne_one (hb.trans hx)

end TYSemigroups.AdjoinedUnit
