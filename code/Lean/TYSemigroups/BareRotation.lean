import TYSemigroups.BareMonomial
import TYSemigroups.RotationDiagrams

/-! All admissible intermediates between three red strands, including the
case of a forbidden total output. The row and column conventions are inherited
from the fusion relations in the quotient. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}

local notation "D" => globalRelations I χ τ

private theorem rr_mem (o : Option S) :
    o ∈ outputs I none none ↔ ∃ a : A, some (I.incl a) = o := by
  classical
  simp [outputs, FusionRules.simple]

private theorem redLeft_range :
    Set.range (leftRow D none none none none) = Set.range (ThreeRedTrees.PL D) := by
  ext f
  constructor
  · rintro ⟨⟨⟨e,he⟩,ht⟩,rfl⟩
    obtain ⟨a,rfl⟩ := (rr_mem I e).mp he
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    refine ⟨⟨⟨some (I.incl a), (rr_mem I _).mpr ⟨a,rfl⟩⟩, ?_⟩, rfl⟩
    classical
    simp [outputs, FusionRules.simple]

private theorem redRight_range :
    Set.range (rightRow D none none none none) = Set.range (ThreeRedTrees.PR D) := by
  ext f
  constructor
  · rintro ⟨⟨⟨e,he⟩,ht⟩,rfl⟩
    obtain ⟨a,rfl⟩ := (rr_mem I e).mp he
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    refine ⟨⟨⟨some (I.incl a), (rr_mem I _).mpr ⟨a,rfl⟩⟩, ?_⟩, rfl⟩
    classical
    simp [outputs, FusionRules.simple]

theorem bareRed_span (hτ : (Fintype.card A : k) * τ^2 = 1) (t : Option S) :
    Submodule.span k (Set.range (leftRow D none none none t)) =
      Submodule.span k (Set.range (rightRow D none none none t)) := by
  classical
  cases t with
  | none =>
    rw [redLeft_range, redRight_range]
    exact context_red_span I χ τ Context.hole hτ
  | some s =>
    have noL (e : LeftChannel I none none none (some s)) : False := by
      obtain ⟨⟨e,he⟩,ht⟩ := e
      obtain ⟨a,rfl⟩ := (rr_mem I _).mp he
      simp [outputs, FusionRules.simple] at ht
    have noR (e : RightChannel I none none none (some s)) : False := by
      obtain ⟨⟨e,he⟩,ht⟩ := e
      obtain ⟨a,rfl⟩ := (rr_mem I _).mp he
      simp [outputs, FusionRules.simple] at ht
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨e,_⟩; exact (noL e).elim
    · rintro _ ⟨e,_⟩; exact (noR e).elim

/-- A rotation of three simple roots preserves the full space of fusion rows
for each prescribed output, including outputs with no admissible channels. -/
theorem bareRotation_span (hτ : (Fintype.card A : k) * τ^2 = 1) (x y z t : Option S) :
    Submodule.span k (Set.range (leftRow D x y z t)) =
      Submodule.span k (Set.range (rightRow D x y z t)) := by
  by_cases h : x = none ∧ y = none ∧ z = none
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact bareRed_span I χ hτ t
  · apply bareMonomial_span I χ τ x y z t
    cases x <;> cases y <;> cases z <;> simp_all

end TYSemigroups.Diagram
