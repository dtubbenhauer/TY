import TYSemigroups.GlobalRecoupling
import TYSemigroups.PentagonComponents

/-! The retraction identifies the possible binary outputs of every fixed ambient
input pair with precisely the possible local outputs, including multiplicities. -/

namespace TYSemigroups.Diagram

open VertexGauge.RawCoefficients

variable {A S : Type*} [Group A] [Semigroup S] [Fintype A] (I : GroupIdeal A S)

/-- Project the black part of a label and retain the red label. -/
noncomputable abbrev localLabel (x : Option S) : Option A := x.map I.retraction

/-- The map to local outputs is bijective even though different black
ambient labels can have the same image under the retraction. -/
noncomputable def outputEquiv (x y : Option S) :
    (outputs I x y) ≃ {a // admissible (localLabel I x) (localLabel I y) a} := by
  classical
  have mem (o : outputs I x y) : admissible (localLabel I x) (localLabel I y) (localLabel I o.val) := by
    obtain ⟨o,ho⟩ := o
    cases x <;> cases y <;> simp [outputs, FusionRules.simple] at ho
    · obtain ⟨a,rfl⟩ := ho
      simp [admissible, localLabel]
    all_goals subst o; simp [admissible, localLabel, map_mul]
  refine Equiv.ofBijective (fun o => ⟨localLabel I o.val, mem o⟩) ⟨?_, ?_⟩
  · rintro ⟨a,ha⟩ ⟨b,hb⟩ h
    have hab := congrArg Subtype.val h
    cases x <;> cases y <;> simp [outputs, FusionRules.simple] at ha hb
    · obtain ⟨a',rfl⟩ := ha
      obtain ⟨b',rfl⟩ := hb
      have hlocal : a' = b' := by simpa [localLabel, I.retraction_incl] using hab
      subst b'
      rfl
    all_goals exact Subtype.ext (ha.trans hb.symm)
  · rintro ⟨a,ha⟩
    cases x <;> cases y <;> simp [admissible, localLabel] at ha
    · obtain ⟨b,rfl⟩ := Option.isSome_iff_exists.mp ha
      refine ⟨⟨some (I.incl b), by simp [outputs, FusionRules.simple]⟩, ?_⟩
      exact Subtype.ext (by simp [localLabel, I.retraction_incl])
    · subst a
      exact ⟨⟨none, by simp [outputs, FusionRules.simple]⟩, rfl⟩
    · subst a
      exact ⟨⟨none, by simp [outputs, FusionRules.simple]⟩, rfl⟩
    · rename_i s t
      subst a
      exact ⟨⟨some (s*t), by simp [outputs, FusionRules.simple]⟩, Subtype.ext (by simp [localLabel, map_mul])⟩

@[simp] theorem outputEquiv_apply (x y : Option S) (t : outputs I x y) :
    ((outputEquiv I x y) t).val = localLabel I t.val := rfl

/-- A presentation word acts on paths as the ordered list of projected edges. -/
noncomputable def localWord (U : Word S) : List (Option A) :=
  localLabel I U.head :: U.tail.map (localLabel I)

omit [Fintype A] in
@[simp] theorem localWord_one (x : Option S) :
    localWord I (Word.one x) = [localLabel I x] := rfl

omit [Fintype A] in
@[simp] theorem localWord_append (U V : Word S) :
    localWord I (U.append V) = localWord I U ++ localWord I V := by
  simp [localWord, Word.append]

end TYSemigroups.Diagram
