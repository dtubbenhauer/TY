import TYSemigroups.SimpleComponents
import TYSemigroups.AssociatorFourier

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
variable (hτ : (Fintype.card A : k) * τ^2 = 1)

/-- All entries of the associator of §5A, with admissible ambient channels.
Only the coefficient labels pass through the group-ideal retraction. -/
theorem simpleAssociator_entry (x y z t : Option S) (l : LeftChannel I x y z t)
    (r : RightChannel I x y z t) :
    simpleAssociator I χ hτ x y z t (Finsupp.single l 1) r =
      ChannelKernels.forward χ τ (localLabel I x) (localLabel I y) (localLabel I z)
        (localLabel I t) (localLabel I l.val.val) (localLabel I r.val.val) := by
  classical
  by_cases h : x.isSome ∨ y.isSome ∨ z.isSome
  · exact simpleAssociator_black I χ hτ x y z t l r h
  have hz : x = none ∧ y = none ∧ z = none := by
    cases x <;> cases y <;> cases z <;> simp_all
  obtain ⟨rfl,rfl,rfl⟩ := hz
  rcases l with ⟨⟨a,ha⟩,ht⟩
  rcases r with ⟨⟨b,hb⟩,hr⟩
  simp [outputs, FusionRules.simple] at ha hb
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  have ht' : t = none := by simpa [outputs, FusionRules.simple] using ht
  subst t
  change simpleAssociator I χ hτ none none none none (Finsupp.single (redLeftChannel I a) 1)
    (redRightChannel I b) = _
  rw [simpleAssociator_fourier]
  simp [ChannelKernels.forward, VertexGauge.RawCoefficients.entry,
    VertexGauge.RawCoefficients.scalar, VertexGauge.RawCoefficients.admissible,
    VertexGauge.RawCoefficients.normalized, localLabel, I.retraction_incl]

end TYSemigroups.Diagram
