import TYSemigroups.ChannelUnit
import TYSemigroups.ChannelKernels
import TYSemigroups.RotationChannels
import TYSemigroups.PathOutputs

/-! The associator at a middle global unit has precisely one intermediate on
each side for every admissible output. Its coefficient is one. -/

namespace TYSemigroups.Diagram

open VertexGauge.RawCoefficients

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Field k]
  (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)

private theorem local_adm {x y t : Option S} (h : t ∈ outputs I x y) :
    admissible (localLabel I x) (localLabel I y) (localLabel I t) :=
  ((outputEquiv I x y) ⟨t,h⟩).property

/-- The (forward or inverse) normalized §5A kernel on a middle global unit.
This includes the red-unit-red case: its diagonal factor is χ(1,a)=1. -/
theorem recoupling_global_middle (x z t : Option S)
    (l : LeftChannel I x (some 1) z t) (r : RightChannel I x (some 1) z t) :
    ChannelKernels.forward χ τ (localLabel I x) (localLabel I (some 1))
      (localLabel I z) (localLabel I t) (localLabel I l.1.1) (localLabel I r.1.1) = 1 ∧
    ChannelKernels.backward χ τ (localLabel I x) (localLabel I (some 1))
      (localLabel I z) (localLabel I t) (localLabel I l.1.1) (localLabel I r.1.1) = 1 := by
  classical
  obtain ⟨⟨e,he⟩,het⟩ := l
  obtain ⟨⟨f,hf⟩,hft⟩ := r
  obtain rfl := (outputs_global_right I x e).mp he
  obtain rfl := (outputs_global_left I z f).mp hf
  have ha := local_adm I he
  have hb := local_adm I hf
  have hc := local_adm I het
  simp only [ChannelKernels.forward, ChannelKernels.backward, entry, ha, hb, hc,
    and_self, if_true]
  cases e <;> cases f <;> cases t <;>
    simp_all [localLabel, scalar, normalized, outputs, FusionRules.simple, I.retraction_one]

end TYSemigroups.Diagram
