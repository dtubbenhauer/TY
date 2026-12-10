import TYSemigroups.RotationChannels
import TYSemigroups.PathOutputs
import TYSemigroups.ChannelKernels

/-! Components of the forward associator on triples containing a black strand.
The defining fusion relations read in the opposite direction. -/

namespace TYSemigroups.Diagram

open VertexGauge.RawCoefficients ChannelKernels

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)
local notation "D" => globalRelations I χ τ

private theorem unitForward {x y z t} (l : LeftChannel I x y z t) (r : RightChannel I x y z t)
    (rel : Recoupling I χ τ (atom k (leftFusion I x y z _ t l.val.property l.property))
      (atom k (rightFusion I x y z _ t r.val.property r.property))) :
    rightRow D x y z t r = leftRow D x y z t l := (recoupling_eq I χ τ rel).symm

private theorem characterForward {x y z t} (l : LeftChannel I x y z t) (r : RightChannel I x y z t)
    (a b : A) (rel : Recoupling I χ τ (atom k (leftFusion I x y z _ t l.val.property l.property))
      ((χ.value a b)⁻¹ • atom k (rightFusion I x y z _ t r.val.property r.property))) :
    rightRow D x y z t r = χ.value a b • leftRow D x y z t l := by
  have H := recoupling_eq I χ τ rel
  change (relationSpace D _ _).mkQ _ = (relationSpace D _ _).mkQ _ at H
  rw [map_smul] at H
  change leftRow D x y z t l = (χ.value a b)⁻¹ • rightRow D x y z t r at H
  have hn : χ.value a b ≠ 0 := Units.ne_zero _
  rw [H, smul_smul, mul_inv_cancel₀ hn, one_smul]

private theorem outerRight (s : S) (a : A) {e f t : Option S}
    {he ht hf hu} (hl : e = some (I.incl (a * (I.retraction s)⁻¹)))
    (hr : f = none) (ho : t = some (I.incl a)) :
    rightRow D none none (some s) t ⟨⟨f,hf⟩,hu⟩ =
      leftRow D none none (some s) t ⟨⟨e,he⟩,ht⟩ := by
  subst e f t
  exact unitForward I χ τ _ _ (.mmb s a)

private theorem outerLeft (s : S) (a : A) {e f t : Option S}
    {he ht hf hu} (hl : e = none) (hr : f = some (I.incl ((I.retraction s)⁻¹ * a)))
    (ho : t = some (I.incl a)) :
    rightRow D (some s) none none t ⟨⟨f,hf⟩,hu⟩ =
      leftRow D (some s) none none t ⟨⟨e,he⟩,ht⟩ := by
  subst e f t
  exact unitForward I χ τ _ _ (.bmm s a)

/-- Row f, column e of the forward change, with the original ambient labels
in the diagram morphisms and their local labels in the scalar. -/
theorem rightRow_eq_forward_smul (x y z t : Option S) (l : LeftChannel I x y z t)
    (r : RightChannel I x y z t) (h : x.isSome ∨ y.isSome ∨ z.isSome) :
    rightRow D x y z t r = forward χ τ (localLabel I x) (localLabel I y) (localLabel I z)
      (localLabel I t) (localLabel I l.val.val) (localLabel I r.val.val) • leftRow D x y z t l := by
  classical
  obtain ⟨⟨e,he⟩,ht⟩ := l
  obtain ⟨⟨f,hf⟩,hu⟩ := r
  cases x <;> cases y <;> cases z
  all_goals simp [outputs, FusionRules.simple] at he ht hf hu h
  all_goals first | subst e | obtain ⟨a,rfl⟩ := he
  all_goals first | subst f | obtain ⟨b,rfl⟩ := hf
  all_goals simp [FusionRules.simple] at ht hu
  all_goals first | subst t | obtain ⟨c,rfl⟩ := ht
  all_goals simp only [Subtype.coe_mk, localLabel, Option.map, map_mul, I.retraction_incl,
    forward, entry, admissible, normalized, scalar]
  all_goals try simp only [and_self, true_and, and_true, if_true, Option.some.injEq,
    mul_assoc, one_smul, Option.isSome_some, Option.isSome_none, forall_true_left]
  all_goals try simp only [Units.val_one, one_smul]
  · rename_i s _
    apply outerRight I χ τ s (a * I.retraction s) (hr := rfl)
    · simp
    · exact congrArg some (I.incl_mul_retraction a s).symm
  · exact characterForward I χ τ _ _ _ _ (.mbm _ _)
  · exact unitForward I χ τ _ _ (.mbb _ _)
  · rename_i s _
    apply outerLeft I χ τ s (I.retraction s * b) (hl := rfl)
    · simp
    · exact congrArg some (I.incl_retraction_mul s b).symm
  · exact characterForward I χ τ _ _ _ _ (.bmb _ _)
  · exact unitForward I χ τ _ _ (.bbm _ _)
  · exact unitForward I χ τ _ _ (.bbb _ _ _)

end TYSemigroups.Diagram
