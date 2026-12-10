import TYSemigroups.SimpleAssociatorEntries

/-! The four-input component equality with the middle channel summed at
its original ambient degree. The retraction need not be injective on S. -/
namespace TYSemigroups.Diagram
open VertexGauge.RawCoefficients

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
variable (hτ : (Fintype.card A : k) * τ^2 = 1)

noncomputable abbrev ambientF (x y z t e f : Option S) : k :=
  ChannelKernels.forward χ τ (localLabel I x) (localLabel I y) (localLabel I z)
    (localLabel I t) (localLabel I e) (localLabel I f)

include hτ in
/-- The pentagon with the actual admissible ambient fusion outputs, once the
four exterior inputs and endpoint channels have been fixed. -/
theorem ambientF_pentagon (x y z w e f b l o : Option S) :
    ∑ h : outputs I y z, ambientF I χ (τ := τ) y z w l h b *
        ambientF I χ (τ := τ) x h w o f l * ambientF I χ (τ := τ) x y z f e h =
      ambientF I χ (τ := τ) x y b o e l * ambientF I χ (τ := τ) e z w o f b := by
  classical
  let L := localLabel I
  let v (h : Option A) := ChannelKernels.forward χ τ (L y) (L z) (L w) (L l) h (L b) *
    ChannelKernels.forward χ τ (L x) h (L w) (L o) (L f) (L l) *
    ChannelKernels.forward χ τ (L x) (L y) (L z) (L f) (L e) h
  have hz (h : Option A) (bad : ¬ admissible (L y) (L z) h) : v h = 0 := by
    simp [v, ChannelKernels.forward, entry, bad]
  change (∑ h : outputs I y z, v (L h)) = _
  calc
    _ = ∑ h : {a // admissible (L y) (L z) a}, v h :=
      (outputEquiv I y z).sum_comp (fun h => v h.val)
    _ = ∑ h, v h := by
      have zero : (∑ a : {a // ¬ admissible (L y) (L z) a}, v a) = 0 :=
        Finset.sum_eq_zero (fun a _ => hz a a.property)
      simpa only [zero, add_zero] using
        Fintype.sum_subtype_add_sum_subtype (fun a => admissible (L y) (L z) a) v
    _ = _ := ChannelKernels.forward_pentagon χ τ hτ _ _ _ _ _ _ _ _ _

/-- Composition of coordinate changes between labelled splitting trees depends
only on the two endpoint bracketings. -/
theorem splitting_change_trans {T₀ T₁ T₂ : FreeMagma (Option S)}
    (h : fusionWord T₀ = fusionWord T₁) (j : fusionWord T₁ = fusionWord T₂)
    (t : Option S) (v : FusionProjection I T₀ t →₀ k) :
    FusionProjection.changeSplittingCoordinates I χ hτ j t
      (FusionProjection.changeSplittingCoordinates I χ hτ h t v) =
    FusionProjection.changeSplittingCoordinates I χ hτ (h.trans j) t v := by
  apply (linearIndependent_iff_injective_finsuppLinearCombination.mp
    (FusionProjection.inclusions_linearIndependent I χ hτ T₂ t))
  change realizeSplits I χ (τ := τ) T₂ t _ = realizeSplits I χ T₂ t _
  rw [realizeSplits_change, realizeSplits_change, realizeSplits_change]
  exact cast_trans h j _
where
  cast_trans {U V W : Word S} (a : U = V) (b : V = W) (p : GlobalHom I χ τ (.one t) U) :
      castQ rfl b (castQ rfl a p) = castQ rfl (a.trans b) p := by cases a; cases b; rfl

end TYSemigroups.Diagram
