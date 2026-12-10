import TYSemigroups.BlackStrandIdentity
import TYSemigroups.Examples.BraidingOutsideIdeal

/-! The proper-ideal datum of Example 8B.10, tested on the two-red
endomorphism obtained by inserting its outside label and absorbing it again. -/

namespace TYSemigroups.Examples.BraidingOutsideIdeal
open ComplexOrderTwo Diagram Diagram.Braiding Diagram.BlackStrand

local notation "H" => normalization sqrtTwo_sq
local notation "D" => globalRelations ideal bicharacter sqrtTwo⁻¹

/-- The external label (g,1) gives the nontrivial Fourier clock after
multiplication by the actual crossing weight −i. -/
theorem outside_spectator_clock :
    (-Complex.I) • spectator ideal bicharacter braiding outside =
      RedSites.u D bicharacter 0 0 g := by
  have expTwo : ∀ a : C₂, a*a=1 := by decide
  have eq : parametersOfDiagram ideal bicharacter H braiding = parameters :=
    (diagramBraidingEquiv ideal bicharacter H mul_comm expTwo).apply_symm_apply _
  have law := spectator_eq_clock ideal bicharacter H braiding outside
  rw [outside_retracts, eq] at law
  have val : (parameters.q g : ℂ) = -Complex.I := by
    simp only [parameters, q, if_neg g_ne_one]
    rfl
  simpa only [val] using law

/-- Before normalization the coefficient on the clock is +i. -/
theorem outside_spectator_eq :
    spectator ideal bicharacter braiding outside =
      Complex.I • RedSites.u D bicharacter 0 0 g := by
  rw [← outside_spectator_clock, smul_smul]
  simp

/-- The normalized outside coupon is different from the coupon attached
to the ambient monoid identity. The check takes place on the actual pair. -/
theorem outside_spectator_ne_unit_label :
    placedSpectator ideal bicharacter H braiding outside 0 0 ≠
      placedSpectator ideal bicharacter H braiding (1 : S) 0 0 := by
  intro h
  have eq := (placedSpectator_eq_iff ideal bicharacter H braiding outside (1 : S)).mp h
  rw [outside_retracts, ideal.retraction_one] at eq
  exact g_ne_one eq

/-- In this order-two example positive red crossings alone generate every
red endomorphism, on all boundaries of length at least two. -/
theorem red_crossings_generate (n : ℕ) :
    Algebra.adjoin ℂ (Set.range fun i : Fin (n+1) =>
      RedSites.place D n i (redCrossing ideal bicharacter braiding)) = ⊤ := by
  let C := Algebra.adjoin ℂ (Set.range fun i : Fin (n+1) =>
    RedSites.place D n i (redCrossing ideal bicharacter braiding))
  let b : ℂ := (parametersOfDiagram ideal bicharacter H braiding).β
  have hb : b ≠ 0 := (parametersOfDiagram ideal bicharacter H braiding).β.ne_zero
  have hd (a : C₂) : bicharacter.value g a = bicharacter.value a a := by
    rcases cases_eq a with rfl | rfl
    · simp [TYBicharacter.value]
    · rfl
  change C = ⊤
  apply top_unique
  rw [← RedSites.diagram_generates ideal bicharacter H n]
  apply Algebra.adjoin_le
  rintro _ ⟨⟨i,a⟩, rfl⟩
  change RedSites.u D bicharacter n i a ∈ C
  rcases cases_eq a with rfl | rfl
  · rw [RedSites.u_one]
    exact C.one_mem
  · have h : RedSites.place D n i (redCrossing ideal bicharacter braiding) ∈ C :=
      Algebra.subset_adjoin ⟨i, rfl⟩
    have hm : b^2 • RedSites.u D bicharacter n i g ∈ C := by
      rw [← placedRedCrossing_sq_eq_clock ideal bicharacter H braiding n i g hd]
      exact C.pow_mem h 2
    have hh := C.smul_mem hm (b^2)⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hb), one_smul] using hh

end TYSemigroups.Examples.BraidingOutsideIdeal
