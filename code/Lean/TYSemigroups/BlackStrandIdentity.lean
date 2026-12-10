import TYSemigroups.BlackStrandCrossing
import TYSemigroups.BlackStrandFourier
import TYSemigroups.RedCrossingSquare

/-! Insert a black strand at a reversible mixed splitting, cross the reds,
absorb the strand and compare with the reference crossing. Endomorphism
multiplication acts on the rightmost diagram first. -/

namespace TYSemigroups.Diagram.BlackStrand

open RedSites Braiding

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D

omit [Fintype S] in
/-- Splitting off a black strand permutes the diagonal components of an
arbitrary two-red operator with specified channel eigenvalues. -/
theorem transport_diagonal (s : S) (f : A → k) :
    transport I χ τ s (diagonal D f) =
      diagonal D (fun t => f (t * (I.retraction s)⁻¹)) := by
  classical
  let x := I.retraction s
  change transport I χ τ s (∑ a : A, f a • binary D a) =
    ∑ t : A, f (t*x⁻¹) • binary D t
  simp only [map_sum, map_smul, transport_binary I χ τ]
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using
    (Group.mulRight_bijective x).sum_comp (fun t : A => f (t*x⁻¹) • binary D t)

/-- The reference inverse is the negative crossing of the given categorical
braiding. The black strand is introduced and removed by the mixed vertices
of `transport`. No dual of the black label is required. -/
noncomputable def spectator (c : (P).Braiding) (s : S) : B D 0 :=
  transport I χ τ s (redCrossing I χ c) * (redCrossingUnit I χ c).inv

/-- The normalized insertion of a black strand equals the Fourier clock of its
retraction in the presented two-red endomorphism algebra. -/
theorem spectator_eq_clock (c : (P).Braiding) (s : S) :
    ((parametersOfDiagram I χ H c).q (I.retraction s) : k) • spectator I χ c s =
      u D χ 0 0 (I.retraction s) := by
  let p := parametersOfDiagram I χ H c
  let x := I.retraction s
  have ha := exponent_two_of_braiding I χ H c
  have hx : x⁻¹ = x := inv_eq_of_mul_eq_one_right (ha x)
  have hpos : redCrossing I χ c = diagonal D (fun a => (p.β : k) / (p.q a : k)) :=
    redCrossing_eq_sum I χ H c
  have hneg : (redCrossingUnit I χ c).inv =
      diagonal D (fun a => ((p.β : k) / (p.q a : k))⁻¹) := by
    exact redCrossingUnit_inv_eq_sum I χ H c
  change (p.q x : k) • (transport I χ τ s (redCrossing I χ c) *
    (redCrossingUnit I χ c).inv) = u D χ 0 0 x
  rw [hpos, hneg, transport_diagonal I χ (τ := τ), diagonal_mul, diagonal_smul, ← diagonal_clock]
  apply congrArg (diagonal D)
  funext t
  change (p.q x : k) * (((p.β : k) / (p.q (t * x⁻¹) : k)) *
    ((p.β : k) / (p.q t : k))⁻¹) = χ.value x t
  rw [hx]
  simpa only [div_eq_mul_inv] using red_ratio p ha x t

/-- Place the normalized black-strand diagram at a site. For the first or
last pair the placement uses only existing positive-word tensor operations. -/
noncomputable def placedSpectator (c : (P).Braiding) (s : S) (d : ℕ) (i : Fin (d+1)) :
    B D d :=
  place D d i (((parametersOfDiagram I χ H c).q (I.retraction s) : k) • spectator I χ c s)

theorem placedSpectator_eq_clock (c : (P).Braiding) (s : S) (d : ℕ) (i : Fin (d+1)) :
    placedSpectator I χ H c s d i = u D χ d i (I.retraction s) := by
  rw [placedSpectator, spectator_eq_clock I χ H, ← u_place]

/-- At the first pair the normalized coupons distinguish exactly the fibres
of the group-ideal retraction, even for two labels outside the ideal. -/
theorem placedSpectator_eq_iff (c : (P).Braiding) (s t : S) :
    placedSpectator I χ H c s 0 0 = placedSpectator I χ H c t 0 0 ↔
      I.retraction s = I.retraction t := by
  rw [placedSpectator_eq_clock, placedSpectator_eq_clock]
  exact (binary_clock_injective I χ H).eq_iff

end TYSemigroups.Diagram.BlackStrand
