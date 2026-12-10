import TYSemigroups.BraidingGauge
import TYSemigroups.BraidingNormalForm
import TYSemigroups.BlackStrandFourier

/-! Square of a placed red crossing, read in the actual diagram algebra.
The characteristic label is constructed from the bicharacter over the
given field by Fourier orthogonality. -/

open CategoryTheory
namespace TYSemigroups.Diagram.Braiding

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D

/-- The actual positive crossing in the endomorphism algebra of two red strands. -/
noncomputable def redCrossing (c : (P).Braiding) : RedSites.B D 0 :=
  crossingAt I χ c none none

/-- The inverse of this unit is the negative component of the same braiding. -/
noncomputable def redCrossingUnit (c : (P).Braiding) : (RedSites.B D 0)ˣ where
  val := redCrossing I χ c
  inv := inverseCrossingAt I χ c none none
  val_inv := by
    let X := (Mat_.embedding (Object D)).obj ⟨Word.one none⟩
    let f := c.app X X
    have h := congrArg (fun g => g (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit)) f.inv_hom_id
    dsimp only at h
    rw [Mat_.comp_apply, Mat_.id_apply_self] at h
    change (∑ j : PUnit × PUnit, _) = _ at h
    rw [Fintype.sum_subsingleton _ (PUnit.unit,PUnit.unit)] at h
    exact h
  inv_val := crossing_inverse_cancel I χ c none none

variable [Fintype S] (H : (Fintype.card A : k) * τ^2 = 1)
    (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
local notation "p" => parametersOfDiagram I χ H c

/-- Reindex the categorical crossing expansion by the ideal group. -/
theorem redCrossing_eq_sum :
    redCrossing I χ c = ∑ a : A, (((p).β : k) / ((p).q a : k)) • RedSites.binary D a := by
  classical
  change crossingAt I χ c none none = _
  rw [crossing_normal_form I χ H c none none, ← (ThreeRedTrees.redChannels (I := I)).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  change (((p).β / (p).q (I.retraction (I.incl a)) : kˣ) : k) • RedSites.binary D a = _
  rw [I.retraction_incl, Units.val_div_eq_div_val]

/-- Projector expansion of the actual inverse component. -/
theorem redCrossingUnit_inv_eq_sum :
    (redCrossingUnit I χ c).inv =
      ∑ a : A, (((p).β : k) / ((p).q a : k))⁻¹ • RedSites.binary D a := by
  let f (a : A) : k := ((p).β : k) / ((p).q a : k)
  let g (a : A) : k := (f a)⁻¹
  have hg : redCrossing I χ c * BlackStrand.diagonal D g = 1 := by
    have hf : redCrossing I χ c = BlackStrand.diagonal D f := redCrossing_eq_sum I χ H c
    rw [hf, BlackStrand.diagonal_mul]
    have hone : (fun a => f a * g a) = fun _ : A => (1 : k) := by
      funext a
      exact mul_inv_cancel₀ (div_ne_zero (p).β.ne_zero ((p).q a).ne_zero)
    change BlackStrand.diagonal D (fun a => f a * g a) = 1
    rw [hone]
    exact BlackStrand.diagonal_one D
  change (redCrossingUnit I χ c).inv = BlackStrand.diagonal D g
  calc
    _ = (redCrossingUnit I χ c).inv * (redCrossing I χ c * BlackStrand.diagonal D g) := by
      rw [hg, mul_one]
    _ = _ := by
      rw [← mul_assoc, show (redCrossingUnit I χ c).inv * redCrossing I χ c = 1 from
        (redCrossingUnit I χ c).inv_val, one_mul]

/-- The square of the actual crossing is the diagonal bicharacter times β². -/
theorem redCrossing_sq :
    (redCrossing I χ c)^2 =
      ((p).β : k)^2 • ∑ a : A, χ.value a a • RedSites.binary D a := by
  let f (a : A) : k := ((p).β : k) / ((p).q a : k)
  have hf : redCrossing I χ c = BlackStrand.diagonal D f := redCrossing_eq_sum I χ H c
  have ha := exponent_two_of_braiding I χ H c
  have hsq (a : A) : f a * f a = ((p).β : k)^2 * χ.value a a := by
    have hq : ((p).q a : k)^2 = χ.value a a := by
      simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val ((p).toRefinement.q_sq ha a)
    change (((p).β : k) / ((p).q a : k)) * (((p).β : k) / ((p).q a : k)) = _
    rw [← pow_two, div_pow, hq, div_eq_mul_inv, TYBicharacter.value_self_inverse ha]
  rw [pow_two, hf, BlackStrand.diagonal_mul]
  change (∑ a : A, (f a * f a) • RedSites.binary D a) = _
  simp only [Finset.smul_sum, smul_smul, hsq]

/-- The positive red crossing, placed at any site on a positive power,
squares to a scalar multiple of the previously constructed Fourier clock. -/
theorem placedRedCrossing_sq_eq_clock (n : ℕ) (i : Fin (n+1)) (d : A)
    (hd : ∀ a : A, χ.value d a = χ.value a a) :
    (RedSites.place D n i (redCrossing I χ c))^2 = ((p).β : k)^2 • RedSites.u D χ n i d := by
  rw [← map_pow, redCrossing_sq I χ H c]
  simp only [map_smul, map_sum, RedSites.u, RedSites.e, hd]

end TYSemigroups.Diagram.Braiding

namespace TYSemigroups.TYBicharacter
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k] (χ : TYBicharacter A k)

/-- The diagonal of an exponent-two nondegenerate symmetric bicharacter
is represented by exactly one group label, over the original field. -/
theorem existsUnique_characteristicLabel (ha : ∀ a : A, a*a=1)
    (hN : (Fintype.card A : k) ≠ 0) :
    ∃! d : A, ∀ a : A, χ.value d a = χ.value a a := by
  classical
  let w (x b : A) := χ.value x b * χ.value b b
  have square (a b : A) : χ.value a b * χ.value a b = 1 := by
    rw [← χ.value_mul_left, ha, χ.value_one_left]
  have diag (a b : A) :
      χ.value (a*b) (a*b) = χ.value a a * χ.value b b := by
    rw [χ.value_mul_left, χ.value_mul_right, χ.value_mul_right, χ.value_symm b a]
    calc
      _ = (χ.value a a * χ.value b b) * (χ.value a b * χ.value a b) := by ac_rfl
      _ = _ := by rw [square, mul_one]
  have wm (x a b : A) : w x (a*b) = w x a * w x b := by
    dsimp only [w]
    rw [χ.value_mul_right, diag]
    ac_rfl
  have col (b : A) : ∑ x : A, χ.value x b =
      if b = 1 then (Fintype.card A : k) else 0 :=
    (Finset.sum_congr rfl fun x _ => χ.value_symm x b).trans (χ.character_sum b)
  have total : (∑ x : A, ∑ b : A, w x b) = (Fintype.card A : k) := by
    rw [Finset.sum_comm]
    simp only [w, ← Finset.sum_mul, col, ite_mul, zero_mul]
    simp
  have hex : ∃ d : A, ∑ b : A, w d b ≠ 0 := by
    by_contra! hz
    rw [Finset.sum_eq_zero (fun x _ => hz x)] at total
    exact hN total.symm
  obtain ⟨d, hd⟩ := hex
  have val (a : A) : χ.value d a = χ.value a a := by
    have shift := (Group.mulLeft_bijective a).sum_comp (w d)
    change (∑ b : A, w d (a*b)) = ∑ b : A, w d b at shift
    simp_rw [wm] at shift
    rw [← Finset.mul_sum] at shift
    have one : w d a = 1 := mul_right_cancel₀ hd (shift.trans (one_mul _).symm)
    calc
      _ = χ.value d a * (χ.value a a * χ.value a a) := by rw [square, mul_one]
      _ = _ := by rw [← mul_assoc, show χ.value d a * χ.value a a = 1 from one, one_mul]
  refine ⟨d, val, ?_⟩
  intro y hy
  by_contra h
  obtain ⟨a, hn⟩ := χ.nondegenerate (y * d⁻¹) (fun he => h (mul_inv_eq_one.mp he))
  apply hn
  apply Units.ext
  change χ.value (y*d⁻¹) a = 1
  rw [χ.value_mul_left, χ.value_inv_left, hy a, val a]
  exact mul_inv_cancel₀ (χ.pairing a a).ne_zero

end TYSemigroups.TYBicharacter

namespace TYSemigroups.Diagram.Braiding
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2=1)
local notation "D" => globalRelations I χ τ

/-- A single intrinsic label gives every crossing square of a braiding,
at all sites simultaneously, without adjoining a tensor unit or extending scalars. -/
theorem exists_characteristic_clock (c : (additiveSemigroupal D).Braiding) :
    ∃ d : A, (∀ a : A, χ.value d a = χ.value a a) ∧
      ∀ (n : ℕ) (i : Fin (n+1)), (RedSites.place D n i (redCrossing I χ c))^2 =
        ((parametersOfDiagram I χ H c).β : k)^2 • RedSites.u D χ n i d := by
  have hN : (Fintype.card A : k) ≠ 0 := by intro h; simp [h] at H
  obtain ⟨d, hd, _⟩ := χ.existsUnique_characteristicLabel (exponent_two_of_braiding I χ H c) hN
  exact ⟨d, hd, fun n i => placedRedCrossing_sq_eq_clock I χ H c n i d hd⟩

end TYSemigroups.Diagram.Braiding
