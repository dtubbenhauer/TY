import TYSemigroups.BinarySpectrum
import TYSemigroups.PivotalMarkovTrace
import TYSemigroups.BalanceClassification

/-! Proposition 8F.1. Integer powers of the actual red crossing and their pivotal
closures. The returning strands close at the identity of the group ideal. -/
open CategoryTheory
namespace TYSemigroups.Diagram.BraidClosure
open Braiding BlackStrand RedPowerTrace RedSites

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Field k]
    [Fintype A] [Fintype S] (I : GroupIdeal A S) (χ : TYBicharacter A k)
    {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "D" => globalRelations I χ τ
variable (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
local notation "p" => parametersOfDiagram I χ H c

/-- The powers take place in the unit group of the actual two-red diagram algebra.
The inverse of its generator is the negative crossing of the same braiding. -/
noncomputable def braidPower (z : ℤ) : B D 0 := ↑((redCrossingUnit I χ c) ^ z)

theorem power_expansion (z : ℤ) :
    braidPower I χ c z =
      ∑ a : A, (((p).β : k) / ((p).q a : k)) ^ z • binary D a := by
  let h := diagonalAlgHom D
  let f (a : A) : k := ((p).β : k) / ((p).q a : k)
  have hpos : ((redCrossingUnit I χ c : (B D 0)ˣ) : B D 0) = h f :=
    redCrossing_eq_sum I χ H c
  have hneg : (((redCrossingUnit I χ c)⁻¹ : (B D 0)ˣ) : B D 0) = h (fun a => (f a)⁻¹) :=
    redCrossingUnit_inv_eq_sum I χ H c
  cases z with
  | ofNat n =>
      change (((redCrossingUnit I χ c)^n : (B D 0)ˣ) : B D 0) = _
      rw [Units.val_pow_eq_pow_val, hpos, ← map_pow]
      simp [h, diagonal, Pi.pow_apply, f]
  | negSucc n =>
      rw [braidPower, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hneg, ← map_pow]
      change (∑ a : A, (f a)⁻¹^(n+1) • binary D a) = _
      simp only [f, zpow_negSucc, inv_pow]

/-- The unnormalized scalar of the existing categorical trace. -/
noncomputable def value (ρ : Pivotal.Sign k) (z : ℤ) : k :=
  scalar I χ ρ _ (braidPower I χ c z)

/-- The local pivotal closure of the ambient coupon, as an actual map on the
ideal identity, for any pivotal structure. -/
theorem closure_eq_value (j : ErasedWord.LocalPivotalStructure χ H) (z : ℤ) :
    closureOfPivot I χ j 2 (by decide) (braidPower I χ c z) =
      value I χ c (ErasedWord.localPivotalEquiv χ H j) z •
        𝟙 (IdealRelabelling.closureBoundary I χ (τ := τ)) := by
  rw [closureOfPivot_eq, ambientClosure_eq_scalar]
  rfl

omit [Fintype S] in
theorem scalar_projector (ρ : Pivotal.Sign k) (a : A) :
    scalar I χ ρ (Word.redPower 2 (by decide)) (binary D a) = 1 := by
  rw [scalar_redRelabel I χ ρ 2 (by decide), redRelabel_binary]
  exact localScalar_binary χ ρ a

/-- Equation (8F.2), before splitting into the four residue classes. -/
theorem value_eq (ρ : Pivotal.Sign k) (z : ℤ) :
    value I χ c ρ z = ((p).β : k)^z * ∑ a : A, ((p).q a : k)^(-z) := by
  rw [value, power_expansion, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, scalar_projector, smul_eq_mul, mul_one, div_zpow, div_eq_mul_inv, zpow_neg]

private theorem mod_four_zpow (x : kˣ) (hx : x^4=1) (z : ℤ) :
    x^(-z) = x^(-(z % 4)) := by
  have hx' : x^(4 : ℤ) = 1 := hx
  have hz : -z = 4 * -(z / 4) + -(z % 4) := by omega
  rw [hz, zpow_add, zpow_mul, hx', one_zpow, one_mul]

/-- The four Gauss sums in (8F.2) for every integer, including negative writhe. -/
theorem value_mod_four (ρ : Pivotal.Sign k) (z : ℤ) :
    value I χ c ρ z = ((p).β : k)^z *
      (if z % 4 = 0 then (Fintype.card A : k)
       else if z % 4 = 1 then ∑ a : A, ((p).q a : k)⁻¹
       else if z % 4 = 2 then ∑ a : A, χ.value a a
       else (p).toRefinement.gauss) := by
  let ha := exponent_two_of_braiding I χ H c
  have period (a : A) : ((p).q a : k)^(-z) = ((p).q a : k)^(-(z%4)) := by
    simpa only [Units.val_zpow_eq_zpow_val] using congrArg Units.val
      (mod_four_zpow ((p).q a) ((p).toRefinement.q_pow_four ha a) z)
  rw [value_eq]
  simp_rw [period]
  congr 1
  split_ifs with h0 h1 h2
  · simp [h0]
  · simp [h1]
  · apply Finset.sum_congr rfl
    intro a _
    have hq : ((p).q a : k)^2 = χ.value a a :=
      congrArg Units.val ((p).toRefinement.q_sq ha a)
    simp only [h2, zpow_neg, zpow_ofNat, hq, TYBicharacter.value_self_inverse ha]
  · have h3 : z % 4 = 3 := by omega
    apply Finset.sum_congr rfl
    intro a _
    have hq := (p).toRefinement.q_pow_four ha a
    have eq : (-(3:ℤ)) = 1-4 := by decide
    have zq : (p).q a ^ (-(3:ℤ)) = (p).q a := by
      rw [eq, zpow_sub, zpow_one, show (p).q a^(4:ℤ)=1 from hq, inv_one, mul_one]
    simpa only [h3, Units.val_zpow_eq_zpow_val] using congrArg Units.val zq

/-- A single positive crossing closes to the red dimension times the twist. -/
theorem value_one (ρ : Pivotal.Sign k) :
    value I χ c ρ 1 = Pivotal.redDimension ρ τ * ((ρ.val : k) / ((p).β : k)) := by
  let P := parametersOfDiagram I χ H c
  have hG : (P.β : k)⁻¹ ^ 2 = τ * ∑ a, (P.q a : k)⁻¹ := by
    simpa only [reciprocalParameters, TYBicharacter.Refinement.gauss, Units.val_inv_eq_inv_val]
      using (reciprocalParameters χ P (exponent_two_of_braiding I χ H c) H).beta_sq
  have ht : τ ≠ 0 := by intro h; have := H; simp [h] at this
  have hτG : (∑ a, (P.q a : k)⁻¹) = (P.β : k)⁻¹ ^ 2 / τ := by
    apply (eq_div_iff ht).mpr
    rw [mul_comm, ← hG]
  rw [value_eq]
  change (P.β : k) ^ (1:ℤ) * (∑ a, (P.q a : k) ^ (-(1:ℤ))) = _
  rw [zpow_one]
  simp only [zpow_neg_one, hτG, Pivotal.redDimension]
  change _ = (ρ.val : k) * τ⁻¹ * ((ρ.val : k) / (P.β : k))
  field_simp
  linear_combination -((P.β : k)^2 * τ) * (Pivotal.val_sq ρ)

/-- Removing the single twist gives the value of the zero-framed unknot. -/
theorem unknot_zeroFramed (ρ : Pivotal.Sign k) :
    ((ρ.val : k) / ((p).β : k))⁻¹ * value I χ c ρ 1 = Pivotal.redDimension ρ τ := by
  rw [value_one, mul_left_comm, inv_mul_cancel₀ (div_ne_zero ρ.val.ne_zero (p).β.ne_zero), mul_one]

/-- Removing the three positive self-crossings in the blackboard framing
of the positive two-strand trefoil gives the value in Proposition 8F.1. -/
theorem trefoil_zeroFramed (ρ : Pivotal.Sign k) :
    ((ρ.val : k) / ((p).β : k))^(-(3:ℤ)) * value I χ c ρ 3 =
      Pivotal.redDimension ρ τ * ((p).β : k)^8 := by
  rw [value_mod_four]
  let P := parametersOfDiagram I χ H c
  have ht : τ ≠ 0 := by intro h; have := H; simp [h] at this
  have hg : P.toRefinement.gauss = (P.β : k)^2 / τ := by
    apply (eq_div_iff ht).mpr
    rw [mul_comm, ← P.beta_sq]
  rw [if_neg (by decide : ¬ (3:ℤ)%4=0), if_neg (by decide : ¬ (3:ℤ)%4=1),
    if_neg (by decide : ¬ (3:ℤ)%4=2), zpow_neg]
  simp only [zpow_ofNat]
  change (((ρ.val : k)/(P.β:k))^3)⁻¹ * ((P.β : k)^3 * P.toRefinement.gauss) =
    (ρ.val : k) * τ⁻¹ * (P.β : k)^8
  rw [hg]
  have hρ : (ρ.val : k)⁻¹ = (ρ.val : k) :=
    inv_eq_of_mul_eq_one_right (by simpa only [← sq] using Pivotal.val_sq ρ)
  rw [← inv_pow ((ρ.val : k)/(P.β:k)) 3, inv_div, div_eq_mul_inv, hρ, mul_pow, pow_succ (ρ.val : k) 2, Pivotal.val_sq]
  ring

theorem normalized_trefoil_eq (ρ : Pivotal.Sign k) :
    (((ρ.val : k) / ((p).β : k))^(-(3:ℤ)) * value I χ c ρ 3) /
      Pivotal.redDimension ρ τ = ((p).β : k)^8 := by
  have ht : τ ≠ 0 := by intro h; have := H; simp [h] at this
  have hd : Pivotal.redDimension ρ τ ≠ 0 := mul_ne_zero ρ.val.ne_zero (inv_ne_zero ht)
  rw [trefoil_zeroFramed, mul_div_cancel_left₀ _ hd]

/-- The two components of the four-crossing closure have zero self-framing. -/
theorem linking_two (ρ : Pivotal.Sign k) :
    value I χ c ρ 4 = (Fintype.card A : k) * ((p).β : k)^4 := by
  rw [value_mod_four]
  rw [if_pos (by decide : (4:ℤ)%4=0)]
  simpa only [zpow_ofNat] using mul_comm (((p).β : k)^(4:ℕ)) (Fintype.card A : k)

end TYSemigroups.Diagram.BraidClosure
