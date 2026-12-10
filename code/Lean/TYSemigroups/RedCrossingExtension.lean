import TYSemigroups.BinarySpectrum

/-! Extending a given two-red coupon to a braiding of the whole additive
diagram category. The unit channel gives β and all other channels give q by
division. The extension test involves only the given field and semigroup. -/

namespace TYSemigroups.Diagram.Braiding

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)

local notation "D" => globalRelations I χ τ
local notation "P" => additiveSemigroupal D

/-- Check the two scalar equations on the proposed red–red eigenvalues.
Their values determine the candidate β and the candidate refinement. -/
def RedWeightConditions (χ : TYBicharacter A k) (τ : k) (r : A → kˣ) : Prop :=
  (∀ a b, r 1 / r (a*b) = (r 1 / r a) * (r 1 / r b) * χ.pairing a b) ∧
    (r 1 : k)^2 = τ * ∑ a, ((r 1 / r a : kˣ) : k)

/-- Recover the normalized parameters directly from the prescribed crossing. -/
def parametersOfRedWeights (r : A → kˣ) (hr : RedWeightConditions χ τ r) :
    χ.BraidingParameters τ where
  q a := r 1 / r a
  twist := hr.1
  β := r 1
  beta_sq := hr.2

private theorem redWeights_valid (p : χ.BraidingParameters τ) :
    RedWeightConditions χ τ (fun a => p.β / p.q a) := by
  have hq (a : A) : (p.β / p.q 1) / (p.β / p.q a) = p.q a := by
    rw [p.toRefinement.q_one, div_one, div_div_cancel]
  constructor
  · intro a b
    simpa only [hq] using p.twist a b
  · simpa only [p.toRefinement.q_one, div_one, div_div_cancel, TYBicharacter.Refinement.gauss] using p.beta_sq

/-- Build the braiding from the proposed channel eigenvalues. -/
noncomputable def braidingOfRedWeights (r : A → kˣ)
    (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1) (hr : RedWeightConditions χ τ r) :
    (P).Braiding :=
  (diagramBraidingEquiv I χ H hc ha).symm (parametersOfRedWeights χ r hr)

/-- Reconstructing the braiding realizes the prescribed diagram at red–red. -/
theorem braidingOfRedWeights_crossing (r : A → kˣ)
    (hc : ∀ s t : S, s*t=t*s) (ha : ∀ a : A, a*a=1) (hr : RedWeightConditions χ τ r) :
    redCrossing I χ (braidingOfRedWeights I χ H r hc ha hr) =
      BlackStrand.diagonal D (fun a => (r a : k)) := by
  let p := parametersOfRedWeights χ r hr
  have hp : parametersOfDiagram I χ H (braidingOfRedWeights I χ H r hc ha hr) = p :=
    (diagramBraidingEquiv I χ H hc ha).apply_symm_apply _
  rw [redCrossing_eq_sum I χ H, hp]
  apply Finset.sum_congr rfl
  intro a _
  change ((r 1 : k) / ((r 1 / r a : kˣ) : k)) • _ = (r a : k) • _
  rw [Units.val_div_eq_div_val]
  congr 1
  field_simp

include H in
/-- A prescribed unit on each red fusion channel extends uniquely to the
whole additive category exactly when the ambient semigroup is commutative,
the ideal has exponent dividing two, and the red channel equations hold. -/
theorem existsUnique_braiding_of_redWeights_iff (r : A → kˣ) :
    (∃! c : (P).Braiding, redCrossing I χ c =
      BlackStrand.diagonal D (fun a => (r a : k))) ↔
      (∀ s t : S, s*t=t*s) ∧ (∀ a : A, a*a=1) ∧ RedWeightConditions χ τ r := by
  constructor
  · rintro ⟨c, hc, _⟩
    let p := parametersOfDiagram I χ H c
    have eq := (redCrossing_eq_sum I χ H c).symm.trans hc
    have weights : (fun a => (p.β : k) / (p.q a : k)) = (fun a => (r a : k)) :=
      BlackStrand.diagonal_injective I χ H eq
    have units : (fun a => p.β / p.q a) = r := by
      funext a
      apply Units.ext
      exact (Units.val_div_eq_div_val _ _).trans (congrFun weights a)
    exact ⟨commutative_of_braiding I χ H c, exponent_two_of_braiding I χ H c,
      units ▸ redWeights_valid χ p⟩
  · rintro ⟨hc,ha,hr⟩
    have eq := braidingOfRedWeights_crossing I χ H r hc ha hr
    exact ⟨_, eq, fun c h => redCrossing_injective I χ H (h.trans eq.symm)⟩

/-- The scalar test accepts arbitrary channel values in the field. A zero
eigenvalue is excluded by the invertibility of the crossing. -/
def RedSpectrumConditions (χ : TYBicharacter A k) (τ : k) (v : A → k) : Prop :=
  (∀ a, v a ≠ 0) ∧
    (∀ a b, v 1 / v (a*b) = (v 1 / v a) * (v 1 / v b) * χ.value a b) ∧
    v 1 ^ 2 = τ * ∑ a, v 1 / v a

private theorem unit_spectrum_iff (r : A → kˣ) :
    RedSpectrumConditions χ τ (fun a => (r a : k)) ↔ RedWeightConditions χ τ r := by
  constructor
  · rintro ⟨_, ht, hb⟩
    constructor
    · intro a b
      apply Units.ext
      simpa only [Units.val_div_eq_div_val, Units.val_mul, TYBicharacter.value] using ht a b
    · simpa only [Units.val_div_eq_div_val] using hb
  · rintro ⟨ht,hb⟩
    refine ⟨fun a => (r a).ne_zero, ?_, ?_⟩
    · intro a b
      simpa only [Units.val_div_eq_div_val, Units.val_mul, TYBicharacter.value]
        using congrArg Units.val (ht a b)
    · simpa only [Units.val_div_eq_div_val] using hb

include H in
/-- Give field elements on the individual projectors, with no
invertibility or nonvanishing assumption on the proposed crossing. -/
theorem existsUnique_braiding_of_spectrum_iff (v : A → k) :
    (∃! c : (P).Braiding, redCrossing I χ c = BlackStrand.diagonal D v) ↔
      (∀ s t : S, s*t=t*s) ∧ (∀ a : A, a*a=1) ∧ RedSpectrumConditions χ τ v := by
  constructor
  · rintro ⟨c,hc,_⟩
    let p := parametersOfDiagram I χ H c
    let r : A → kˣ := fun a => p.β / p.q a
    have eq : (fun a => (r a : k)) = v := by
      apply BlackStrand.diagonal_injective I χ H
      simpa only [r, Units.val_div_eq_div_val, BlackStrand.diagonal]
        using (redCrossing_eq_sum I χ H c).symm.trans hc
    exact ⟨commutative_of_braiding I χ H c, exponent_two_of_braiding I χ H c,
      eq ▸ (unit_spectrum_iff χ r).mpr (redWeights_valid χ p)⟩
  · rintro ⟨hc,ha,hv⟩
    let r : A → kˣ := fun a => Units.mk0 (v a) (hv.1 a)
    have hr : RedWeightConditions χ τ r := (unit_spectrum_iff χ r).mp hv
    exact (existsUnique_braiding_of_redWeights_iff I χ H r).mpr ⟨hc,ha,hr⟩

/-- Intrinsic test on a two-red diagram in the presented quotient. Its
channel coordinates are the scalars obtained by multiplying by the actual
fusion projectors. -/
def AdmissibleRedCoupon (z : RedSites.B D 0) : Prop :=
  (∀ s t : S, s*t=t*s) ∧ (∀ a : A, a*a=1) ∧
    RedSpectrumConditions χ τ (BlackStrand.binarySpectrum I χ H z)

/-- Decide mathematically when an arbitrary diagram on two reds extends to
a braiding. Construction and uniqueness hold over the original field. -/
theorem existsUnique_braiding_of_redCoupon_iff (z : RedSites.B D 0) :
    (∃! c : (P).Braiding, redCrossing I χ c = z) ↔ AdmissibleRedCoupon I χ H z := by
  simpa only [BlackStrand.diagonal_binarySpectrum, AdmissibleRedCoupon] using
    existsUnique_braiding_of_spectrum_iff I χ H (BlackStrand.binarySpectrum I χ H z)

/-- Classify all additive diagram braidings by their single red–red component,
with no commutativity, exponent, or existence witnesses required of the caller. -/
noncomputable def diagramBraidingEquivAdmissibleRed :
    (P).Braiding ≃ {z : RedSites.B D 0 // AdmissibleRedCoupon I χ H z} := by
  let f (c : (P).Braiding) : {z : RedSites.B D 0 // AdmissibleRedCoupon I χ H z} :=
    ⟨redCrossing I χ c, (existsUnique_braiding_of_redCoupon_iff I χ H _).mp
      ⟨c, rfl, fun _ h => redCrossing_injective I χ H h⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro c c' h
    exact redCrossing_injective I χ H (congrArg Subtype.val h)
  · intro z
    obtain ⟨c, hc, _⟩ := (existsUnique_braiding_of_redCoupon_iff I χ H z.val).mpr z.property
    exact ⟨c, Subtype.ext hc⟩

@[simp] theorem diagramBraidingEquivAdmissibleRed_apply (c : (P).Braiding) :
    (diagramBraidingEquivAdmissibleRed I χ H c).val = redCrossing I χ c := rfl

/-- Extending an admissible diagram returns exactly that diagram on two reds. -/
@[simp] theorem diagramBraidingEquivAdmissibleRed_symm_crossing
    (z : {z : RedSites.B D 0 // AdmissibleRedCoupon I χ H z}) :
    redCrossing I χ ((diagramBraidingEquivAdmissibleRed I χ H).symm z) = z.val :=
  congrArg Subtype.val ((diagramBraidingEquivAdmissibleRed I χ H).apply_symm_apply z)

include H in
/-- A single named channel killed by the proposed coupon rules out every
ambient braiding with that red component. -/
theorem no_braiding_of_zero_channel (z : RedSites.B D 0) (a : A)
    (hz : z * RedSites.binary D a = 0) : ¬ ∃ c : (P).Braiding, redCrossing I χ c = z := by
  rintro ⟨c,rfl⟩
  have e := (BlackStrand.spectrum_eq_iff I χ H (redCrossing I χ c) a 0).mpr (by simpa using hz)
  rw [BlackStrand.binarySpectrum_redCrossing] at e
  exact (div_ne_zero (parametersOfDiagram I χ H c).β.ne_zero
    ((parametersOfDiagram I χ H c).q a).ne_zero) e

end TYSemigroups.Diagram.Braiding
