import TYSemigroups.PentagonFromRows

/-!
# Inverse changes of channel and the spectator pentagon

Coefficients are extended by zero to all labels. This permits ordinary
matrix multiplication even when the possible left and right channels are
different. The two products of recoupling kernels are identities on the
corresponding admissible summands, including on a triple of red inputs.
-/

namespace TYSemigroups.ChannelKernels

open VertexGauge.RawCoefficients
open scoped BigOperators

variable {A k : Type*} [CommGroup A] [Field k] (χ : TYBicharacter A k) (τ : k)

/-- `forward x y z o e f` is the entry at row `f`, column `e`. -/
noncomputable def forward (x y z o e f : Option A) : k :=
  (normalized (fun a b => χ.pairing a b) (fun a b => χ.pairing a b)
    (χ.fourier τ)).entry x y z o e f

/-- `backward x y z o e f` is the inverse entry at row `e`, column `f`.
The inverse Fourier matrix has symmetric entries. -/
noncomputable def backward (x y z o e f : Option A) : k :=
  (normalized (fun a b => (χ.pairing a b)⁻¹) (fun a b => (χ.pairing a b)⁻¹)
    (χ.inverseFourier τ)).entry x y z o e f

variable [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
private theorem inverse_symm (a b : A) : χ.inverseFourier τ a b = χ.inverseFourier τ b a := by
  simp only [TYBicharacter.inverseFourier, χ.value_symm a b]

/-- The two recouplings at fixed left channels cancel on the left summand. -/
theorem backward_forward (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
    (x y z o e e' : Option A) (he : admissible x y e ∧ admissible e z o)
    (he' : admissible x y e' ∧ admissible e' z o) :
    ∑ f, backward χ τ x y z o e f * forward χ τ x y z o e' f =
      if e = e' then 1 else 0 := by
  classical
  obtain ⟨h₁,h₂⟩ := he
  obtain ⟨h₃,h₄⟩ := he'
  cases x <;> cases y <;> cases z <;>
    simp only [admissible] at h₁ h₃ <;>
    (first | subst e | obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₁) <;>
    (first | subst e' | obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₃) <;>
    simp only [admissible] at h₂ <;>
    (first | subst o | obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₂) <;>
    simp [admissible, mul_assoc] at h₄ <;>
    simp [backward, forward, entry, normalized, scalar, admissible, mul_assoc] at *

  · rename_i a b
    have hh := congrFun (congrFun (χ.inverseFourier_mul_fourier hτ) a) b
    simp only [Matrix.mul_apply, Matrix.one_apply] at hh
    simpa only [inverse_symm χ τ a] using hh
  · simp [h₄]
  · rename_i a t
    rw [Finset.sum_eq_single (a⁻¹ * t)]
    · simp
    · intro b _ hn
      have bad : a * b ≠ t := fun h => hn (eq_inv_mul_iff_mul_eq.mpr h)
      simp [bad]
    · simp
  · rename_i a b c
    rw [Finset.sum_eq_single (b * c)]
    · simp
    · intro v _ hn
      simp [hn, Ne.symm hn]
    · simp

/-- The two recouplings cancel on each admissible right channel. -/
theorem forward_backward (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
    (x y z o f f' : Option A) (hf : admissible y z f ∧ admissible x f o)
    (hf' : admissible y z f' ∧ admissible x f' o) :
    ∑ e, forward χ τ x y z o e f * backward χ τ x y z o e f' =
      if f = f' then 1 else 0 := by
  classical
  obtain ⟨h₁,h₂⟩ := hf
  obtain ⟨h₃,h₄⟩ := hf'
  cases x <;> cases y <;> cases z <;>
    simp only [admissible] at h₁ h₃ <;>
    (first | subst f | obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₁) <;>
    (first | subst f' | obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₃) <;>
    simp only [admissible] at h₂ <;>
    (first | subst o | obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp h₂) <;>
    simp [admissible, mul_assoc] at h₄ <;>
    simp [backward, forward, entry, normalized, scalar, admissible, mul_assoc] at *

  · rename_i a b
    have hh := congrFun (congrFun (χ.fourier_mul_inverseFourier hτ) a) b
    simp only [Matrix.mul_apply, Matrix.one_apply] at hh
    simpa only [inverse_symm χ τ b] using hh
  · rename_i a t
    rw [Finset.sum_eq_single (t * a⁻¹)]
    · simp
    · intro b _ hn
      have bad : b * a ≠ t := fun h => hn (eq_mul_inv_iff_mul_eq.mpr h)
      simp [bad]
    · simp
  · simp [h₄]
  · rename_i a b c
    rw [Finset.sum_eq_single (a * b)]
    · simp [mul_assoc]
    · intro v _ hn
      simp [Ne.symm hn]
    · simp

omit [Fintype A] [DecidableEq A] in
/-- The inverse bicharacter is a TY datum with the same normalization. -/
def dualPairing : TYBicharacter A k where
  pairing := χ.pairing⁻¹
  symmetric a b := congrArg Inv.inv (χ.symmetric a b)
  nondegenerate a ha := by
    obtain ⟨b,hb⟩ := χ.nondegenerate a ha
    refine ⟨b, ?_⟩
    change (χ.pairing a b)⁻¹ ≠ 1
    simpa using hb

omit [Fintype A] [DecidableEq A] in
theorem dual_fourier : (dualPairing χ).fourier τ = χ.inverseFourier τ := by
  ext b a
  rw [TYBicharacter.fourier_apply, TYBicharacter.inverseFourier]
  change τ * (↑((χ.pairing a b)⁻¹) : k)⁻¹ = τ * χ.value b a
  rw [Units.val_inv_eq_inv_val, inv_inv, χ.value_symm b a]
  rfl

omit [DecidableEq A] in
/-- Zero extension replaces the sum over permitted middle labels by the
uniform sum over all local labels. -/
theorem sumMiddle_eq_univ (s t : Option A) (v : Option A → k)
    (hv : ∀ a, ¬ admissible s t a → v a = 0) :
    sumMiddle s t v = ∑ a, v a := by
  classical
  cases s with
  | none =>
    cases t with
    | none =>
      have h0 : v none = 0 := hv none (by simp [admissible])
      simp [sumMiddle, Fintype.sum_option, h0]
    | some t =>
      have hz (a : A) : v (some a) = 0 := hv _ (by simp [admissible])
      simp [sumMiddle, Fintype.sum_option, hz]
  | some s =>
    cases t with
    | none =>
      have hz (a : A) : v (some a) = 0 := hv _ (by simp [admissible])
      simp [sumMiddle, Fintype.sum_option, hz]
    | some t =>
      symm
      apply Finset.sum_eq_single (some (s*t))
      · intro a _ ha
        exact hv _ (by simpa [admissible, eq_comm] using ha)
      · simp

omit [DecidableEq A] in
private theorem full_component (R : VertexGauge.RawCoefficients A k) (p : R.ComponentPentagon)
    (r s t w e f b l o : Option A) :
    ∑ h, R.entry s t w l h b * R.entry r h w o f l * R.entry r s t f e h =
      R.entry r s b o e l * R.entry e t w o f b := by
  rw [← p r s t w e f b l o]
  symm
  apply sumMiddle_eq_univ
  intro h bad
  simp [entry, bad]

/-- The component pentagon for splitting, summed over all labels; used with
the fourth input as a spectator. -/
theorem forward_pentagon (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
    (r s t w e f b l o : Option A) :
    ∑ h, forward χ τ s t w l h b * forward χ τ r h w o f l * forward χ τ r s t f e h =
      forward χ τ r s b o e l * forward χ τ e t w o f b :=
  full_component _ ((fourier_componentPentagon_iff χ τ).2 hτ) _ _ _ _ _ _ _ _ _

/-- The inverse kernels satisfy the contraction for the reverse route through
the same four input labels; the inverse TY Fourier matrix is the Fourier
matrix of the inverse bicharacter. -/
theorem backward_pentagon (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
    (r s t w e f b l o : Option A) :
    ∑ h, backward χ τ s t w l h b * backward χ τ r h w o f l * backward χ τ r s t f e h =
      backward χ τ r s b o e l * backward χ τ e t w o f b := by
  simpa only [backward, forward, dual_fourier] using
    forward_pentagon (dualPairing χ) τ hτ r s t w e f b l o

end TYSemigroups.ChannelKernels
