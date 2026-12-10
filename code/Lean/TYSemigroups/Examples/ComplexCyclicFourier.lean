import TYSemigroups.Examples.ComplexCyclicData
import TYSemigroups.SimpleAssociatorEntries
import TYSemigroups.WholeGroupIdeal
import TYSemigroups.ThreeRedSplitting
import Mathlib.Data.Matrix.Notation

/-! The matrices in Examples 4E.5–6 are entries of the three-red associator
and its inverse. Rows of the forward matrix are right intermediates, columns
are left intermediates. Explicit fusion and splitting rows use opposite signs. -/
namespace TYSemigroups.Examples.ComplexCyclic
noncomputable section
open Diagram Diagram.ThreeRedTrees

variable {A : Type*} [CommGroup A] [Fintype A]

/-- Coordinates of the *actual* forward associator on the red simple block. -/
def forward (χ : TYBicharacter A ℂ) {τ : ℂ} (h : (Fintype.card A : ℂ)*τ^2 = 1) :
    Matrix A A ℂ := fun b a =>
  simpleAssociator (GroupIdeal.whole A) χ h none none none none
    (Finsupp.single (redLeftChannel _ a) 1) (redRightChannel _ b)

/-- Coordinates of its inverse; rows are now left intermediates. -/
def backward (χ : TYBicharacter A ℂ) {τ : ℂ} (h : (Fintype.card A : ℂ)*τ^2 = 1) :
    Matrix A A ℂ := fun a b =>
  (simpleAssociator (GroupIdeal.whole A) χ h none none none none).symm
    (Finsupp.single (redRightChannel _ b) 1) (redLeftChannel _ a)

theorem forward_eq (χ : TYBicharacter A ℂ) {τ : ℂ} (h : (Fintype.card A : ℂ)*τ^2 = 1) :
    forward χ h = χ.fourier τ := by
  ext b a
  exact simpleAssociator_fourier _ χ h a b

theorem backward_eq (χ : TYBicharacter A ℂ) {τ : ℂ} (h : (Fintype.card A : ℂ)*τ^2 = 1) :
    backward χ h = χ.inverseFourier τ := by
  ext a b
  exact simpleAssociator_inverseFourier _ χ h a b

/-- The Fin indices 0,1,2 (respectively 0,1,2,3) denote the corresponding
generator powers, including the unit at index zero. -/
def order₃ : Fin 3 ≃ C₃ := Equiv.refl _
def order₄ : Fin 4 ≃ C₄ := Equiv.refl _
theorem order₃_power (i : Fin 3) : order₃ i = g₃ ^ i.val := by fin_cases i <;> decide
theorem order₄_power (i : Fin 4) : order₄ i = g₄ ^ i.val := by fin_cases i <;> decide

private theorem ζ_four : ζ^4 = ζ := by simp [pow_succ ζ 3, ζ_cube]
private theorem ζ_sq_inv : (ζ^2)⁻¹ = ζ := by rw [← ζ_inv, inv_inv]

theorem C3_forward (ν : ℂ) (hν : ν^2=1) :
    (forward χ₃ (norm₃ ν hν)).submatrix order₃ order₃ =
      τ₃ ν • !![1,1,1; 1,ζ^2,ζ; 1,ζ,ζ^2] := by
  ext i j
  rw [forward_eq]
  simp only [Matrix.submatrix_apply, TYBicharacter.fourier_apply, order₃_power, χ₃_powers,
    Matrix.smul_apply, smul_eq_mul]
  congr 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.of_apply, Matrix.cons_val, ζ_inv, ζ_four, ζ_sq_inv]

theorem C3_backward (ν : ℂ) (hν : ν^2=1) :
    (backward χ₃ (norm₃ ν hν)).submatrix order₃ order₃ =
      τ₃ ν • !![1,1,1; 1,ζ,ζ^2; 1,ζ^2,ζ] := by
  ext i j
  rw [backward_eq]
  simp only [Matrix.submatrix_apply, TYBicharacter.inverseFourier, order₃_power, χ₃_powers,
    Matrix.smul_apply, smul_eq_mul]
  congr 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.of_apply, Matrix.cons_val, ζ_four]

theorem C4_forward (ν : ℂ) (hν : ν^2=1) :
    (forward χ₄ (norm₄ ν hν)).submatrix order₄ order₄ =
      τ₄ ν • !![1,1,1,1; 1,-Complex.I,-1,Complex.I; 1,-1,1,-1; 1,Complex.I,-1,-Complex.I] := by
  ext i j
  rw [forward_eq]
  simp only [Matrix.submatrix_apply, TYBicharacter.fourier_apply, order₄_power, χ₄_powers,
    Matrix.smul_apply, smul_eq_mul]
  congr 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.of_apply, Matrix.cons_val, Complex.I_pow_eq_pow_mod 6, Complex.I_pow_eq_pow_mod 9, Complex.inv_I]

theorem C4_backward (ν : ℂ) (hν : ν^2=1) :
    (backward χ₄ (norm₄ ν hν)).submatrix order₄ order₄ =
      τ₄ ν • !![1,1,1,1; 1,Complex.I,-1,-Complex.I; 1,-1,1,-1; 1,-Complex.I,-1,Complex.I] := by
  ext i j
  rw [backward_eq]
  simp only [Matrix.submatrix_apply, TYBicharacter.inverseFourier, order₄_power, χ₄_powers,
    Matrix.smul_apply, smul_eq_mul]
  congr 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.of_apply, Matrix.cons_val, Complex.I_pow_eq_pow_mod 6, Complex.I_pow_eq_pow_mod 9]

theorem C3_square (ν : ℂ) (hν : ν^2=1) :
    ((forward χ₃ (norm₃ ν hν))^2).submatrix order₃ order₃ =
      !![1,0,0; 0,0,1; 0,1,0] := by
  rw [forward_eq, χ₃.fourier_sq (norm₃ ν hν)]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem C4_square (ν : ℂ) (hν : ν^2=1) :
    ((forward χ₄ (norm₄ ν hν))^2).submatrix order₄ order₄ =
      !![1,0,0,0; 0,0,0,1; 0,0,1,0; 0,1,0,0] := by
  rw [forward_eq, χ₄.fourier_sq (norm₄ ν hν)]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem forward_fourth [DecidableEq A] (χ : TYBicharacter A ℂ) {τ : ℂ}
    (h : (Fintype.card A : ℂ)*τ^2 = 1) : (forward χ h)^4 = 1 := by
  rw [forward_eq, χ.fourier_pow_four h]

local notation "J" => GroupIdeal.whole C₃
local notation "D" => globalRelations J χ₃
local notation "g" => g₃

private theorem sum_three {M : Type*} [AddCommMonoid M] (f : C₃ → M) :
    ∑ a, f a = f 1 + f g + f (g^2) := by
  have h : (Finset.univ : Finset C₃) = {1,g,g^2} := by decide
  rw [h, Finset.sum_insert (by decide : (1:C₃) ∉ ({g,g^2} : Finset C₃)),
    Finset.sum_insert (by decide : g ∉ ({g^2} : Finset C₃)), Finset.sum_singleton]
  ac_rfl

/-- The two opposite three-red changes of tree in Example 4E.5 as equalities
in the quotient of diagrams. The common scalar is factored out. -/
theorem C3_tree_changes (ν : ℂ) (hν : ν^2=1) :
    PL (D (τ₃ ν)) g = τ₃ ν • (PR (D (τ₃ ν)) 1 + ζ • PR (D (τ₃ ν)) g +
      ζ^2 • PR (D (τ₃ ν)) (g^2)) ∧
    IL (D (τ₃ ν)) g = τ₃ ν • (IR (D (τ₃ ν)) 1 + ζ^2 • IR (D (τ₃ ν)) g +
      ζ • IR (D (τ₃ ν)) (g^2)) := by
  have h₀ : χ₃.value g 1 = 1 := by rw [χ₃.value_symm, χ₃.value_one_left]
  have h₂ : χ₃.value g (g^2) = ζ^2 := by simpa using χ₃_powers 1 2
  constructor
  · rw [change_left_fusion J χ₃, sum_three]
    simp only [TYBicharacter.inverseFourier, h₀, mul_one, χ₃_generator, h₂,
      smul_add, smul_smul]
  · rw [change_left_splitting J χ₃ (norm₃ ν hν), sum_three]
    simp only [TYBicharacter.fourier_apply, h₀, inv_one, mul_one, χ₃_generator, h₂,
      ζ_sq_inv, ζ_inv, smul_add, smul_smul]

theorem C3_bubbles (ν : ℂ) :
    compQ (D (τ₃ ν)) (IL _ g) (PL _ g) = ofRaw _ (Raw.id red) ∧
    compQ (D (τ₃ ν)) (IL _ g) (PL _ 1) = 0 := by
  constructor
  · rw [cancelL, if_pos rfl]
  · rw [cancelL, if_neg (by decide : g ≠ 1)]

/-- Four-m pentagon, initial channel g, total unit: the long route with
two actual forward associators selects precisely the output g². -/
theorem C3_fourRed_route (ν : ℂ) (hν : ν^2=1) (c : C₃) :
    ∑ b, forward χ₃ (norm₃ ν hν) c b * χ₃.value b 1 * forward χ₃ (norm₃ ν hν) b g =
      if c = g^2 then 1 else 0 := by
  rw [forward_eq, (χ₃.fourRed_iff (τ₃ ν)).2 (norm₃ ν hν)]
  have h : g * c = 1 ↔ c = g^2 := by
    rw [mul_eq_one_iff_inv_eq, show g⁻¹ = g^2 by decide, eq_comm]
  simp only [h]

private def mixedLeft : LeftChannel J (some g) none (some g) none :=
  ⟨⟨none, by simp [outputs,FusionRules.simple]⟩, by simp [outputs,FusionRules.simple]⟩
private def mixedRight : RightChannel J (some g) none (some g) none :=
  ⟨⟨none, by simp [outputs,FusionRules.simple]⟩, by simp [outputs,FusionRules.simple]⟩

/-- The black-red-black fusion with the two copies of g, as a quotient relation. -/
theorem C3_mixed_fusion (ν : ℂ) :
    leftRow (D (τ₃ ν)) (some g) none (some g) none mixedLeft =
    ζ^2 • rightRow (D (τ₃ ν)) (some g) none (some g) none mixedRight := by
  have h := recoupling_eq J χ₃ (τ₃ ν) (.bmb g g)
  have hr : (J).retraction g = g := (J).retraction_incl g
  rw [hr, χ₃_generator, ζ_inv] at h
  exact h

/-- Inverting the tree vertices reverses the coefficient: it is ζ on splitting. -/
theorem C3_mixed_splitting (ν : ℂ) (hν : ν^2=1) :
    (leftChannelTree J (some g) none (some g) none mixedLeft).includeTree (D (τ₃ ν)) =
    ζ • (rightChannelTree J (some g) none (some g) none mixedRight).includeTree (D (τ₃ ν)) := by
  classical
  have hr : (J).retraction g = g := (J).retraction_incl g
  have he : simpleAssociator J χ₃ (norm₃ ν hν) (some g) none (some g) none
      (Finsupp.single mixedLeft 1) = Finsupp.single mixedRight ζ := by
    ext r
    have eq : r = mixedRight := by
      rcases r with ⟨⟨a,ha⟩,hb⟩
      have e : a = none := by simpa [outputs,FusionRules.simple] using ha
      subst a
      rfl
    subst r
    rw [Finsupp.single_eq_same, simpleAssociator_entry]
    simpa [mixedRight, mixedLeft, ChannelKernels.forward, Diagram.localLabel,
      VertexGauge.RawCoefficients.entry, VertexGauge.RawCoefficients.admissible,
      VertexGauge.RawCoefficients.scalar, VertexGauge.RawCoefficients.normalized, hr,
      TYBicharacter.value] using χ₃_generator
  rw [← simpleAssociator_realizes J χ₃ (norm₃ ν hν), he,
    Finsupp.domLCongr_single, realizeSplits_single]

end
end TYSemigroups.Examples.ComplexCyclic
