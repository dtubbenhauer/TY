import TYSemigroups.CategoricalTYExistence
import TYSemigroups.ComplexOrderTwoData
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Examples 4D.2 and 4D.3 over the complex numbers
The zero-column test is made on the actual inclusions of a categorical
splitting; the shear in the last example is applied to the column label only. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.ObstructionExamples
noncomputable section

abbrev S₃ := Equiv.Perm (Fin 3)
private def s : S₃ := Equiv.swap 0 1
private def t : S₃ := Equiv.swap 1 2
/-- The cycle (123), with entries numbered 0, 1, 2 in Lean. -/
def cycle : S₃ := s * t

theorem cycle_commutator : cycle = ⁅t,s⁆ := by decide
theorem cycle_ne_one : cycle ≠ 1 := by decide

theorem cycle_character (p : S₃ →* ℂˣ) : p cycle = 1 := by
  rw [cycle_commutator, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- For every proposed bicharacter, the column at (123) equals the identity column. -/
theorem cycle_column (p : S₃ →* (S₃ →* ℂˣ)) (τ : ℂ) (b : S₃) :
    τ * (p cycle b : ℂ)⁻¹ = τ * (p 1 b : ℂ)⁻¹ := by
  let q : S₃ →* ℂˣ := (MonoidHom.eval b).comp p
  have h : p cycle b = 1 := cycle_character q
  simp [h]

universe c d
theorem symmetricGroup_noRealization : IsEmpty (TYChannels.Realization.{c,d} S₃ ℂ) :=
  ⟨fun M => (by decide : s*t ≠ t*s) (M.necessary.1 s t)⟩

/-- The associative multiset fusion rules of S₃ and their categorical obstruction. -/
theorem associative_uncategorifiable :
    (∀ X Y Z : Multiset (Option S₃),
      FusionRules.tensor (GroupIdeal.whole S₃) (FusionRules.tensor (GroupIdeal.whole S₃) X Y) Z =
        FusionRules.tensor (GroupIdeal.whole S₃) X (FusionRules.tensor (GroupIdeal.whole S₃) Y Z)) ∧
      IsEmpty (TYChannels.Realization.{c,d} S₃ ℂ) :=
  ⟨FusionRules.tensor_assoc _, symmetricGroup_noRealization⟩

section Contraction
variable {A C : Type*} [Fintype A] [Category C] [Preadditive C] [Linear ℂ C]
  [HasKernels C] {m U V : C} [Simple m] [FiniteDimensional ℂ (m ⟶ m)]
  (L : Splitting U (fun _ : A => m)) (R : Splitting V (fun _ : A => m))

omit [Linear ℂ C] [HasKernels C] [FiniteDimensional ℂ (m ⟶ m)] in
private theorem unequalInclusions {a b : A} (h : a ≠ b) : L.incl a - L.incl b ≠ 0 := by
  intro hz
  have e := congrArg (· ≫ L.proj a) hz
  exact id_nonzero m (by simpa [Preadditive.sub_comp,L.same,L.different h.symm] using e)

private theorem equalColumns_kill (f : U ⟶ V) (a b : A)
    (h : ∀ j, ThreeRedExtraction.block (k:=ℂ) L R f j a = ThreeRedExtraction.block L R f j b) :
    (L.incl a - L.incl b) ≫ f = 0 := by
  have col (j) : L.incl a ≫ f ≫ R.proj j = L.incl b ≫ f ≫ R.proj j := by
    rw [← ThreeRedExtraction.entry_spec (k:=ℂ) L R f j a,
      ← ThreeRedExtraction.entry_spec (k:=ℂ) L R f j b, h]
  rw [Preadditive.sub_comp, sub_eq_zero]
  calc
    _ = (L.incl a ≫ f) ≫ ∑ j, R.proj j ≫ R.incl j := by rw [R.complete, Category.comp_id]
    _ = (L.incl b ≫ f) ≫ ∑ j, R.proj j ≫ R.incl j := by
      simp only [Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro j _
      simpa only [Category.assoc] using congrArg (· ≫ R.incl j) (col j)
    _ = _ := by rw [R.complete, Category.comp_id]

end Contraction

section Examples
variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [HasKernels C]
  {m U V : C} [Simple m] [FiniteDimensional ℂ (m ⟶ m)]

theorem cycle_contraction (L : Splitting U (fun _ : S₃ => m)) (R : Splitting V (fun _ : S₃ => m))
    (p : S₃ →* (S₃ →* ℂˣ)) (τ : ℂ) (f : U ⟶ V)
    (hf : ∀ j a, ThreeRedExtraction.block (k:=ℂ) L R f j a = τ * (p a j : ℂ)⁻¹) :
    L.incl cycle - L.incl 1 ≠ 0 ∧ (L.incl cycle - L.incl 1) ≫ f = 0 :=
  ⟨unequalInclusions L cycle_ne_one, equalColumns_kill L R _ _ _ fun j => by rw [hf,hf,cycle_column]⟩

open ComplexOrderTwo
theorem trivial_contraction (L : Splitting U (fun _ : C₂ => m)) (R : Splitting V (fun _ : C₂ => m))
    (τ : ℂ) (f : U ⟶ V) (hf : ∀ j a, ThreeRedExtraction.block (k:=ℂ) L R f j a = τ) :
    L.incl 1 - L.incl g ≠ 0 ∧ (L.incl 1 - L.incl g) ≫ f = 0 :=
  ⟨unequalInclusions L g_ne_one.symm, equalColumns_kill L R _ _ _ fun j => (hf j 1).trans (hf j g).symm⟩
theorem trivial_noIsomorphism (L : Splitting U (fun _ : C₂ => m)) (R : Splitting V (fun _ : C₂ => m))
    (τ : ℂ) (e : U ≅ V) : ¬∀ j a, ThreeRedExtraction.block (k:=ℂ) L R e.hom j a = τ := by
  intro hf
  obtain ⟨nz,z⟩ := trivial_contraction L R τ e.hom hf
  exact nz ((cancel_mono e.hom).mp (by simpa using z))
end Examples

open ComplexOrderTwo
abbrev Plane := Fin 2 → C₂
def e₁ : Plane := ![g, 1]
def e₂ : Plane := ![1, g]

private def dotPair := TYBicharacter.piPairing (ι:=Fin 2) (fun _ => bicharacter)

private def shear : Plane ≃* Plane where
  toFun x := ![x 0, x 0 * x 1]
  invFun x := ![x 0, x 0 * x 1]
  left_inv x := by
    funext i
    fin_cases i
    · rfl
    · change x 0 * (x 0 * x 1) = x 1
      rcases cases_eq (x 0) with h|h <;> simp [h, ← mul_assoc]
  right_inv x := by
    funext i
    fin_cases i
    · rfl
    · change x 0 * (x 0 * x 1) = x 1
      rcases cases_eq (x 0) with h|h <;> simp [h, ← mul_assoc]
  map_mul' x y := by
    funext i
    fin_cases i
    · rfl
    · change (x 0*y 0)*(x 1*y 1) = (x 0*x 1)*(y 0*y 1)
      ac_rfl

/-- The bilinear exponent is x₁y₁ + (x₁+x₂)y₂ over F₂. -/
def triangular : Plane →* (Plane →* ℂˣ) := dotPair.pairing.comp shear.toMonoidHom

theorem triangular_coordinates (x y : Plane) :
    (triangular x y : ℂ) = bicharacter.value (x 0) (y 0) * bicharacter.value (x 0*x 1) (y 1) := by
  change ((∏ i : Fin 2, bicharacter.pairing (shear x i) (y i) : ℂˣ) : ℂ) = _
  rw [Fin.prod_univ_two, Units.val_mul]
  rfl

theorem triangular_nondegenerate (x : Plane) (hx : x ≠ 1) : ∃ y, triangular x y ≠ 1 :=
  dotPair.nondegenerate _ fun h => hx (shear.map_eq_one_iff.mp h)

theorem triangular_right_nondegenerate (y : Plane) (hy : y ≠ 1) : ∃ x, triangular x y ≠ 1 := by
  obtain ⟨a,ha⟩ := dotPair.nondegenerate y hy
  exact ⟨shear.symm a, by
    change dotPair.pairing (shear (shear.symm a)) y ≠ 1
    rw [shear.apply_symm_apply, dotPair.symmetric]
    exact ha⟩

theorem triangular_entries : (triangular e₁ e₂ : ℂ) = -1 ∧ (triangular e₂ e₁ : ℂ) = 1 := by
  constructor <;> rw [triangular_coordinates] <;> simp [e₁,e₂] <;> exact (bicharacter.value_symm g 1).trans (bicharacter.value_one_left g)

theorem triangular_noPentagon (d : Plane → Plane → ℂˣ) (T : Matrix Plane Plane ℂ) (hT : IsUnit T) :
    ¬ RecouplingRows (fun x y => triangular x y) d T := by
  intro rows
  have h := rows.mixedScalar hT e₁ e₂
  have h' := congrArg Units.val (h.1.symm.trans h.2)
  rw [triangular_entries.1, triangular_entries.2] at h'
  norm_num at h'

def triangularFourier (τ : ℂ) : Matrix Plane Plane ℂ :=
  fun y x => τ*(triangular x y : ℂ)⁻¹

/-- The invertible Fourier matrix of the nonsymmetric pairing, for either normalized scalar. -/
theorem triangular_fourier_isUnit (τ : ℂ) (hn : (4:ℂ)*τ^2=1) :
    IsUnit (triangularFourier τ) := by
  have hc : (Fintype.card Plane : ℂ)*τ^2=1 := by
    rw [show Fintype.card Plane = 4 by decide]
    exact hn
  have h : IsUnit (dotPair.fourier τ) :=
    ⟨⟨_,dotPair.inverseFourier τ, dotPair.fourier_mul_inverseFourier hc,
      dotPair.inverseFourier_mul_fourier hc⟩, rfl⟩
  have mat : triangularFourier τ =
      (dotPair.fourier τ).submatrix (Equiv.refl Plane) shear.toEquiv := by
    ext i j
    exact (dotPair.fourier_apply τ i (shear j)).symm
  rw [mat]
  exact (Matrix.isUnit_submatrix_equiv (Equiv.refl Plane) shear.toEquiv).mpr h

end
end TYSemigroups.ObstructionExamples
