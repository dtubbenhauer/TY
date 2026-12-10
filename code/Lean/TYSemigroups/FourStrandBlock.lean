import TYSemigroups.RedProjectorAction
import TYSemigroups.RedRootProjector

/-! # The three-site product on four red strands, (6E.2)

The fixed-root splitting column is indexed by the channel of the first pair.
All three projectors and the central projection belong to the diagram quotient. -/
namespace TYSemigroups.Diagram.FourStrandBlock
open RedPath RedSites RedBlocks RedClock
open scoped Classical
noncomputable section

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "E" => evenEquiv I χ τ H 1

theorem first (t a : A) :
    E (e D 2 0 a) t = Matrix.diagonal (fun x => if x 0 = a then 1 else 0) := by
  ext x y
  rw [evenEquiv_e_entry]
  by_cases h : x = y <;> simp [projectorEntry, prefixLabel, Matrix.diagonal_apply, h]

theorem middle (t b : A) (x y : Fin 1 → A) :
    E (e D 2 1 b) t x y = χ.value (x 0 * (y 0)⁻¹) b / (Fintype.card A : k) := by
  rw [evenEquiv_e_entry]
  have upd : x = Function.update y 0 (x 0) := by
    funext i
    have := Subsingleton.elim i (0 : Fin 1)
    subst i
    simp
  simp only [projectorEntry, show (1 : Fin 3).val = 1 by rfl]
  norm_num
  exact fun h => (h upd).elim

theorem last (t c : A) :
    E (e D 2 2 c) t = Matrix.diagonal (fun x => if x 0 = t*c⁻¹ then 1 else 0) := by
  ext x y
  rw [evenEquiv_e_entry]
  have eq : (y 0)⁻¹ * t = c ↔ y 0 = t * c⁻¹ := by
    constructor <;> intro h
    · rw [← h]; simp
    · rw [h]; simp
  by_cases h : x = y <;> simp [projectorEntry, prefixLabel, Matrix.diagonal_apply, h, eq,
    show (2 : Fin 3).val = 2 by rfl]

include H in
/-- Equation (6E.2) in the actual four-strand endomorphism algebra, with
`a` as the row and `t*c⁻¹` as the column of the fixed-comb tree pair. -/
theorem sandwich (t a b c : A) :
    rootProjector D χ 1 t * e D 2 0 a * e D 2 1 b * e D 2 2 c =
      (χ.value (a*c*t⁻¹) b / (Fintype.card A : k)) •
        fixedPairMap I χ τ _ _
          ⟨some (I.incl t), evenIndexEquiv D 1 t (fun _ => t*c⁻¹),
            evenIndexEquiv D 1 t (fun _ => a)⟩ := by
  apply (E).injective
  simp only [map_mul, map_smul, evenEquiv_rootProjector]
  rw [evenEquiv_matrixUnit I χ τ H 1 t (fun _ => t*c⁻¹) (fun _ => a)]
  funext s
  simp only [Pi.mul_apply, Pi.smul_apply]
  by_cases ht : s = t
  · subst s
    simp only [Pi.single_eq_same, one_mul]
    rw [first I χ H, last I χ H]
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, middle I χ H]
    have eq (x : Fin 1 → A) (z : A) : (fun _ : Fin 1 => z) = x ↔ x 0 = z := by
      constructor
      · exact fun h => (congrFun h 0).symm
      · intro h; funext i; rw [Subsingleton.elim i 0, h]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.stdBasisMatrix, Matrix.of_apply, eq]
    by_cases hx : x 0 = a <;> by_cases hy : y 0 = t*c⁻¹ <;>
      simp [hx, hy, Matrix.diagonal_apply, mul_assoc, mul_comm, mul_left_comm]
  · simp [Pi.single_eq_of_ne ht]

end
end TYSemigroups.Diagram.FourStrandBlock
