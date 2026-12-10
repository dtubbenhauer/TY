import TYSemigroups.ThreeRedCoordinates
import TYSemigroups.PathEvaluation
import TYSemigroups.ThreeRed
import TYSemigroups.ThreeRedSign

/-!
# Scalar evaluation of the presented three-red endomorphisms

Use the regular path representation with right spectator the group unit.
The single red edge has one path at exterior label red. Reading the unique
entry of that block after inserting and projecting left channels computes
the matrix of any presented endomorphism in left-comb coordinates.
-/

namespace TYSemigroups.Diagram.ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Field k] [Fintype A] [DecidableEq A]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
variable (hτ : (Fintype.card A : k) * τ ^ 2 = 1)

local notation "D" => globalRelations I χ τ
local notation "EndRed" => Hom D (red (S := S)) red
local notation "EndThree" => Hom D (triple (S := S)) triple

private abbrev redEdge : PathTensor.Path [none] none (some (1 : A)) :=
  unitSpectatorEdge none

/-- Evaluate a red-to-red diagram on its unit-spectator path. -/
noncomputable def redScalar : EndRed →ₗ[k] k where
  toFun f := ((pathInterpretation I χ τ).descend (path_respects I χ τ hτ) red red f)
    none (some 1) redEdge redEdge
  map_add' f g := by simp
  map_smul' r f := by simp

omit [DecidableEq A] in
theorem redScalar_identity : redScalar I χ hτ (ofRaw D (Raw.id red)) = 1 := by
  classical
  change ((pathInterpretation I χ τ).descend (path_respects I χ τ hτ) red red
    (ofRaw D (Raw.id red))) none (some 1) redEdge redEdge = 1
  rw [Interpretation.descend_ofRaw]
  change PathTensor.identity k _ _ _ redEdge redEdge = 1
  simp [PathTensor.identity, Matrix.one_apply]

omit [DecidableEq A] in
include hτ in
/-- In particular the actual presented red object survives. -/
theorem red_identity_ne_zero : (ofRaw D (Raw.id red) : EndRed) ≠ 0 := by
  intro hz
  have h := redScalar_identity I χ hτ
  rw [hz, map_zero] at h
  exact zero_ne_one h

/-- Scalar left-channel matrix of a three-red endomorphism, row = target. -/
noncomputable def evaluateMatrix : EndThree →ₗ[k] Matrix A A k where
  toFun f i j := redScalar I χ hτ (coefficients I χ f i j)
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp

theorem evaluate_matrixUnit (a c : A) :
    evaluateMatrix I χ hτ (matrixUnit I χ a c) = Matrix.stdBasisMatrix a c (1 : k) := by
  classical
  ext i j
  change redScalar I χ hτ (coefficients I χ (matrixUnit I χ a c) i j) = _
  rw [coefficients_matrixUnit]
  by_cases h : a = i ∧ c = j <;> simp [Matrix.stdBasisMatrix, h, redScalar_identity]

include hτ in
theorem matrixUnits_independent :
    LinearIndependent k (fun p : A × A => matrixUnit I χ (τ := τ) p.1 p.2) :=
  (matrixUnits_independent_iff I χ).mpr (red_identity_ne_zero I χ hτ)

theorem evaluate_rightProjector (b : A) :
    evaluateMatrix I χ hτ (rightProjector I χ b) = ThreeRed.rightProjector χ τ b := by
  ext a c
  change redScalar I χ hτ ((compQ D) (IL D c)
    (compQ D (compQ D (PR D b) (IR D b)) (PL D a))) = _
  rw [compQ_assoc, overlap_right_left, map_smul, map_smul, compQ_id_right,
    overlap_left_right I χ hτ, map_smul, map_smul, redScalar_identity]
  rw [ThreeRed.rightProjector, Matrix.mul_apply, Finset.sum_eq_single b]
  · simp [ThreeRed.leftProjector, Matrix.StdBasisMatrix.mul_right_apply_same]
  · intro i _ hi
    simp [ThreeRed.leftProjector, Matrix.StdBasisMatrix.mul_right_apply_of_ne, hi]
  · simp

omit [DecidableEq A] in
/-- On the one-edge spectator block, stacking multiplies scalar entries. -/
theorem redScalar_comp (f g : EndRed) :
    redScalar I χ hτ (compQ D f g) = redScalar I χ hτ g * redScalar I χ hτ f := by
  let E := pathInterpretation I χ τ
  let h : E.Respects D := path_respects I χ τ hτ
  change E.descend h red red (compQ D f g) _ _ redEdge redEdge = _
  rw [Interpretation.descend_comp]
  change ((E.descend h red red g) none (some (1 : A)) * (E.descend h red red f) none (some 1)) redEdge redEdge = _
  rw [Matrix.mul_apply]
  letI : Subsingleton (PathTensor.Path (localWord I red) none (some 1)) :=
    inferInstanceAs (Subsingleton (PathTensor.Path [none] none (some (1 : A))))
  let a : PathTensor.Path (localWord I red) none (some (1 : A)) := redEdge
  let M := E.descend h red red g none (some (1 : A))
  let N := E.descend h red red f none (some (1 : A))
  change (∑ b : PathTensor.Path (localWord I red) none (some (1 : A)), M a b * N b a) = M a a * N a a
  apply Finset.sum_eq_single (f := fun b => M a b * N b a) a
  · intro j _ hj
    exact (hj (Subsingleton.elim ..)).elim
  · simp

omit [DecidableEq A] in
/-- Composition is read with the source channel in the column. -/
theorem evaluate_comp (f g : EndThree) :
    evaluateMatrix I χ hτ (compQ D f g) = evaluateMatrix I χ hτ g * evaluateMatrix I χ hτ f := by
  ext i j
  rw [Matrix.mul_apply]
  change redScalar I χ hτ (compQ D (IL D j) (compQ D (compQ D f g) (PL D i))) =
    ∑ b, redScalar I χ hτ (coefficients I χ g i b) * redScalar I χ hτ (coefficients I χ f b j)
  simp_rw [← redScalar_comp, ← map_sum]
  apply congrArg (redScalar I χ hτ)
  calc
    _ = compQ D (IL D j) (compQ D f (compQ D (∑ b, compQ D (PL D b) (IL D b)) (compQ D g (PL D i)))) := by
      rw [completeL, compQ_id_left, compQ_assoc]
    _ = _ := by
      simp only [map_sum, LinearMap.sum_apply, coefficients, LinearMap.coe_mk,
        AddHom.coe_mk, compQ_assoc]

theorem evaluate_identity : evaluateMatrix I χ hτ (ofRaw D (Raw.id triple)) = 1 := by
  ext i j
  change redScalar I χ hτ (compQ D (IL D j) (compQ D (ofRaw D (Raw.id triple)) (PL D i))) = _
  rw [compQ_id_left, cancelL]
  by_cases h : j = i
  · subst j
    rw [if_pos rfl]
    exact (redScalar_identity I χ hτ).trans (Matrix.one_apply_eq i).symm
  · simp [h, Ne.symm h, Matrix.one_apply]

theorem evaluate_surjective : Function.Surjective (evaluateMatrix I χ hτ) := by
  intro M
  induction M using Matrix.induction_on' with
  | h_zero => exact ⟨0, map_zero _⟩
  | h_add x y hx hy =>
    obtain ⟨f, rfl⟩ := hx
    obtain ⟨g, rfl⟩ := hy
    exact ⟨f + g, map_add _ _ _⟩
  | h_std_basis a b d =>
    exact ⟨d • matrixUnit I χ a b, by simp [evaluate_matrixUnit]⟩

/-- In the actual quotient, the wrong off-diagonal sign gives a different morphism
over the field of thirteen elements. -/
theorem offDiagonal_not_inverse {S : Type*} [Semigroup S] (I : GroupIdeal ThreeRedSign.C₃ S) :
    let χ := ThreeRedSign.bicharacter
    let g := ThreeRedSign.g
    let R := globalRelations I χ (3 : ThreeRedSign.K)
    compQ R (leftProjector I χ (τ := 3) 1)
      (compQ R (rightProjector I χ g) (leftProjector I χ g)) ≠
        (3 : ThreeRedSign.K) • matrixUnit I χ g 1 := by
  dsimp only
  rw [offDiagonal_diagram]
  intro h
  have he := congrArg (fun f => evaluateMatrix I ThreeRedSign.bicharacter ThreeRedSign.normalization f
    ThreeRedSign.g 1) h
  simp only [map_smul, evaluate_matrixUnit, Matrix.smul_apply, Matrix.stdBasisMatrix,
    and_self, if_true, smul_eq_mul, mul_one] at he
  exact ThreeRedSign.offDiagonal_scalars.2.2 he

end TYSemigroups.Diagram.ThreeRedTrees
