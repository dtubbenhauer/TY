import TYSemigroups.ThreeStrandFullTwist
import TYSemigroups.RedCrossingPathAction
import TYSemigroups.ComplexOrderTwo

/-! # The clock expansion of the half twist in Example 8D.6
Use the actual clock and crossing diagrams on three red strands. The
hypothesis on the quadratic refinement chooses the branch in (8D.7).
-/
namespace TYSemigroups.Diagram.ThreeRedBraid
open RedSites Braiding
noncomputable section

private theorem clifford_product {B : Type*} [Ring B] [Algebra ℂ B] (x y : B)
    (hx : x*x=1) (hxy : x*y = -(y*x)) :
    (1+(-Complex.I) • x)*(1+(-Complex.I) • y)*(1+(-Complex.I) • x) =
      (-2*Complex.I) • (x+y) := by
  have hxyx : x*y*x = -y := by rw [hxy, neg_mul, mul_assoc, hx, mul_one]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_add]
  rw [hxyx, hx, hxy]
  simp only [neg_mul_neg, Complex.I_mul_I, neg_smul, smul_neg, one_smul, neg_neg, mul_one, neg_mul]
  simp only [mul_neg, Complex.I_mul_I, neg_neg, mul_one, one_smul]
  module

private theorem half_coefficient (β : ℂˣ) {τ : ℂ} (hb : (β:ℂ)^2 = τ*(1-Complex.I)) :
    (τ/(β:ℂ))^3*(-2*Complex.I) = (1+Complex.I)*(β:ℂ)^3/2 := by
  have z : (1-Complex.I)*((1+Complex.I)/2)=1 := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im]
  have h : τ/(β:ℂ) = ((1+Complex.I)/2)*(β:ℂ) := by
    apply (div_eq_iff β.ne_zero).mpr
    calc
      τ = τ*((1-Complex.I)*((1+Complex.I)/2)) := by rw [z,mul_one]
      _ = (τ*(1-Complex.I))*((1+Complex.I)/2) := by ring
      _ = _ := by rw [← hb]; ring
  have scalar : ((1+Complex.I)/2)^3*(-2*Complex.I) = (1+Complex.I)/2 := by
    apply Complex.ext <;> norm_num [pow_succ, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]
  rw [h,mul_pow]
  linear_combination (β:ℂ)^3 * scalar

variable {A S : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S]
  (I : GroupIdeal A S) (χ : TYBicharacter A ℂ) {τ : ℂ} (H : (Fintype.card A : ℂ)*τ^2=1)
  (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding) (T : OrderTwoData χ)
local notation "D" => globalRelations I χ τ
local notation "p" => parametersOfDiagram I χ H c
local notation "b₁" => first I χ c
local notation "b₂" => second I χ c
local notation "s₁" => u D χ 1 0 T.g
local notation "s₂" => u D χ 1 1 T.g

/-- Identity (8D.7), in the actual endomorphism algebra. The two clocks
are the Fourier transforms of the channel projectors at sites one and two. -/
theorem orderTwo_halfTwist (hq : ((p).q T.g : ℂ) = -Complex.I) :
    b₁*b₂*b₁ = ((1+Complex.I)*((p).β:ℂ)^3/2) • (s₁+s₂) ∧
    b₂*b₁*b₂ = ((1+Complex.I)*((p).β:ℂ)^3/2) • (s₁+s₂) := by
  classical
  have hb := (p).beta_sq
  rw [TYBicharacter.Refinement.gauss,T.sum_eq_pair,(p).toRefinement.q_one, Units.val_one,hq] at hb
  have site (i : Fin 2) : place D 1 i (redCrossing I χ c) =
      (τ / ((p).β : ℂ)) • (1+(-Complex.I) • u D χ 1 i T.g) := by
    rw [RedPath.crossing_eq_sum_clocks I χ H c, T.sum_eq_pair, hq, (p).toRefinement.q_one,
      Units.val_one, one_smul, u_one]
  have hs : s₁*s₁=1 := by rw [u_mul,T.g_mul_g,u_one]
  have hc : s₁*s₂ = -(s₂*s₁) := by
    simpa [T.sign] using (u_adjacent I χ H 1 0 1 rfl T.g T.g)
  rw [← braid_relation I χ H c, and_self, first, second, site 0, site 1]
  simp only [smul_mul_assoc,mul_smul_comm,clifford_product _ _ hs hc,smul_smul]
  congr 1
  calc
    _ = (τ / ((p).β : ℂ))^3 * (-2*Complex.I) := by ring
    _ = _ := half_coefficient (p).β (by simpa [sub_eq_add_neg] using hb)

/-- The cardinality-two version only requires the nonidentity label and
the value of the refinement there. Nondegeneracy gives its bicharacter sign. -/
theorem orderTwo_halfTwist_of_card (g : A) (hg : g ≠ 1) (hcard : Fintype.card A = 2)
    (hq : ((p).q g : ℂ) = -Complex.I) :
    b₁*b₂*b₁ = ((1+Complex.I)*((p).β:ℂ)^3/2) • (u D χ 1 0 g + u D χ 1 1 g) ∧
    b₂*b₁*b₂ = ((1+Complex.I)*((p).β:ℂ)^3/2) • (u D χ 1 0 g + u D χ 1 1 g) :=
  orderTwo_halfTwist I χ H c (OrderTwoData.ofCardTwo χ g hg hcard) hq

end
end TYSemigroups.Diagram.ThreeRedBraid
