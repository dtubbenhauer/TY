import TYSemigroups.WholeGroupIdeal
import TYSemigroups.RedAdjacent
import TYSemigroups.Example6A9
import TYSemigroups.RedPowerPresentation

/-! The multiplicative commutator, with the paper's order of stacking
coupons. The inverses here are inverses of units of the diagram algebra. -/
namespace TYSemigroups.Diagram.RedSites
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (D : Relations I k) (χ : TYBicharacter A k)

/-- The inverse Fourier generator is the coupon with the inverse group label. -/
noncomputable def fourierUnit (d : ℕ) (i : Fin (d+1)) (x : A) : (B D d)ˣ where
  val := u D χ d i x
  inv := u D χ d i x⁻¹
  val_inv := by rw [u_mul, mul_inv_cancel, u_one]
  inv_val := by rw [u_mul, inv_mul_cancel, u_one]

variable (I) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)
local notation "R" => globalRelations I χ τ

include H in
/-- The ordered commutator of neighboring actual diagram units is central,
with the inverse character occurring in (6C.3). -/
theorem adjacent_commutator (d : ℕ) (i j : Fin (d+1)) (hi : i.val+1=j.val) (x y : A) :
    let s := fourierUnit R χ d i x
    let t := fourierUnit R χ d j y
    ((↑(s*t*s⁻¹*t⁻¹) : B R d)) = (χ.value x y)⁻¹ • (1 : B R d) := by
  let s := fourierUnit R χ d i x
  let t := fourierUnit R χ d j y
  have h : (s : B R d) * t = (χ.value x y)⁻¹ • ((t : B R d) * s) :=
    u_adjacent I χ H d i j hi x y
  change ((s : B R d) * t * ↑s⁻¹ * ↑t⁻¹) = _
  rw [h, smul_mul_assoc, smul_mul_assoc]
  rw [mul_assoc (↑t : B R d) (↑s : B R d), s.mul_inv, mul_one, t.mul_inv]

end TYSemigroups.Diagram.RedSites

namespace TYSemigroups.Diagram.Example6A9
open ThreeRedSign RedSites
local notation "J" => GroupIdeal.whole C₃
local notation "R" => globalRelations J bicharacter (3 : K)

/-- The actual s t s⁻¹ t⁻¹ coupon on the three-red word at the generator of C₃. -/
noncomputable def threeCommutator : B R 1 :=
  let s := fourierUnit R bicharacter 1 0 g
  let t := fourierUnit R bicharacter 1 1 g
  ↑(s*t*s⁻¹*t⁻¹)

theorem threeCommutator_eq : threeCommutator = (9 : K) • (1 : B R 1) := by
  have hχ : bicharacter.value g g = 3 := by decide
  have hz : (3 : K)⁻¹ = 9 := inv_eq_of_mul_eq_one_right (by decide)
  simpa only [hχ, hz] using adjacent_commutator J bicharacter normalization 1 0 1 (by decide) g g

end TYSemigroups.Diagram.Example6A9
