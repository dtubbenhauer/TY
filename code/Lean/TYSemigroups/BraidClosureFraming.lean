import TYSemigroups.BraidClosure

/-! Framing correction by an actual twist coupon on the first red boundary.
For odd writhe the two-strand closure is connected and this removes the
self-framing. For even writhe the two components already have zero self-framing. -/
open CategoryTheory
namespace TYSemigroups.Diagram.BraidClosure
open Braiding RedSites RedPowerTrace

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Field k]
    [Fintype A] [Fintype S] (I : GroupIdeal A S) (χ : TYBicharacter A k)
    {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2=1)]
local notation "H" => hn.out
local notation "D" => globalRelations I χ τ
variable (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)
    (θ : Semigroupal.Balance c)
local notation "p" => parametersOfDiagram I χ H c
local notation "ρ" => diagramBalanceEquiv I χ H c θ
local notation "m" => balanceStrand I χ (τ := τ) none
local notation "red" => ThreeRedTrees.red (S := S)

private noncomputable def redTwist : (End m)ˣ :=
  (Aut.unitsEndEquivAut m).symm (θ.val.app m)

/-- Insert a power of the actual balancing on the first input. -/
noncomputable def twistFirst (z : ℤ) : B D 0 :=
  tensorRight D red red ((((redTwist I χ c θ)^z : (End m)ˣ) : End m) PUnit.unit PUnit.unit)

/-- Read the first-strand twist as a diagram endomorphism. -/
theorem twistFirst_eq (z : ℤ) :
    twistFirst I χ c θ z = (((ρ).val : k) / ((p).β : k))^z • (1 : B D 0) := by
  let t : kˣ := (ρ).val / (p).β
  let F := Units.map (algebraMap k (End m)).toMonoidHom
  have autEq : redTwist I χ c θ = F t := by
    apply Units.ext
    change θ.val.hom.app m = algebraMap k (End m) (t : k)
    rw [Algebra.algebraMap_eq_smul_one, balance_red I χ H c θ]
    exact congrArg (fun r : k => r • (1 : End m)) (Units.val_div_eq_div_val _ _).symm
  have twistEq : (((redTwist I χ c θ)^z : (End m)ˣ) : End m) = ((t : k)^z) • 𝟙 m := by
    rw [autEq, ← map_zpow]
    change algebraMap k (End m) ((t^z : kˣ) : k) = _
    rw [Algebra.algebraMap_eq_smul_one, Units.val_zpow_eq_zpow_val]
    rfl
  rw [twistFirst, twistEq]
  change tensorRight D red red ((t : k)^z • (𝟙 m) PUnit.unit PUnit.unit) = _
  rw [Mat_.id_apply_self, map_smul]
  change (t : k)^z • tensorRight D red red 1 = _
  rw [map_one, show (t : k) = (((ρ).val : k) / ((p).β : k)) from Units.val_div_eq_div_val _ _]

/-- Close after twisting the first input by w full turns. -/
noncomputable def framedValue (w r : ℤ) : k :=
  scalar I χ ρ _ (twistFirst I χ c θ w * braidPower I χ c r)

theorem framedValue_eq (w r : ℤ) :
    framedValue I χ c θ w r = (((ρ).val : k) / ((p).β : k))^w * value I χ c ρ r := by
  rw [framedValue, twistFirst_eq, smul_mul_assoc, one_mul, map_smul]
  rfl

/-- Close the three-crossing braid after inserting three inverse twists,
on a single strand of the connected closure. -/
theorem trefoil_diagram (θ : Semigroupal.Balance c) :
    framedValue I χ c θ (-3) 3 =
      Pivotal.redDimension (diagramBalanceEquiv I χ H c θ) τ * ((p).β : k)^8 := by
  rw [framedValue_eq]
  exact trefoil_zeroFramed I χ c _

/-- One inverse twist on the first strand removes the framing of the unknot. -/
theorem unknot_diagram :
    framedValue I χ c θ (-1) 1 = Pivotal.redDimension ρ τ := by
  rw [framedValue_eq, zpow_neg_one, unknot_zeroFramed]

end TYSemigroups.Diagram.BraidClosure
