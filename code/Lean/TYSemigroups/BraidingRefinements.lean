import TYSemigroups.BraidingGauss
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Existence and the number of braidings over an algebraically closed field.
A quadratic refinement is a section of the group of square-root lifts of A.
When A has exponent two this group is a vector space over the two-element field. -/
namespace TYSemigroups.TYBicharacter
variable {A k : Type*} [CommGroup A] [Field k] (χ : TYBicharacter A k)

@[ext] private structure Lift where
  label : A
  root : kˣ
  sq : root^2 = χ.pairing label label

private instance : Zero (Lift χ) := ⟨⟨1,1,by simp⟩⟩
private instance : Add (Lift χ) := ⟨fun x y => ⟨x.label*y.label,x.root*y.root*χ.pairing x.label y.label,by
  simp only [mul_pow, x.sq, y.sq, map_mul, MonoidHom.mul_apply]
  rw [pow_two]
  rw [χ.symmetric y.label x.label]
  apply Units.ext
  simp only [Units.val_mul]
  ring⟩⟩
private instance : Neg (Lift χ) := ⟨id⟩

private theorem lift_double (ha : ∀ a : A, a*a=1) (x : Lift χ) : x+x=0 := by
  apply Lift.ext
  · exact ha x.label
  · change x.root*x.root*χ.pairing x.label x.label=1
    rw [← sq, x.sq]
    calc _ = (χ.pairing x.label x.label)⁻¹ * χ.pairing x.label x.label := by rw [pairing_self_inverse ha]
         _ = 1 := inv_mul_cancel _

private def liftGroup (ha : ∀ a : A, a*a=1) : AddCommGroup (Lift χ) :=
  { AddGroup.ofLeftAxioms (G := Lift χ) (by
      intro x y z
      apply Lift.ext
      · exact mul_assoc _ _ _
      · change (x.root*y.root*χ.pairing x.label y.label)*z.root*χ.pairing (x.label*y.label) z.label =
          x.root*(y.root*z.root*χ.pairing y.label z.label)*χ.pairing x.label (y.label*z.label)
        simp only [map_mul, MonoidHom.mul_apply]
        apply Units.ext
        simp only [Units.val_mul]
        ring) (by
      intro x
      apply Lift.ext
      · exact one_mul _
      · change 1*x.root*χ.pairing 1 x.label = x.root
        simp) (lift_double χ ha) with
    add_comm := by
      intro x y
      apply Lift.ext
      · exact mul_comm _ _
      · change x.root*y.root*χ.pairing x.label y.label = y.root*x.root*χ.pairing y.label x.label
        rw [χ.symmetric, mul_comm x.root] }

theorem unit_square_root [IsAlgClosed k] (a : kˣ) : ∃ z : kˣ, z^2=a := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) zero_lt_two
  have hn : r ≠ 0 := by rintro rfl; simp at hr; exact a.ne_zero hr.symm
  exact ⟨Units.mk0 r hn, Units.ext (by simpa using hr)⟩

/-- A linear section of the square-root lifts gives a refinement with its twisted multiplication law. -/
theorem refinement_of_diagonal_roots (ha : ∀ a : A, a*a=1)
    (roots : ∀ a, ∃ z : kˣ, z^2=χ.pairing a a) : Nonempty χ.Refinement := by
  letI := liftGroup χ ha
  letI : Module (ZMod 2) (Lift χ) := AddCommGroup.zmodModule (fun x => (two_nsmul x).trans (lift_double χ ha x))
  letI : Module (ZMod 2) (Additive A) := AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]; exact ha x.toMul)
  let f : Lift χ →+ Additive A :=
    { toFun x := Additive.ofMul x.label, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let g := f.toZModLinearMap 2
  have surj : Function.Surjective g := by
    intro a
    obtain ⟨root,hs⟩ := roots a.toMul
    exact ⟨⟨a.toMul,root,hs⟩,rfl⟩
  obtain ⟨s,hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  let lift (a : A) := s (Additive.ofMul a)
  have ret (a : A) : (lift a).label = a :=
    congrArg Additive.toMul (DFunLike.congr_fun hs (Additive.ofMul a))
  refine ⟨⟨fun a => (lift a).root, fun a b => ?_⟩⟩
  have plus : lift (a*b) = lift a + lift b := s.map_add _ _
  change (lift (a*b)).root = _
  rw [plus]
  change (lift a).root*(lift b).root*χ.pairing (lift a).label (lift b).label = _
  rw [ret,ret]

theorem refinement_nonempty [IsAlgClosed k] (ha : ∀ a : A, a*a=1) : Nonempty χ.Refinement :=
  refinement_of_diagonal_roots χ ha (fun a => unit_square_root (χ.pairing a a))

/-- After choosing one refinement, their pointwise ratios are precisely
ordinary multiplicative characters. -/
def characterEquiv (q : χ.Refinement) : (A →* kˣ) ≃ χ.Refinement where
  toFun f := ⟨fun a => q.q a * f a, fun a b => by dsimp only; rw [q.twist, f.map_mul]; ac_rfl⟩
  invFun r := {
    toFun a := r.q a / q.q a
    map_one' := by simp
    map_mul' a b := by rw [r.twist, q.twist]; simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] }
  left_inv f := by ext a; simp
  right_inv r := by ext a; simp

end TYSemigroups.TYBicharacter
