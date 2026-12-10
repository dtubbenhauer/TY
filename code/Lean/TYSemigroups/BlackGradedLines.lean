import TYSemigroups.BlackCocycle
import TYSemigroups.Semigroupal
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Ring

/-! The full subcategory of the homogeneous lines in the cocycle-twisted graded
category, for an arbitrary semigroup. Its morphisms retain their scalars, so
the associator and comparison morphisms can be checked on their coefficients. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded

@[ext] structure Line (S k : Type*) where
  degree : S

namespace Line
variable {S k : Type*} [Field k]

def scalarSpace (k : Type*) [Field k] (s t : S) : Submodule k k where
  carrier := {x | s ≠ t → x = 0}
  add_mem' ha hb h := by rw [ha h, hb h, add_zero]
  smul_mem' a x hx h := by rw [hx h, smul_zero]
  zero_mem' _ := rfl

private def compose {X Y Z : Line S k}
    (f : scalarSpace k X.degree Y.degree) (g : scalarSpace k Y.degree Z.degree) :
    scalarSpace k X.degree Z.degree :=
  ⟨f.val * g.val, fun h => by
    by_cases hxy : X.degree = Y.degree
    · rw [g.property (fun hyz => h (hxy.trans hyz)), mul_zero]
    · rw [f.property hxy, zero_mul]⟩

instance : Category (Line S k) where
  Hom X Y := ↑(scalarSpace k X.degree Y.degree)
  id _ := ⟨1, fun h => False.elim (h rfl)⟩
  comp := compose
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc ..)

@[simp] theorem scalar_comp {X Y Z : Line S k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val * g.val := rfl

@[simp] theorem scalar_id (X : Line S k) : (𝟙 X : X ⟶ X).val = 1 := rfl

instance : Preadditive (Line S k) where
  homGroup X Y := inferInstanceAs (AddCommGroup (scalarSpace k X.degree Y.degree))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add ..)

instance : Linear k (Line S k) where
  homModule X Y := inferInstanceAs (Module k (scalarSpace k X.degree Y.degree))
  smul_comp _ _ _ _ _ _ := Subtype.ext (mul_assoc ..)
  comp_smul _ _ _ f a g := Subtype.ext (mul_left_comm f.val a g.val)

/-- An isomorphism between matching degrees, with specified coefficient. -/
def unitIso {X Y : Line S k} (h : X.degree = Y.degree) (a : kˣ) : X ≅ Y where
  hom := ⟨a, fun hn => False.elim (hn h)⟩
  inv := ⟨↑(a⁻¹), fun hn => False.elim (hn h.symm)⟩
  hom_inv_id := Subtype.ext a.mul_inv
  inv_hom_id := Subtype.ext a.inv_mul

@[simp] theorem scalar_unitIso {X Y : Line S k} (h : X.degree = Y.degree) (a : kˣ) :
    (unitIso h a).hom.val = a := rfl

variable [Semigroup S]

def tensor (X Y : Line S k) : Line S k := ⟨X.degree * Y.degree⟩

def tensorMap {W X Y Z : Line S k} (f : W ⟶ X) (g : Y ⟶ Z) :
    tensor W Y ⟶ tensor X Z :=
  ⟨f.val * g.val, fun h => by
    by_cases h₁ : W.degree = X.degree
    · rw [g.property (fun h₂ => h (congrArg₂ (· * ·) h₁ h₂)), mul_zero]
    · rw [f.property h₁, zero_mul]⟩

@[simp] theorem scalar_tensorMap {W X Y Z : Line S k} (f : W ⟶ X) (g : Y ⟶ Z) :
    (tensorMap f g).val = f.val * g.val := rfl

/-- The associator on homogeneous lines has the coefficient ω in the paper's
splitting convention. Its pentagon is exactly the cocycle law. -/
def semigroupal (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω) :
    Semigroupal (Line S k) where
  tensor := tensor
  tensorMap := tensorMap
  tensor_id _ _ := Subtype.ext (one_mul _)
  tensor_comp f g h j := by apply Subtype.ext; change (_ * _) * (_ * _) = (_ * _) * (_ * _); ac_rfl
  assocIso X Y Z := unitIso (mul_assoc X.degree Y.degree Z.degree) (ω X.degree Y.degree Z.degree)
  assoc_natural {X Y Z X' Y' Z'} f g h := by
    apply Subtype.ext
    change (f.val * g.val * h.val) * (ω X'.degree Y'.degree Z'.degree : k) =
      (ω X.degree Y.degree Z.degree : k) * (f.val * (g.val * h.val))
    by_cases hx : X.degree = X'.degree
    · by_cases hy : Y.degree = Y'.degree
      · by_cases hz : Z.degree = Z'.degree
        · have H : ω X.degree Y.degree Z.degree = ω X'.degree Y'.degree Z'.degree := by rw [hx, hy, hz]
          rw [H]; ac_rfl
        · simp [h.property hz]
      · simp [g.property hy]
    · simp [f.property hx]
  pentagon W X Y Z := by
    apply Subtype.ext
    change ((ω _ _ _ : k) * 1) * ((ω _ _ _ : k) * (1 * (ω _ _ _ : k))) =
      (ω _ _ _ : k) * (ω _ _ _ : k)
    simpa only [Units.val_mul, mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm, tensor]
      using congrArg Units.val (hω W.degree X.degree Y.degree Z.degree)

end Line
end TYSemigroups.BlackGraded
