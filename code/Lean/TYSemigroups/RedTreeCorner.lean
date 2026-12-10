import TYSemigroups.RedCellUnits
import TYSemigroups.RedCellColumns
import Mathlib.RingTheory.Idempotents

/-! # The diagonal tree corner after (6D.2)

We use mathlib's actual corner ring: its elements are ambient endomorphisms
of the form `e*f*e`, and its unit is the chosen diagonal tree idempotent. -/
open CategoryTheory
namespace TYSemigroups.Diagram.RedCells
noncomputable section
variable {C : Type*} [Category C] [Preadditive C] {X W : C}
  (i : X ⟶ W) (p : W ⟶ X) (hi : i ≫ p = 𝟙 X)

private def diag : End W := p ≫ i

omit [Preadditive C] in
include hi in
private theorem diagIdem : IsIdempotentElem (diag i p) := by
  change (p ≫ i) ≫ p ≫ i = p ≫ i
  simp only [Category.assoc, reassoc_of% hi, Category.id_comp]

private def glue (h : End X) : End W := p ≫ h ≫ i
private def cut (f : End W) : End X := i ≫ f ≫ p

omit [Preadditive C] in
include hi in
private theorem cut_glue (h : End X) : cut i p (glue i p h) = h := by
  simp only [cut, glue, Category.assoc, hi, Category.comp_id, reassoc_of% hi,
    Category.id_comp]

omit [Preadditive C] in
private theorem glue_cut (f : End W) :
    glue i p (cut i p f) = (diag i p) * f * (diag i p) := by
  change _ = (p ≫ i) ≫ f ≫ (p ≫ i)
  simp [glue, cut]

/-- Endomorphisms of a split summand are the actual corner of the ambient
endomorphism ring. The forward map sandwiches with its projection and inclusion. -/
def splitCornerRingEquiv : End X ≃+* (diagIdem i p hi).Corner where
  toFun h := ⟨glue i p h, glue i p h, by
    exact (glue_cut i p (glue i p h)).symm.trans (congrArg (glue i p) (cut_glue i p hi h))⟩
  invFun f := cut i p f.val
  left_inv h := cut_glue i p hi h
  right_inv f := by
    apply Subtype.ext
    change glue i p (cut i p f.val) = f.val
    rw [glue_cut]
    obtain ⟨l,r⟩ := (Subsemigroup.mem_corner_iff (diagIdem i p hi)).mp f.property
    rw [l,r]
  map_add' a b := by
    apply Subtype.ext
    change p ≫ (a+b) ≫ i = (p ≫ a ≫ i) + (p ≫ b ≫ i)
    exact (congrArg (fun z => p ≫ z) (Preadditive.add_comp X X W a b i)).trans
      (Preadditive.comp_add W X W p (a ≫ i) (b ≫ i))
  map_mul' a b := by
    apply Subtype.ext
    change p ≫ (b ≫ a) ≫ i = (p ≫ b ≫ i) ≫ (p ≫ a ≫ i)
    simp only [Category.assoc, reassoc_of% hi, Category.id_comp]

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k) (W : Word S)
    (t : Option S)
local notation "D" => globalRelations I χ τ
local notation "Comb" => fixedComb D

theorem treeIdempotent (a : (Comb).Index W t) : IsIdempotentElem (matrixUnit I χ τ W t a a) := by
  change _ * _ = _
  rw [matrixUnit_mul_same, if_pos rfl]

/-- The paper's corner equivalence on the actual tree at `a`. -/
def treeCornerRingEquiv (a : (Comb).Index W t) :
    End (Object.mk (R := D) (.one t)) ≃+* (treeIdempotent I χ τ W t a).Corner :=
  splitCornerRingEquiv (C := Object D) ((Comb).J a) ((Comb).P a) ((Comb).cancel a)

@[simp] theorem treeCornerRingEquiv_apply (a : (Comb).Index W t) (h : End (Object.mk (R:=D) (.one t))) :
    (treeCornerRingEquiv I χ τ W t a h).val = compQ D ((Comb).P a) (compQ D h ((Comb).J a)) := rfl

/-- The corner identification is k-linear for the inherited scalar action
on the ambient endomorphisms. -/
theorem treeCornerRingEquiv_smul (a : (Comb).Index W t) (c : k)
    (h : End (Object.mk (R:=D) (.one t))) :
    (treeCornerRingEquiv I χ τ W t a (c • h)).val =
      c • (treeCornerRingEquiv I χ τ W t a h).val := by
  simp [treeCornerRingEquiv_apply, LinearMap.smul_apply]

/-- Scalar multiplication on the corner, transported from the simple strand.
The next two lemmas express both maps using the ambient diagram operations. -/
instance treeCornerAlgebra (a : (Comb).Index W t) :
    Algebra k (treeIdempotent I χ τ W t a).Corner := by
  let E := treeCornerRingEquiv I χ τ W t a
  refine (E.toRingHom.comp (algebraMap k _)).toAlgebra' ?_
  intro c f
  obtain ⟨g, rfl⟩ := E.surjective f
  exact (E.map_mul _ _).symm.trans ((congrArg E (Algebra.commutes c g)).trans (E.map_mul _ _))

/-- The diagonal tree corner, as a k-algebra, with its idempotent as unit. -/
def treeCornerAlgEquiv (a : (Comb).Index W t) :
    End (Object.mk (R := D) (.one t)) ≃ₐ[k] (treeIdempotent I χ τ W t a).Corner :=
  AlgEquiv.ofRingEquiv (f := treeCornerRingEquiv I χ τ W t a) (fun _ => rfl)

@[simp] theorem treeCornerAlgEquiv_apply (a : (Comb).Index W t) (h : End (Object.mk (R:=D) (.one t))) :
    (treeCornerAlgEquiv I χ τ W t a h).val = compQ D ((Comb).P a) (compQ D h ((Comb).J a)) := rfl

/-- The scalar action agrees with restriction of the ambient one. -/
@[simp] theorem treeCorner_val_smul (a : (Comb).Index W t) (c : k)
    (f : (treeIdempotent I χ τ W t a).Corner) :
    (c • f).val = c • f.val := by
  obtain ⟨g, rfl⟩ := (treeCornerAlgEquiv I χ τ W t a).surjective f
  rw [← map_smul]
  exact treeCornerRingEquiv_smul I χ τ W t a c g

/-- In particular this corner is a copy of the ground field. -/
def treeCornerScalarEquiv (H : (Fintype.card A : k)*τ^2=1) (a : (Comb).Index W t) :
    (treeIdempotent I χ τ W t a).Corner ≃ₐ[k] k :=
  (treeCornerAlgEquiv I χ τ W t a).symm.trans (rootEndEquiv I χ τ H t)

end
end TYSemigroups.Diagram.RedCells
