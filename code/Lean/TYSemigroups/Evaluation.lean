import TYSemigroups.Diagram
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Evaluation on the diagram quotient

An interpretation chooses the images of the identity and the two kinds of
vertices, and the bilinear operations for stacking and juxtaposition.
It extends recursively to raw diagrams, then linearly to their spans.
It descends to the quotient exactly when the defining laws hold. This
criterion applies to any specified list of extra recoupling relations.
-/

namespace TYSemigroups.Diagram

universe u v w z

variable {A : Type v} {S : Type u} [Group A] [Semigroup S] [Fintype A]
variable {k : Type w} [Field k] {I : GroupIdeal A S}
variable (H : Word S → Word S → Type z)
variable [∀ U V, AddCommGroup (H U V)] [∀ U V, Module k (H U V)]

/-- The generator images and operations in a prospective target. Identities,
vertex equations, interchange and extra relations are checked by `Respects`. -/
structure Interpretation (I : GroupIdeal A S) (k : Type w) [Field k]
    (H : Word S → Word S → Type z) [∀ U V, AddCommGroup (H U V)] [∀ U V, Module k (H U V)] where
  identity (U) : H U U
  project (x y : Option S) (t : outputs I x y) : H ((Word.one x).append (Word.one y)) (Word.one t.val)
  includeVertex (x y : Option S) (t : outputs I x y) : H (Word.one t.val) ((Word.one x).append (Word.one y))
  stack {U V W} : H U V →ₗ[k] H V W →ₗ[k] H U W
  juxtapose {U V U' V'} : H U V →ₗ[k] H U' V' →ₗ[k] H (U.append U') (V.append V')

namespace Interpretation

variable {H} (E : Interpretation I k H)

/-- Evaluate by structural recursion on the original typed diagram. -/
def onRaw : {U V : Word S} → Raw I U V → H U V
  | _, _, .id U => E.identity U
  | _, _, .proj x y t => E.project x y t
  | _, _, .incl x y t => E.includeVertex x y t
  | _, _, .comp f g => E.stack (onRaw f) (onRaw g)
  | _, _, .tensor f g => E.juxtapose (onRaw f) (onRaw g)

/-- Linear extension of the interpretation of raw diagrams. -/
noncomputable def onLinear {U V : Word S} : Linear (I := I) k U V →ₗ[k] H U V :=
  Finsupp.linearCombination k E.onRaw

@[simp] theorem onLinear_atom {U V} (f : Raw I U V) : E.onLinear (atom k f) = E.onRaw f := by
  simp [onLinear, atom]

/-- A bilinear map on two free spaces is determined on pairs of generating diagrams. -/
private theorem ext₂ {X Y Z : Type*} [AddCommGroup Z] [Module k Z]
    {B D : (X →₀ k) →ₗ[k] (Y →₀ k) →ₗ[k] Z}
    (h : ∀ x y, B (Finsupp.single x 1) (Finsupp.single y 1) =
      D (Finsupp.single x 1) (Finsupp.single y 1)) : B = D :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
    Finsupp.lhom_ext' fun y => LinearMap.ext_ring (h x y)

theorem onLinear_comp {U V W} (f : Linear (I := I) k U V) (g : Linear (I := I) k V W) :
    E.onLinear (comp k f g) = E.stack (E.onLinear f) (E.onLinear g) := by
  have h : (comp (I := I) k (U := U) (V := V) (W := W)).compr₂ E.onLinear =
      E.stack.compl₁₂ E.onLinear E.onLinear := by
    apply ext₂
    intro a b
    change E.onLinear (comp k (atom k a) (atom k b)) = E.stack (E.onLinear (atom k a)) (E.onLinear (atom k b))
    simp [onRaw]
  exact DFunLike.congr_fun (DFunLike.congr_fun h f) g

theorem onLinear_tensor {U V U' V'} (f : Linear (I := I) k U V) (g : Linear (I := I) k U' V') :
    E.onLinear (tensor k f g) = E.juxtapose (E.onLinear f) (E.onLinear g) := by
  have h : (tensor (I := I) k (U := U) (V := V) (U' := U') (V' := V')).compr₂ E.onLinear =
      E.juxtapose.compl₁₂ E.onLinear E.onLinear := by
    apply ext₂
    intro a b
    change E.onLinear (tensor k (atom k a) (atom k b)) =
      E.juxtapose (E.onLinear (atom k a)) (E.onLinear (atom k b))
    simp [onRaw]
  exact DFunLike.congr_fun (DFunLike.congr_fun h f) g

/-- Only the defining parallel equations must be checked on a model. -/
def Respects (R : Relations I k) : Prop :=
  ∀ {U V} {f g : Linear (I := I) k U V}, Law R f g → E.onLinear f = E.onLinear g

variable {R : Relations I k}

/-- Every planar and linear consequence of the generator relations evaluates to zero. -/
theorem zero_of_killed (h : E.Respects R) {U V} {f : Linear (I := I) k U V} (hf : Killed R f) :
    E.onLinear f = 0 := by
  induction hf with
  | law rel => rw [map_sub, h rel, sub_self]
  | zero => exact map_zero _
  | add _ _ ih ig => rw [map_add, ih, ig, add_zero]
  | smul a _ ih => rw [map_smul, ih, smul_zero]
  | post _ _ ih => simp [E.onLinear_comp, ih]
  | pre _ _ ih => simp [E.onLinear_comp, ih]
  | tensorLeft _ _ ih => simp [E.onLinear_tensor, ih]
  | tensorRight _ _ ih => simp [E.onLinear_tensor, ih]

/-- The induced linear map out of the concrete quotient of diagram syntax. -/
noncomputable def descend (h : E.Respects R) (U V : Word S) : Hom R U V →ₗ[k] H U V :=
  (relationSpace R U V).liftQ E.onLinear (fun _ hf => E.zero_of_killed h hf)

@[simp] theorem descend_mk (h : E.Respects R) {U V} (f : Linear (I := I) k U V) :
    E.descend h U V (Submodule.Quotient.mk f) = E.onLinear f := rfl

@[simp] theorem descend_ofRaw (h : E.Respects R) {U V} (f : Raw I U V) :
    E.descend h U V (ofRaw R f) = E.onRaw f :=
  E.onLinear_atom f

theorem descend_comp (h : E.Respects R) {U V W} (f : Hom R U V) (g : Hom R V W) :
    E.descend h U W (compQ R f g) = E.stack (E.descend h U V f) (E.descend h V W g) := by
  refine Submodule.Quotient.induction_on _ f (fun a => ?_)
  refine Submodule.Quotient.induction_on _ g (fun b => ?_)
  exact E.onLinear_comp a b

theorem descend_tensor (h : E.Respects R) {U V U' V'} (f : Hom R U V) (g : Hom R U' V') :
    E.descend h _ _ (tensorQ R f g) = E.juxtapose (E.descend h U V f) (E.descend h U' V' g) := by
  refine Submodule.Quotient.induction_on _ f (fun a => ?_)
  refine Submodule.Quotient.induction_on _ g (fun b => ?_)
  exact E.onLinear_tensor a b

/-- The values on raw diagrams uniquely specify the linear evaluation on the quotient. -/
theorem descend_unique (h : E.Respects R) {U V} (F : Hom R U V →ₗ[k] H U V)
    (agree : ∀ a : Raw I U V, F (Submodule.Quotient.mk (atom k a)) = E.onRaw a) :
    F = E.descend h U V := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  intro a
  apply LinearMap.ext_ring
  change F (Submodule.Quotient.mk (atom k a)) = E.onLinear (atom k a)
  rw [E.onLinear_atom, agree]

/-- Conversely, any such factorization forces the original generator relations. -/
theorem respects_iff_factors : E.Respects R ↔
    ∃ F : ∀ U V, Hom R U V →ₗ[k] H U V,
      ∀ U V (f : Linear (I := I) k U V), F U V (Submodule.Quotient.mk f) = E.onLinear f := by
  constructor
  · intro h
    exact ⟨E.descend h, fun _ _ _ => rfl⟩
  · rintro ⟨F, hF⟩ U V f g h
    rw [← hF, ← hF, law_eq R h]

end Interpretation
end TYSemigroups.Diagram
