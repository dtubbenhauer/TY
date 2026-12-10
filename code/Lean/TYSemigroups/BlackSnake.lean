import TYSemigroups.GlobalRecoupling
import TYSemigroups.MixedVertices

/-! Black duals. The all-black recoupling row identifies the two composites
of multiplication vertices. For an inverse pair, cancelling their inverses
on the outer ends of this square gives both snakes. -/

namespace TYSemigroups.Diagram

open CategoryTheory

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ
local notation "B" s => Object.mk (R := D) (Word.one (some s))

/-- The two black trivalent vertices at a specified product label. -/
noncomputable def blackProductIso (x y t : S) (h : x * y = t) :
    wordTensor D (B x) (B y) ≅ B t :=
  uniqueOutputIso D _ _ _ (by simp [outputs, FusionRules.simple, h])

/-- The all-black row of (5B.2), allowing equalities of all three product
labels. In particular neither intermediate has to be written syntactically
as a product. -/
theorem blackProduct_associative (x y z l r t : S)
    (hl : x*y=l) (hr : y*z=r) (ht : l*z=t) :
    (diagramTensorIso D (blackProductIso I χ x y l hl) (Iso.refl (B z))).hom ≫
        (blackProductIso I χ l z t ht).hom =
    (diagramTensorIso D (Iso.refl (B x)) (blackProductIso I χ y z r hr)).hom ≫
        (blackProductIso I χ x r t (by rw [← hr, ← mul_assoc, hl, ht])).hom := by
  subst l r t
  let v (a b c : S) (h : a*b=c) : outputs I (some a) (some b) :=
    ⟨some c, by simp [outputs, FusionRules.simple,h]⟩
  change compQ D (tensorQ D (ofRaw D (.proj _ _ (v x y _ rfl))) (ofRaw D (.id (.one (some z)))))
      (ofRaw D (.proj _ _ (v (x*y) z _ rfl))) =
    compQ D (tensorQ D (ofRaw D (.id (.one (some x)))) (ofRaw D (.proj _ _ (v y z _ rfl))))
      (ofRaw D (.proj _ _ (v x (y*z) _ (mul_assoc x y z).symm)))
  simp only [tensorQ_ofRaw, compQ_ofRaw]
  exact recoupling_eq I χ τ (.bbb x y z)

theorem cancel_fusion_square {C : Type*} [Category C] {T L R X : C}
    (p : T ≅ L) (q : T ≅ R) (l : L ≅ X) (r : R ≅ X)
    (h : p.hom ≫ l.hom = q.hom ≫ r.hom) :
    p.inv ≫ q.hom = l.hom ≫ r.inv := by
  apply (cancel_epi p.hom).mp
  apply (cancel_mono r.hom).mp
  simpa using h.symm

/-- The bend of three black strands through a common product label. All
morphisms are the projections, splittings and their juxtapositions. -/
theorem blackSnake (x y e : S) (hxy : x*y=e) (hyx : y*x=e)
    (hl : e*x=x) (hr : x*e=x) :
    (diagramTensorIso D (blackProductIso I χ x y e hxy) (Iso.refl (B x))).inv ≫
      (diagramTensorIso D (Iso.refl (B x)) (blackProductIso I χ y x e hyx)).hom =
    (blackProductIso I χ e x x hl).hom ≫ (blackProductIso I χ x e x hr).inv := by
  apply cancel_fusion_square
  exact blackProduct_associative I χ x y x e e x hxy hyx hl

/-- The other bend, with the cap and cup on opposite ends. -/
theorem blackSnake_reverse (x y e : S) (hxy : x*y=e) (hyx : y*x=e)
    (hl : e*y=y) (hr : y*e=y) :
    (diagramTensorIso D (Iso.refl (B y)) (blackProductIso I χ x y e hxy)).inv ≫
      (diagramTensorIso D (blackProductIso I χ y x e hyx) (Iso.refl (B y))).hom =
    (blackProductIso I χ y e y hr).hom ≫ (blackProductIso I χ e y y hl).inv := by
  apply cancel_fusion_square
  exact (blackProduct_associative I χ y x y e e y hyx hxy hl).symm

omit [Fintype A] in
private theorem localPair_product (a : A) : I.incl a * I.incl a⁻¹ = I.localUnit := by
  rw [← I.incl.map_mul, mul_inv_cancel]
  rfl

omit [Fintype A] in
private theorem localPair_inv_product (a : A) : I.incl a⁻¹ * I.incl a = I.localUnit := by
  rw [← I.incl.map_mul, inv_mul_cancel]
  rfl

/-- The cup (7B.1) at a black ideal label is the splitting at the
local identity. Its inverse is the fusion projection in the same order. -/
noncomputable def localBlackFusion (a : A) :=
  blackProductIso I χ (τ := τ) (I.incl a) (I.incl a⁻¹) I.localUnit (localPair_product I a)

/-- The cap fuses the inverse-labelled pair in the opposite order. -/
noncomputable def localBlackEvaluation (a : A) :=
  blackProductIso I χ (τ := τ) (I.incl a⁻¹) (I.incl a) I.localUnit (localPair_inv_product I a)

/-- Both black snakes in the actual local diagram quotient of any ambient
semigroup. The right sides are exactly the contractions of the local unit
at one end and its insertion at the other. Rebracketing triple singleton
words is definitionally the identity. -/
theorem localBlackSnakes (a : A) :
    ((diagramTensorIso D (localBlackFusion I χ a) (Iso.refl (B (I.incl a)))).inv ≫
       (diagramTensorIso D (Iso.refl (B (I.incl a))) (localBlackEvaluation I χ a)).hom =
     (blackProductIso I χ _ _ _ (I.localUnit_mul_incl a)).hom ≫
       (blackProductIso I χ _ _ _ (I.incl_mul_localUnit a)).inv) ∧
    ((diagramTensorIso D (Iso.refl (B (I.incl a⁻¹))) (localBlackFusion I χ a)).inv ≫
       (diagramTensorIso D (localBlackEvaluation I χ a) (Iso.refl (B (I.incl a⁻¹)))).hom =
     (blackProductIso I χ _ _ _ (I.incl_mul_localUnit a⁻¹)).hom ≫
       (blackProductIso I χ _ _ _ (I.localUnit_mul_incl a⁻¹)).inv) :=
  ⟨blackSnake I χ _ _ _ _ _ _ _, blackSnake_reverse I χ _ _ _ _ _ _ _⟩

end TYSemigroups.Diagram
