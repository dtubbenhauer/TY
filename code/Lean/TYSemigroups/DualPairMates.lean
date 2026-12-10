import TYSemigroups.TensorExactPairing

/-! Cap identities for morphisms between two specified exact pairings.
The duals on the two sides may be different choices for the same object. -/
open CategoryTheory MonoidalCategory ExactPairing
namespace TYSemigroups.Pivotal

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The two maps agree after bending across the specified caps. -/
def Slides {X X' Y Y' : C} (p : ExactPairing X X') (q : ExactPairing Y Y')
    (f : X ⟶ Y) (u : Y' ⟶ X') : Prop :=
  u ▷ X ≫ p.evaluation' = Y' ◁ f ≫ q.evaluation'

/-- Take a mate using the two given dual pairs. -/
def mate {X X' Y Y' : C} (p : ExactPairing X X') (q : ExactPairing Y Y')
    (f : X ⟶ Y) : Y' ⟶ X' :=
  @rightAdjointMate C _ _ X Y (@HasRightDual.mk C _ _ X X' p) (@HasRightDual.mk C _ _ Y Y' q) f

variable {X X' Y Y' Z Z' : C} {p : ExactPairing X X'} {q : ExactPairing Y Y'}
    {r : ExactPairing Z Z'} {f : X ⟶ Y} {u : Y' ⟶ X'}

theorem Slides.mate (p : ExactPairing X X') (q : ExactPairing Y Y') (f : X ⟶ Y) :
    Slides p q f (Pivotal.mate p q f) :=
  @rightAdjointMate_comp_evaluation C _ _ X Y (@HasRightDual.mk C _ _ X X' p) (@HasRightDual.mk C _ _ Y Y' q) f

theorem Slides.unique (h : Slides p q f u) {v : Y' ⟶ X'} (h' : Slides p q f v) : u = v := by
  letI : HasRightDual X := @HasRightDual.mk C _ _ X X' p
  have e := congrArg (tensorRightHomEquiv Y' X X' (𝟙_ C)) (h.trans h'.symm)
  apply (cancel_mono (λ_ X').inv).1
  exact (tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) u).symm.trans
    (e.trans (tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) v))

theorem Slides.id (p : ExactPairing X X') : Slides p p (𝟙 X) (𝟙 X') := by
  simp [Slides]

theorem Slides.comp (h : Slides p q f u) {g : Y ⟶ Z} {v : Z' ⟶ Y'}
    (j : Slides q r g v) : Slides p r (f ≫ g) (v ≫ u) := by
  dsimp only [Slides] at h j ⊢
  rw [comp_whiskerRight, Category.assoc, h, ← Category.assoc, ← whisker_exchange,
    Category.assoc, j, MonoidalCategory.whiskerLeft_comp, Category.assoc]

theorem mate_comp (p : ExactPairing X X') (q : ExactPairing Y Y') (r : ExactPairing Z Z')
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    mate p r (f ≫ g) = mate q r g ≫ mate p q f :=
  (Slides.mate _ _ _).unique ((Slides.mate _ _ _).comp (Slides.mate _ _ _))

/-- Nest the two caps, matching the reversed ordering on the dual side. -/
abbrev nested {U U' V V' : C} (p : ExactPairing U U') (q : ExactPairing V V') :=
  @tensorExactPairing C _ _ U U' V V' p q

theorem Slides.tensor_right {V V' : C} (t : ExactPairing V V') (h : Slides p q f u) :
    Slides (nested p t) (nested q t) (f ▷ V) (V' ◁ u) := by
  dsimp only [Slides, ExactPairing.evaluation, nested, tensorExactPairing]
  calc
    _ = 𝟙 _ ⊗≫ (V' ◁ (u ▷ X ≫ p.evaluation')) ▷ V ⊗≫ t.evaluation' := by monoidal
    _ = _ := by rw [show u ▷ X ≫ p.evaluation' = Y' ◁ f ≫ q.evaluation' from h]; monoidal

theorem Slides.tensor_left {U U' : C} (t : ExactPairing U U') (h : Slides p q f u) :
    Slides (nested t p) (nested t q) (U ◁ f) (u ▷ U') := by
  dsimp only [Slides, ExactPairing.evaluation, nested, tensorExactPairing]
  calc
    _ = 𝟙 _ ⊗≫ (((u ▷ (U' ⊗ U)) ≫ X' ◁ t.evaluation') ▷ X) ⊗≫ p.evaluation' := by monoidal
    _ = 𝟙 _ ⊗≫ ((Y' ◁ t.evaluation') ▷ X) ⊗≫ (u ▷ X ≫ p.evaluation') := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Y' ◁ ((t.evaluation' ▷ X) ≫ (𝟙_ C) ◁ f)) ⊗≫ q.evaluation' := by
      rw [show u ▷ X ≫ p.evaluation' = Y' ◁ f ≫ q.evaluation' from h]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem Slides.tensor {U U' V V' : C} {t : ExactPairing U U'} {w : ExactPairing V V'}
    {g : U ⟶ V} {v : V' ⟶ U'} (h : Slides p q f u) (j : Slides t w g v) :
    Slides (nested p t) (nested q w) (f ⊗ g) (v ⊗ u) := by
  rw [tensorHom_def, tensorHom_def]
  exact (h.tensor_right t).comp (j.tensor_left q)

theorem Slides.assoc (p : ExactPairing X X') (q : ExactPairing Y Y') (r : ExactPairing Z Z') :
    Slides (nested (nested p q) r) (nested p (nested q r))
      (α_ X Y Z).hom (α_ Z' Y' X').hom := by
  dsimp only [Slides, ExactPairing.evaluation, nested, tensorExactPairing]
  monoidal

abbrev unitPair (C : Type*) [Category C] [MonoidalCategory C] := exactPairingUnit (C := C)

theorem Slides.leftUnitor (p : ExactPairing X X') :
    Slides (nested (unitPair C) p) p (λ_ X).hom (ρ_ X').inv := by
  dsimp only [Slides, ExactPairing.evaluation, nested, tensorExactPairing, ExactPairing.evaluation, unitPair, exactPairingUnit]
  monoidal

theorem Slides.rightUnitor (p : ExactPairing X X') :
    Slides (nested p (unitPair C)) p (ρ_ X).hom (λ_ X').inv := by
  dsimp only [Slides, ExactPairing.evaluation, nested, tensorExactPairing, ExactPairing.evaluation, unitPair, exactPairingUnit]
  monoidal

theorem Slides.leftUnitorInv (p : ExactPairing X X') :
    Slides p (nested (unitPair C) p) (λ_ X).inv (ρ_ X').hom := by
  dsimp only [Slides, ExactPairing.evaluation, nested, tensorExactPairing, ExactPairing.evaluation, unitPair, exactPairingUnit]
  monoidal

theorem Slides.rightUnitorInv (p : ExactPairing X X') :
    Slides p (nested p (unitPair C)) (ρ_ X).inv (λ_ X').hom := by
  dsimp only [Slides, ExactPairing.evaluation, nested, tensorExactPairing, ExactPairing.evaluation, unitPair, exactPairingUnit]
  monoidal

end TYSemigroups.Pivotal
