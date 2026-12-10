import TYSemigroups.SemigroupalInverse

/-! Natural crossings and the two hexagons for a semigroupal category.
No tensor unit is needed. -/
open CategoryTheory
namespace TYSemigroups.Semigroupal

variable {C D : Type*} [Category C] [Category D] (P : Semigroupal C)

@[simps] def tensorCongr {X Y X' Y' : C} (f : X ≅ X') (g : Y ≅ Y') :
    P.tensor X Y ≅ P.tensor X' Y' where
  hom := P.tensorMap f.hom g.hom
  inv := P.tensorMap f.inv g.inv
  hom_inv_id := by rw [← P.tensor_comp]; simp [P.tensor_id]
  inv_hom_id := by rw [← P.tensor_comp]; simp [P.tensor_id]

@[ext] structure Crossing where
  app : ∀ X Y, P.tensor X Y ≅ P.tensor Y X
  natural : ∀ {X Y X' Y'} (f : X ⟶ X') (g : Y ⟶ Y'),
    P.tensorMap f g ≫ (app X' Y').hom = (app X Y).hom ≫ P.tensorMap g f

variable {P}

def Crossing.reverse (c : P.Crossing) : P.Crossing where
  app X Y := (c.app Y X).symm
  natural f g := by
    apply (cancel_epi (c.app _ _).hom).mp
    simp only [Iso.symm_hom, Iso.hom_inv_id_assoc]
    rw [← reassoc_of% c.natural g f, Iso.hom_inv_id, Category.comp_id]

def Crossing.Hexagon (c : P.Crossing) : Prop := ∀ X Y Z,
  (P.assocIso X Y Z).hom ≫ (c.app X (P.tensor Y Z)).hom ≫ (P.assocIso Y Z X).hom =
    P.tensorMap (c.app X Y).hom (𝟙 Z) ≫ (P.assocIso Y X Z).hom ≫
      P.tensorMap (𝟙 Y) (c.app X Z).hom

/-- Reversing the crossing converts the second hexagon into the first.
The equivalent usual expression has inverse associators on both sides. -/
theorem Crossing.reverse_hexagon_iff (c : P.Crossing) :
    c.reverse.Hexagon ↔ ∀ X Y Z,
    (P.assocIso X Y Z).inv ≫ (c.app (P.tensor X Y) Z).hom ≫ (P.assocIso Z X Y).inv =
      P.tensorMap (𝟙 X) (c.app Y Z).hom ≫ (P.assocIso X Z Y).inv ≫
        P.tensorMap (c.app X Z).hom (𝟙 Y) := by
  have key (X Y Z : C) :
      ((P.assocIso Z X Y) ≪≫ (c.app (P.tensor X Y) Z).symm ≪≫ (P.assocIso X Y Z)) =
        (P.tensorCongr (c.app X Z).symm (Iso.refl Y) ≪≫ P.assocIso X Z Y ≪≫
          P.tensorCongr (Iso.refl X) (c.app Y Z).symm) ↔
      ((P.assocIso Z X Y) ≪≫ (c.app (P.tensor X Y) Z).symm ≪≫ (P.assocIso X Y Z)).symm =
        (P.tensorCongr (c.app X Z).symm (Iso.refl Y) ≪≫ P.assocIso X Z Y ≪≫
          P.tensorCongr (Iso.refl X) (c.app Y Z).symm).symm := by
    constructor <;> intro e
    · rw [e]
    · exact congrArg Iso.symm e
  constructor
  · intro h X Y Z
    have e := (key X Y Z).mp (Iso.ext (h Z X Y))
    simpa [Category.assoc] using congrArg Iso.hom e
  · intro h Z X Y
    apply congrArg Iso.hom ((key X Y Z).mpr ?_)
    apply Iso.ext
    simpa [Category.assoc] using h X Y Z

@[ext] structure Braiding (P : Semigroupal C) extends P.Crossing where
  hexagon : toCrossing.Hexagon
  reverse_hexagon : toCrossing.reverse.Hexagon

variable {Q : Semigroupal D} (E : P.Equivalence Q)

local notation "F" => E.underlying.functor
local notation "μ" => E.comparison.μ

/-- The crossing on diagrams is a preimage under the fully faithful functor,
with the tensor comparisons on its two boundaries. -/
noncomputable def Equivalence.pullCrossing (c : Q.Crossing) : P.Crossing where
  app X Y := (F).preimageIso ((μ X Y).symm ≪≫ c.app ((F).obj X) ((F).obj Y) ≪≫ μ Y X)
  natural {X Y X' Y'} f g := by
    apply (F).map_injective
    apply (cancel_epi (μ X Y).hom).mp
    simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
      Iso.hom_inv_id_assoc]
    rw [← Category.assoc, E.comparison.natural, Category.assoc, Iso.hom_inv_id_assoc,
      reassoc_of% c.natural]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, E.comparison.natural]

private def boundary {U V : C} {X Y : D} (a : (F).obj U ≅ X) (b : (F).obj V ≅ Y) :
    (F).obj (P.tensor U V) ≅ Q.tensor X Y :=
  (μ U V).symm ≪≫ Q.tensorCongr a b

private def Square {U V : C} {X Y : D} (a : (F).obj U ≅ X) (b : (F).obj V ≅ Y)
    (f : U ⟶ V) (g : X ⟶ Y) : Prop := a.hom ≫ g = (F).map f ≫ b.hom

private theorem sq_id {U : C} {X : D} (a : (F).obj U ≅ X) :
    Square E a a (𝟙 U) (𝟙 X) := by simp [Square]

private theorem sq_comp {U V W : C} {X Y Z : D} {a : (F).obj U ≅ X} {b : (F).obj V ≅ Y}
    {d : (F).obj W ≅ Z} {f : U ⟶ V} {g : X ⟶ Y} {f' : V ⟶ W} {g' : Y ⟶ Z}
    (h : Square E a b f g) (h' : Square E b d f' g') :
    Square E a d (f ≫ f') (g ≫ g') := by
  unfold Square at *
  rw [Functor.map_comp, ← Category.assoc, h, Category.assoc, h', Category.assoc]

private theorem sq_tensor {U U' V V' : C} {X X' Y Y' : D}
    {a : (F).obj U ≅ X} {b : (F).obj V ≅ Y} {a' : (F).obj U' ≅ X'} {b' : (F).obj V' ≅ Y'}
    {f : U ⟶ U'} {g : X ⟶ X'} {f' : V ⟶ V'} {g' : Y ⟶ Y'}
    (h : Square E a a' f g) (h' : Square E b b' f' g') :
    Square E (boundary E a b) (boundary E a' b') (P.tensorMap f f') (Q.tensorMap g g') := by
  unfold Square at *
  apply (cancel_epi (μ U V).hom).mp
  simp only [boundary, Iso.trans_hom, Iso.symm_hom, tensorCongr_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [← Category.assoc, E.comparison.natural, Category.assoc, Iso.hom_inv_id_assoc,
    ← Q.tensor_comp, ← Q.tensor_comp, h, h']

private theorem sq_cross (c : Q.Crossing) {U V : C} {X Y : D}
    (a : (F).obj U ≅ X) (b : (F).obj V ≅ Y) :
    Square E (boundary E a b) (boundary E b a) ((E.pullCrossing c).app U V).hom
      (c.app X Y).hom := by
  simp only [Square, boundary, Equivalence.pullCrossing, Functor.preimageIso_hom, Functor.map_preimage,
    Iso.trans_hom, Iso.symm_hom, tensorCongr_hom, Category.assoc, Iso.hom_inv_id_assoc, c.natural]

private theorem sq_assoc {U V W : C} {X Y Z : D}
    (a : (F).obj U ≅ X) (b : (F).obj V ≅ Y) (d : (F).obj W ≅ Z) :
    Square E (boundary E (boundary E a b) d) (boundary E a (boundary E b d))
      (P.assocIso U V W).hom (Q.assocIso X Y Z).hom := by
  unfold Square
  apply (cancel_epi (μ (P.tensor U V) W).hom).mp
  apply (cancel_epi (Q.tensorCongr (μ U V) (Iso.refl ((F).obj W))).hom).mp
  simp only [boundary, tensorCongr_hom, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← Q.tensor_comp]
  simp only [Category.id_comp, Iso.hom_inv_id_assoc]
  rw [reassoc_of% E.comparison.assoc]
  simp only [Iso.hom_inv_id_assoc]
  rw [← Q.tensor_comp]
  simp only [Category.id_comp, Iso.hom_inv_id_assoc]
  exact Q.assoc_natural _ _ _

theorem Equivalence.pullCrossing_hexagon (c : Q.Crossing) (h : c.Hexagon) :
    (E.pullCrossing c).Hexagon := by
  intro U V W
  let a := Iso.refl ((F).obj U)
  let b := Iso.refl ((F).obj V)
  let d := Iso.refl ((F).obj W)
  have lhs := sq_comp E (sq_assoc E a b d) (sq_comp E (sq_cross E c a (boundary E b d)) (sq_assoc E b d a))
  have rhs := sq_comp E (sq_tensor E (sq_cross E c a b) (sq_id E d))
    (sq_comp E (sq_assoc E b a d) (sq_tensor E (sq_id E b) (sq_cross E c a d)))
  unfold Square at lhs rhs
  rw [h] at lhs
  apply (F).map_injective
  exact (cancel_mono _).mp (lhs.symm.trans rhs)

theorem Equivalence.pullCrossing_reverse (c : Q.Crossing) :
    (E.pullCrossing c).reverse = E.pullCrossing c.reverse := by
  apply Crossing.ext
  funext X Y
  apply Iso.ext
  apply (F).map_injective
  simp [Crossing.reverse, Equivalence.pullCrossing]

noncomputable def Equivalence.pullBraiding (c : Q.Braiding) : P.Braiding where
  toCrossing := E.pullCrossing c.toCrossing
  hexagon := E.pullCrossing_hexagon _ c.hexagon
  reverse_hexagon := by rw [E.pullCrossing_reverse]; exact E.pullCrossing_hexagon _ c.reverse_hexagon

end TYSemigroups.Semigroupal
