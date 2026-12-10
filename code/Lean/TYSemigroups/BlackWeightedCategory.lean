import TYSemigroups.BlackWeightedQuotient
import TYSemigroups.BlackPresentationLinear
/-! # The category with the original weighted quotient Hom-spaces -/
open CategoryTheory
namespace TYSemigroups.BlackPresentation.Weighted
noncomputable section
variable {S k : Type*} [Semigroup S] [Field k]
variable (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)

@[ext] structure Object where
  word : Word S
  marker : hω = hω := rfl

def normal (U : Object ω hω) : LinearWord S k := ⟨U.word⟩
local notation "K" => homEquivRoutes ω hω

private abbrev readHom (U V : Object ω hω) (f : Hom ω U.word V.word) : normal ω hω U ⟶ normal ω hω V :=
  K U.word V.word f

instance : Category (Object ω hω) where
  Hom U V := Hom ω U.word V.word
  id U := (K _ _).symm (𝟙 (normal ω hω U))
  comp {U V W} f g := (K _ _).symm (readHom ω hω U V f ≫ readHom ω hω V W g)
  id_comp {U V} f := by apply (K _ _).injective; simp [readHom]
  comp_id {U V} f := by apply (K _ _).injective; simp [readHom]
  assoc {U V W X} f g h := by apply (K _ _).injective; simp [readHom, Category.assoc]

def coordinateFunctor : Object ω hω ⥤ LinearWord S k where
  obj := normal ω hω
  map {U V} := readHom ω hω U V
  map_comp _ _ := (K _ _).apply_symm_apply _
  map_id _ := (K _ _).apply_symm_apply _

instance : (coordinateFunctor ω hω).Full where
  map_surjective f := (K _ _).surjective f
instance : (coordinateFunctor ω hω).Faithful where
  map_injective := fun h => (K _ _).injective h
instance : (coordinateFunctor ω hω).EssSurj where
  mem_essImage U := ⟨⟨U.word,rfl⟩, ⟨Iso.refl _⟩⟩
instance : (coordinateFunctor ω hω).IsEquivalence where

local notation "F" => coordinateFunctor ω hω

local instance homGroup (U V : Object ω hω) : AddCommGroup (U ⟶ V) :=
  inferInstanceAs (AddCommGroup (Hom ω U.word V.word))
private theorem read_add {U V : Object ω hω} (f g : U ⟶ V) : (F).map (f+g) = (F).map f + (F).map g :=
  (K _ _).map_add _ _
instance : Preadditive (Object ω hω) where
  homGroup := homGroup ω hω
  add_comp _ _ _ f g j := (F).map_injective (by simp only [Functor.map_comp,read_add,Preadditive.add_comp])
  comp_add _ _ _ f g j := (F).map_injective (by simp only [Functor.map_comp,read_add,Preadditive.comp_add])

local instance homMod (U V : Object ω hω) : Module k (U ⟶ V) :=
  inferInstanceAs (Module k (Hom ω U.word V.word))

private theorem read_smul {U V : Object ω hω} (c : k) (f : U ⟶ V) : (F).map (c • f) = c • (F).map f :=
  (K _ _).map_smul _ _

instance : Linear k (Object ω hω) where
  homModule := homMod ω hω
  smul_comp _ _ _ c f g := (F).map_injective (by simp only [Functor.map_comp,read_smul,Linear.smul_comp])
  comp_smul _ _ _ f c g := (F).map_injective (by simp only [Functor.map_comp,read_smul,Linear.comp_smul])

instance : (F).Additive where map_add := by intros; apply LinearEquiv.map_add
instance : (F).Linear k where map_smul := by intros; apply LinearEquiv.map_smul

def evaluation := F ⋙ BlackPresentation.evaluation k
instance : (evaluation ω hω).IsEquivalence := inferInstanceAs (F ⋙ BlackPresentation.evaluation k).IsEquivalence
instance : (evaluation ω hω).Additive := inferInstanceAs (F ⋙ BlackPresentation.evaluation k).Additive
instance : (evaluation ω hω).Linear k := inferInstanceAs ((F ⋙ BlackPresentation.evaluation k).Linear k)

@[simp] theorem evaluation_diagram (U V : Object ω hω) (p : Walk U.word V.word) :
    ((evaluation ω hω).map (X:=U) (Y:=V) (diagram ω p)).val = (weight ω none p : kˣ).val := by
  change total k (K _ _ (diagram ω p)) = _
  rw [homEquivRoutes_diagram,total_single]

theorem stack_diagram (U V W : Object ω hω) (f : Walk U.word V.word) (g : Walk V.word W.word) :
    @CategoryStruct.comp (Object ω hω) _ U V W (diagram ω f) (diagram ω g) = diagram ω (f.append g) := by
  apply (evaluation ω hω).map_injective
  apply Subtype.ext
  rw [Functor.map_comp,BlackGraded.Line.scalar_comp,evaluation_diagram,evaluation_diagram,evaluation_diagram,append_weight,Units.val_mul]

end
end TYSemigroups.BlackPresentation.Weighted
