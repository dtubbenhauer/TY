import TYSemigroups.BlackWeightedCategory
import TYSemigroups.BlackPresentationTensor
import TYSemigroups.EmbeddedLocalCoherence

/-! # Theorem 2D.5 on the original positive ω-weighted diagram quotient

The Hom-spaces use the span of the context-closed, weighted local relations.
The linear coordinate functor is the proven comb equivalence on each Hom. -/
open CategoryTheory
namespace TYSemigroups.BlackPresentation.Weighted
noncomputable section
variable {S k : Type*} [Semigroup S] [Field k]
variable (ω : S → S → S → kˣ) (hω : BlackCocycle.IsCocycle ω)
local notation "F" => coordinateFunctor ω hω
local notation "Q" => wordSemigroupal ω hω
local notation "Obj" => Object ω hω

def joined (U V : Obj) : Obj := ⟨U.word.join V.word,rfl⟩

def horizontal {U U' V V' : Obj} (f : U ⟶ U') (g : V ⟶ V') : joined ω hω U V ⟶ joined ω hω U' V' :=
  (F).preimage ((Q).tensorMap ((F).map f) ((F).map g))

theorem horizontal_map {U U' V V' : Obj} (f : U ⟶ U') (g : V ⟶ V') :
    (F).map (horizontal ω hω f g) = (Q).tensorMap ((F).map f) ((F).map g) :=
  (F).map_preimage _

def assocIso (U V W : Obj) : joined ω hω (joined ω hω U V) W ≅ joined ω hω U (joined ω hω V W) :=
  eqToIso (Object.ext (Word.join_assoc U.word V.word W.word))

theorem assoc_map (U V W : Obj) : (F).map (assocIso ω hω U V W).hom =
    ((Q).assocIso ((F).obj U) ((F).obj V) ((F).obj W)).hom := by
  simp only [assocIso, eqToIso.hom, eqToHom_map, wordSemigroupal,tensorAssoc]

/-- Concatenation on the category of nonempty words over the original quotient. -/
def wordCategory : Semigroupal Obj where
  tensor := joined ω hω
  tensorMap := horizontal ω hω
  tensor_id U V := (F).map_injective (by simp only [horizontal_map,(F).map_id,(Q).tensor_id]; rfl)
  tensor_comp f g h j := (F).map_injective (by simp only [(F).map_comp,horizontal_map]; apply (Q).tensor_comp)
  assocIso := assocIso ω hω
  assoc_natural f g h := (F).map_injective (by simp only [(F).map_comp,horizontal_map,assoc_map]; apply (Q).assoc_natural)
  pentagon U V W X := (F).map_injective (by
    simp only [(F).map_comp,horizontal_map,assoc_map,(F).map_id]; exact (Q).pentagon ((F).obj U) ((F).obj V) ((F).obj W) ((F).obj X))

/-- In normalized coordinates, the word boundary is literally the same. -/
def coordinateComparison : (wordCategory ω hω).Comparison (Q) (F) where
  μ _ _ := Iso.refl _
  natural f g := by simpa only [Iso.refl_hom,Category.id_comp,Category.comp_id] using horizontal_map ω hω f g
  assoc U V W := by
    simp only [Iso.refl_hom, (Q).tensor_id, Category.id_comp,Category.comp_id]
    exact assoc_map ω hω U V W

def evaluationEquivalence : (wordCategory ω hω).Equivalence (BlackGraded.Line.semigroupal ω hω) :=
  ⟨(evaluation ω hω).asEquivalence,(coordinateComparison ω hω).comp (wordComparison ω hω)⟩

set_option maxHeartbeats 700000 in
theorem tensorBiadditive : (wordCategory ω hω).Biadditive where
  zero_left f := (F).map_injective (by
    change (F).map (horizontal ω hω _ _) = _; rw [horizontal_map,(F).map_zero,(F).map_zero]
    apply (tensor_biadditive ω hω).zero_left)
  zero_right f := (F).map_injective (by
    change (F).map (horizontal ω hω _ _) = _; rw [horizontal_map,(F).map_zero,(F).map_zero]
    apply (tensor_biadditive ω hω).zero_right)
  add_left f f' g := (F).map_injective (by
    change (F).map (horizontal ω hω (f+f') g) = (F).map (horizontal ω hω f g + horizontal ω hω f' g)
    rw [horizontal_map, (F).map_add (f := f) (g := f'), (F).map_add (f := horizontal ω hω f g) (g := horizontal ω hω f' g), horizontal_map,horizontal_map]; exact (tensor_biadditive ω hω).add_left ((F).map f) ((F).map f') ((F).map g))
  add_right f g g' := (F).map_injective (by
    change (F).map (horizontal ω hω f (g+g')) = (F).map (horizontal ω hω f g + horizontal ω hω f g')
    rw [horizontal_map, (F).map_add (f := g) (g := g'), (F).map_add (f := horizontal ω hω f g) (g := horizontal ω hω f g'), horizontal_map,horizontal_map]; exact (tensor_biadditive ω hω).add_right ((F).map f) ((F).map g) ((F).map g'))

/-- The actual linear strong semigroupal equivalence of additive categories
(2D.5), for every semigroup and every field-valued black cocycle. -/
def positivePresentationEquivalence :
    ((wordCategory ω hω).onSums (tensorBiadditive ω hω)).Equivalence (BlackGraded.semigroupal ω hω) := by
  let E := evaluationEquivalence ω hω
  letI : E.underlying.functor.Additive := inferInstanceAs (evaluation ω hω).Additive
  exact E.onSums _ _

instance positivePresentationLinear :
    (positivePresentationEquivalence ω hω).underlying.functor.Linear k :=
  inferInstanceAs ((Semigroupal.entryFunctor (evaluation ω hω)).Linear k)

end
end TYSemigroups.BlackPresentation.Weighted
