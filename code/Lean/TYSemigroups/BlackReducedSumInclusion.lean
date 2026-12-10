import TYSemigroups.BlackReducedInclusion
import TYSemigroups.BlackReducedSums
import TYSemigroups.ErasedMonoidalConstraints

/-! # Finite sums in the reduced black subcalculus (5D.6) -/
open CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace TYSemigroups.Diagram.BlackStrands
open BlackPresentation Semigroupal
noncomputable section
variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [hτ : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "H" => hτ.out
local notation "D" => globalRelations I χ τ
local notation "ω" => (1 : S → S → S → kˣ)
local notation "hω" => trivialCocycle (S := S) (k := k)
local notation "C₀" => Reduced.Object ω hω
local notation "C₁" => ErasedWord.Object D
local notation "F" => reducedInclusion I χ (τ:=τ)
local instance : MonoidalCategory C₀ := Reduced.monoidal ω hω trivialNormalized
local instance : MonoidalCategory C₁ := ErasedWord.monoidal I χ H
local instance : MonoidalCategory (Mat_ C₀) := Reduced.additiveMonoidalCategory ω hω trivialNormalized
local instance : MonoidalCategory (Mat_ C₁) := ErasedWord.additiveMonoidalCategory I χ H

private theorem whisker_sum {C : Type*} [Category C] [Preadditive C] {X Y Z W : C}
    (p : X ⟶ Y) (f g : Y ⟶ Z) (q : Z ⟶ W) :
    p ≫ (f+g) ≫ q = (p ≫ f ≫ q) + (p ≫ g ≫ q) := by simp

private theorem redBiadditive : (ofMonoidal C₁).Biadditive where
  zero_left {U V W Z} g := by
    change ErasedWord.tensorHom D (U:=U.word) (V:=V.word) (X:=W.word) (Y:=Z.word) 0 g = 0
    simp [ErasedWord.tensorHom]
  zero_right {U V W Z} f := by
    change ErasedWord.tensorHom D (U:=U.word) (V:=V.word) (X:=W.word) (Y:=Z.word) f 0 = 0
    simp [ErasedWord.tensorHom]
  add_left {U V W Z} f g h := by
    let m := ErasedWord.tensorHom D (U:=U.word) (V:=V.word) (X:=W.word) (Y:=Z.word)
    change m (f+g) h = m f h + m g h
    simp only [m, ErasedWord.tensorHom, map_add, LinearMap.add_apply, Preadditive.add_comp, Preadditive.comp_add]
    exact whisker_sum _ _ _ _
  add_right {U V W Z} f g h := by
    let m := ErasedWord.tensorHom D (U:=U.word) (V:=V.word) (X:=W.word) (Y:=Z.word)
    change m f (g+h) = m f g + m f h
    simp only [m, ErasedWord.tensorHom, map_add, Preadditive.add_comp, Preadditive.comp_add]
    exact whisker_sum _ _ _ _

private theorem targetAssoc (U V W : Mat_ C₁) :
    ((ofMonoidal C₁).onSums (redBiadditive I χ (τ:=τ))).assocIso U V W = α_ U V W := by
  rw [ErasedWord.monoidal_associator_eq I χ H]
  apply Iso.ext
  apply MatTensor.permute_ext
  intro i
  exact ErasedWord.monoidal_associator I χ H _ _ _

abbrev reducedSumInclusion : Mat_ C₀ ⥤ Mat_ C₁ := entryFunctor (F)

include hτ in
theorem reducedSum_fullyFaithful :
    (reducedSumInclusion I χ (τ:=τ)).Full ∧ (reducedSumInclusion I χ (τ:=τ)).Faithful := by
  obtain ⟨hf,hg⟩ := reducedInclusion_fullyFaithful I χ H
  exact ⟨inferInstance, inferInstance⟩

/-- The word comparison acts entrywise on arbitrary finite sums, including
the biproduct with zero summands. -/
def reducedSumInclusionMonoidal : (reducedSumInclusion I χ (τ:=τ)).Monoidal := by
  letI := reducedInclusionMonoidal I χ H
  let w : (ofMonoidal C₀).Comparison (ofMonoidal C₁) (F) := {
    μ := Functor.Monoidal.μIso (F)
    natural f g := (Functor.LaxMonoidal.μ_natural (F) f g).symm
    assoc X Y Z := by simpa only [ofMonoidal,Functor.Monoidal.μIso_hom,tensorHom_id,id_tensorHom] using
      Functor.LaxMonoidal.associativity (F) X Y Z }
  let s := w.onSums (Reduced.tensorBiadditive ω hω trivialNormalized) (redBiadditive I χ (τ:=τ))
  let c : (ofMonoidal (Mat_ C₀)).Comparison (ofMonoidal (Mat_ C₁)) (reducedSumInclusion I χ) := {
    μ := s.μ
    natural := s.natural
    assoc X Y Z := by
      have e := s.assoc X Y Z
      rw [targetAssoc I χ (τ:=τ)] at e
      exact e }
  exact (c.withUnit (Iso.refl _)).toMonoidal

end
end TYSemigroups.Diagram.BlackStrands
