import TYSemigroups.DualChannels
import TYSemigroups.SimpleAssociatorEntries

/-! Contraction of opposite association trees in positive representatives.
The paper's row is the right channel, its column the left channel. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.DiagramModel
open Diagram Diagram.DualChannels Diagram.ErasedWord
noncomputable section

/-- Contract a left splitting tree with a right fusion tree across the associator. -/
def overlap {C : Type*} [Category C] [MonoidalCategory C] {X Y Z E J T : C}
    (i : T ⟶ E ⊗ Z) (i' : E ⟶ X ⊗ Y) (p : Y ⊗ Z ⟶ J) (p' : X ⊗ J ⟶ T) : T ⟶ T :=
  i ≫ (i' ⊗ 𝟙 Z) ≫ (α_ X Y Z).hom ≫ (𝟙 X ⊗ p) ≫ p'

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "H" => hn.out
local notation "𝒢" => GroupIdeal.whole A
local notation "D" => globalRelations 𝒢 χ τ
local notation "strand₊" x:arg => ErasedWord.pos D (Word.one x)
local instance tyPositiveCoordinatesMon : MonoidalCategory (Diagram.Object D) := positiveMonoidal 𝒢 χ H

theorem positive_overlap {x y z t l r : Option A}
    (h₁ : out x y l) (h₂ : out l z t) (h₃ : out y z r) (h₄ : out x r t) :
    overlap (X := strand₊ x) (Y := strand₊ y) (Z := strand₊ z) (E := strand₊ l) (J := strand₊ r) (T := strand₊ t)
      (splitting χ h₂) (splitting χ h₁) (projection χ h₃) (projection χ h₄) =
      ChannelKernels.forward χ τ x y z t l r • 𝟙 (strand₊ t) := by
  let a : LeftChannel 𝒢 x y z t := ⟨⟨l,h₁⟩,h₂⟩
  let b : RightChannel 𝒢 x y z t := ⟨⟨r,h₃⟩,h₄⟩
  have loc (s : Option A) : localLabel 𝒢 s = s := by
    cases s with
    | none => rfl
    | some s => exact congrArg some ((GroupIdeal.whole A).retraction_incl s)
  have eq := simpleAssociator_overlap 𝒢 χ H x y z t a b
  rw [simpleAssociator_entry, loc, loc, loc, loc, loc, loc] at eq
  have fork : ((FusionProjection.leaf x).join (.leaf y) a.1).includeTree D = splitting χ h₁ := by
    change compQ D _ (tensorQ D (ofRaw D (Raw.id _)) (ofRaw D (Raw.id _))) = _
    have hId : tensorQ D (ofRaw D (Raw.id (.one x))) (ofRaw D (Raw.id (.one y))) =
        ofRaw D (Raw.id ((Word.one x).append (.one y))) := by
      rw [tensorQ_ofRaw]
      exact law_eq D (.tensor_id _ _)
    rw [hId, compQ_id_right]
    rfl
  have left : (leftChannelTree 𝒢 x y z t a).includeTree D =
      compQ D (splitting χ h₂) (tensorQ D (splitting χ h₁) (ofRaw D (Raw.id (.one z)))) := by
    change compQ D _ (tensorQ D (((FusionProjection.leaf x).join (.leaf y) a.1).includeTree D) _) = _
    rw [fork]
    rfl
  have right : rightRow D x y z t b =
      compQ D (tensorQ D (ofRaw D (Raw.id (.one x))) (projection χ h₃)) (projection χ h₄) := by
    simp only [projection,tensorQ_ofRaw,compQ_ofRaw]
    rfl
  rw [left,right] at eq
  have mapped := (compQ_assoc D (splitting χ h₂)
    (tensorQ D (splitting χ h₁) (ofRaw D (Raw.id (.one z))))
    (compQ D (tensorQ D (ofRaw D (Raw.id (.one x))) (projection χ h₃)) (projection χ h₄))).symm.trans eq
  have ha : (α_ (strand₊ x) (strand₊ y) (strand₊ z)).hom = 𝟙 _ := rfl
  simpa only [overlap, ha, Category.id_comp] using mapped

end
end TYSemigroups.TYChannels.DiagramModel
