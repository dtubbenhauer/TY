import TYSemigroups.VertexCupSlides
import TYSemigroups.BendTransport
import TYSemigroups.ErasedEvaluationLinear

/-! Bending a trivalent vertex on reduced boundaries, including vertices
on the local unit represented by the empty word. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.VertexSlides
open DualChannels PivotalBends PivotalCharacters Pivotal
noncomputable section
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ ^ 2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "C" => Object D
local notation "W" => ErasedWord.Object D
local notation "F" => ErasedWord.toPositive D
local notation "S₀" => ErasedWord.strandObject J χ (τ := τ)
local notation "P" => erasedMutual χ H
local notation "E" => strandRepresentative χ (τ := τ)
noncomputable local instance erasedBendPos : MonoidalCategory C := ErasedWord.positiveMonoidal J χ H
noncomputable local instance erasedBendWord : MonoidalCategory W := ErasedWord.monoidal J χ H
noncomputable local instance erasedBendFun : (F).Monoidal := (ErasedWord.representativeCoreMonoidal J χ H).toMonoidal
local instance erasedBendLin : (F).Linear k := ⟨fun _ _ => rfl⟩
local instance erasedBendPosAdd : MonoidalPreadditive C := positivePreadditive χ H
local instance erasedBendPosLin : MonoidalLinear k C := positiveLinear χ H

theorem wordBendPreadditive : MonoidalPreadditive W := monoidalPreadditive_of_faithful F
local instance erasedBendWordAdd : MonoidalPreadditive W := wordBendPreadditive χ
theorem wordBendLinear : MonoidalLinear k W := monoidalLinearOfFaithful k F
local instance erasedBendWordLin : MonoidalLinear k W := wordBendLinear χ

private theorem projection_over {x y t : Option A} (h : out x y t) :
    Over (overTensor F (E x) (E y)) (E t) (erasedProjection χ H h)
      (show ErasedWord.pos D (Word.one x) ⊗ ErasedWord.pos D (Word.one y) ⟶ _ from projection χ h) := by
  simp [Pivotal.Over, overTensor, erasedProjection_representative]

private theorem splitting_over {x y t : Option A} (h : out x y t) :
    Over (E t) (overTensor F (E x) (E y)) (erasedSplitting χ H h)
      (show _ ⟶ ErasedWord.pos D (Word.one x) ⊗ ErasedWord.pos D (Word.one y) from splitting χ h) := by
  simp [Pivotal.Over, overTensor, erasedSplitting_representative]

private theorem cup_over (x y : Option A) (q : ExactPairing (ErasedWord.pos D (Word.one x)) (ErasedWord.pos D (Word.one y))) :
    Over (Functor.Monoidal.εIso F).symm (overTensor F (E x) (E y))
      (ErasedWord.singleStrandPairing J χ H x y q).coevaluation' q.coevaluation' :=
  Over.cup_of_coordinates (E x) (E y) _ _ (ErasedWord.representative_cup J χ x y q)

private theorem erasedLeft {x y t : Option A} (ρ : Sign k) (h : out x y t) :
    @tensorLeftHomEquiv W _ _ (S₀ y) (S₀ (dualLabel x)) (S₀ x) (S₀ t)
      (flagPairing (P x).q (colour ρ.val x)) (erasedProjection χ H h) =
      leftCoefficient ρ τ x y • erasedSplitting χ H (bend_channel h) := by
  let z := colour ρ.val x
  let q := flagPairing (P x).q z
  let q' := flagPairing (reversePairing χ H x) z
  have hc : Over (Functor.Monoidal.εIso F).symm (overTensor F (E (dualLabel x)) (E x))
      q.coevaluation' q'.coevaluation' :=
    (cup_over χ _ _ (reversePairing χ H x)).scalar (↑z⁻¹ : k)
  have hb := Over.bendLeft q q' hc (projection_over χ h)
  change Pivotal.Over (E y) (overTensor F (E (dualLabel x)) (E t)) _ (leftBend χ H ρ (projection χ h)) at hb
  rw [leftBend_projection] at hb
  exact hb.eq_source ((splitting_over χ (bend_channel h)).scalar _)

private theorem erasedRight {x y t : Option A} (h : out x y t) :
    @tensorRightHomEquiv W _ _ (S₀ x) (S₀ y) (S₀ (dualLabel y)) (S₀ t)
      (P y).p (erasedProjection χ H h) = bendCoefficient τ x y • erasedSplitting χ H (bendRight_channel h) := by
  have hb := Over.bendRight (P y).p (simplePairing χ H y)
    (cup_over χ _ _ (simplePairing χ H y)) (projection_over χ h)
  change Pivotal.Over (E x) (overTensor F (E t) (E (dualLabel y))) _ (rightBend χ H (projection χ h)) at hb
  rw [rightBend_projection] at hb
  exact hb.eq_source ((splitting_over χ (bendRight_channel h)).scalar _)

omit hn in
theorem erasedLeftBend_projection (hτ : (Fintype.card A : k) * τ^2 = 1) (ρ : Sign k)
    {x y t : Option A} (h : out x y t) :
    letI : Fact ((Fintype.card A : k) * τ^2 = 1) := ⟨hτ⟩
    @tensorLeftHomEquiv W _ _ (S₀ y) (S₀ (dualLabel x)) (S₀ x) (S₀ t)
      (flagPairing (erasedMutual χ hτ x).q (colour ρ.val x)) (erasedProjection χ hτ h) =
      leftCoefficient ρ τ x y • erasedSplitting χ hτ (bend_channel h) := by
  letI : Fact ((Fintype.card A : k) * τ^2 = 1) := ⟨hτ⟩
  exact erasedLeft χ ρ h

omit hn in
theorem erasedRightBend_projection (hτ : (Fintype.card A : k) * τ^2 = 1)
    {x y t : Option A} (h : out x y t) :
    letI : Fact ((Fintype.card A : k) * τ^2 = 1) := ⟨hτ⟩
    @tensorRightHomEquiv W _ _ (S₀ x) (S₀ y) (S₀ (dualLabel y)) (S₀ t)
      (erasedMutual χ hτ y).p (erasedProjection χ hτ h) =
      bendCoefficient τ x y • erasedSplitting χ hτ (bendRight_channel h) := by
  letI : Fact ((Fintype.card A : k) * τ^2 = 1) := ⟨hτ⟩
  exact erasedRight χ h

end
end TYSemigroups.Diagram.VertexSlides
