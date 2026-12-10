import TYSemigroups.VertexCupSlides

/-! The cap diagrams of Lemma 7E.2. The cap slide is the inverse of
the tensor adjunction used in the cup slide. Hence the bend coefficient is
inverted on the original merge channel. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.VertexSlides
open DualChannels PivotalBends PivotalCharacters
noncomputable section

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation:max "singleL" x:arg => ErasedWord.pos D (Word.one x)

/-- The inverse left bend contracts the first pair against the pivotal cap. -/
theorem leftCap_diagram (ρ : Pivotal.Sign k) {x y t : Option A}
    (g : Hom D (.one y) ((Word.one (dualLabel x)).append (.one t))) :
    letI := ErasedWord.positiveMonoidal J χ H
    letI := positivePreadditive χ H
    letI := positiveLinear χ H
    let q := flagPairing (reversePairing χ H x) (colour ρ.val x)
    (leftBend χ H ρ (x := x) (y := y) (t := t)).symm g =
      singleL x ◁ g ≫ (α_ (singleL x) (singleL (dualLabel x)) (singleL t)).inv ≫
        q.evaluation' ▷ singleL t ≫ (λ_ (singleL t)).hom := rfl

/-- The inverse right bend contracts the final pair with the ordinary cap. -/
theorem rightCap_diagram {x y t : Option A}
    (g : Hom D (.one x) ((Word.one t).append (.one (dualLabel y)))) :
    letI := ErasedWord.positiveMonoidal J χ H
    (rightBend χ H (x := x) (y := y) (t := t)).symm g =
      g ▷ singleL y ≫ (α_ (singleL t) (singleL (dualLabel y)) (singleL y)).hom ≫
        singleL t ◁ (simplePairing χ H y).evaluation' ≫ (ρ_ (singleL t)).hom := rfl

include H in
omit [CommGroup A] in
theorem bendCoefficient_ne_zero (x y : Option A) : bendCoefficient τ x y ≠ 0 := by
  have hτ : τ ≠ 0 := by intro e; simp [e] at H
  cases x <;> cases y <;> simp [bendCoefficient, hτ]

/-- Move the lower splitting across the left cap with its pivotal flag. -/
theorem leftCap_splitting (ρ : Pivotal.Sign k) {x y t : Option A} (h : out x y t) :
    (leftBend χ H ρ (x := x) (y := y) (t := t)).symm (splitting χ (bend_channel h)) =
      (leftCoefficient ρ τ x y)⁻¹ • projection χ h := by
  letI := ErasedWord.positiveMonoidal J χ H
  letI := positivePreadditive χ H
  letI := positiveLinear χ H
  let q := flagPairing (reversePairing χ H x) (colour ρ.val x)
  exact leftCap_of_cup (S := singleL y) (T := singleL t) q (projection χ h) (splitting χ _)
    (mul_ne_zero (colour ρ.val x).ne_zero (bendCoefficient_ne_zero H x y))
    (leftBend_projection χ H ρ h)

/-- Move the lower splitting across the ordinary right cap. -/
theorem rightCap_splitting {x y t : Option A} (h : out x y t) :
    (rightBend χ H (x := x) (y := y) (t := t)).symm (splitting χ (bendRight_channel h)) =
      (bendCoefficient τ x y)⁻¹ • projection χ h := by
  letI := ErasedWord.positiveMonoidal J χ H
  letI := positivePreadditive χ H
  letI := positiveLinear χ H
  exact rightCap_of_cup (R := singleL x) (T := singleL t) (simplePairing χ H y) (projection χ h)
    (splitting χ _) (bendCoefficient_ne_zero H x y) (rightBend_projection χ H h)

end
end TYSemigroups.Diagram.VertexSlides
