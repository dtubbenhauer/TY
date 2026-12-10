import TYSemigroups.LocalPivotalBends
import TYSemigroups.VertexCapSlides
import TYSemigroups.ErasedVertexSlides

/-! Lemma 7E.2 in the additive category, with its given pivotal structure.
The bends use the chosen pivotal cap and cup in the simple strand
coordinates. Erasure and passage to singleton sums retain every fusion
and splitting vertex, including those incident to the local unit. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.ErasedWord
open Pivotal PivotalBends DualChannels VertexSlides
noncomputable section
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "W" => Object D
local notation "C" => Mat_ W
local notation "K" => Mat_.embedding W
local notation "B" => simpleSum J χ (τ := τ)
local notation "L" => strandObject J χ (τ := τ)
local notation "M" t => erasedMutual χ H t
local notation "N" t => singletonMutual J χ (M t)
noncomputable local instance additiveSlidesWordMon : MonoidalCategory W := monoidal J χ H
noncomputable local instance additiveSlidesMon : MonoidalCategory C := additiveMonoidalCategory J χ H
noncomputable local instance additiveSlidesRigid : RigidCategory C := groupIdealAdditiveRigid χ H
local instance additiveSlidesAdd : MonoidalPreadditive C := additiveMonoidalPreadditive J χ H
local instance additiveSlidesLinear : MonoidalLinear k C := additiveMonoidalLinear J χ H
noncomputable local instance additiveSlidesEmbedding : (K).Monoidal := singletonMonoidal J χ H
local instance additiveSlidesEmbeddingLinear : (K).Linear k := ⟨fun {_ _} _ _ => rfl⟩
local instance additiveSlidesWordAdd : MonoidalPreadditive W := wordBendPreadditive χ
local instance additiveSlidesWordLinear : MonoidalLinear k W := wordBendLinear χ

private theorem singleton_tensor_pair (x y : Option A) :
    singletonTensorIso J χ (L x) (L y) = pairSingletonIso J χ x y := by
  apply Iso.ext
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp [singletonTensorIso, pairSingletonIso, permuteIso, permuteMap]

private theorem merge_over {x y t : Option A} (h : out x y t) :
    Pivotal.Over (overTensor (K) (Iso.refl ((K).obj (L x))) (Iso.refl ((K).obj (L y))))
      (Iso.refl ((K).obj (L t))) (erasedProjection χ H h) (simpleFusionP J χ x y ⟨t,h⟩) := by
  simp only [Pivotal.Over, overTensor, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, tensorIso_hom,
    tensor_id, Category.comp_id, Functor.Monoidal.μIso_inv]
  rw [singleton_δ, singleton_tensor_pair]
  change _ = _ ≫ (pairSingletonIso J χ x y).hom ≫ _
  rw [Iso.inv_hom_id_assoc]
  rfl

private theorem split_over {x y t : Option A} (h : out x y t) :
    Pivotal.Over (Iso.refl ((K).obj (L t)))
      (overTensor (K) (Iso.refl ((K).obj (L x))) (Iso.refl ((K).obj (L y))))
      (erasedSplitting χ H h) (simpleFusionI J χ x y ⟨t,h⟩) := by
  simp only [Pivotal.Over, overTensor, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, tensorIso_hom,
    tensor_id, Category.comp_id, Category.id_comp, Functor.Monoidal.μIso_inv]
  rw [singleton_δ, singleton_tensor_pair]
  rfl

private theorem cup_over {X Y : W} (p : ExactPairing X Y) :
    Pivotal.Over (Functor.Monoidal.εIso (K)).symm
      (overTensor (K) (Iso.refl ((K).obj X)) (Iso.refl ((K).obj Y))) p.coevaluation'
        (singletonSumPairing J χ H X Y p).coevaluation' := by
  apply Over.cup_of_coordinates
  simpa using singleton_cup J χ p

omit hn in
private theorem same_image {V U : W} {v u : C} {a : (K).obj V ≅ v} {b : (K).obj U ≅ u}
    {f f' : V ⟶ U} {g g' : v ⟶ u} (h : Pivotal.Over a b f g) (h' : Pivotal.Over a b f' g')
    (e : f = f') : g = g' := by
  apply (cancel_epi a.hom).mp
  rw [← h, ← h', e]

/-- Bend the left input of a simple coupon with the opposite pairing
of the given pivotal structure in its specified inverse-labelled coordinates. -/
def pivotalLeftBend (j : LocalPivotalStructure χ (τ := τ) hn.out) {x y t : Option A} :
    (B x ⊗ B y ⟶ B t) ≃ (B y ⟶ B (dualLabel x) ⊗ B t) :=
  @tensorLeftHomEquiv C _ _ (B y) (B (dualLabel x)) (B x) (B t)
    (inStrandCoordinates (N x).p (j.val.app (B x)))

/-- Bending the last strand uses the original pairing on the singleton. -/
def pivotalRightBend {x y t : Option A} : (B x ⊗ B y ⟶ B t) ≃ (B x ⟶ B t ⊗ B (dualLabel y)) :=
  @tensorRightHomEquiv C _ _ (B x) (B y) (B (dualLabel y)) (B t) (N y).p

/-- The left cup slide for an arbitrary pivotal structure in the local additive diagrams. -/
theorem pivotalLeftBend_projection (j : LocalPivotalStructure χ (τ := τ) hn.out)
    {x y t : Option A} (h : out x y t) :
    pivotalLeftBend χ j (x := x) (y := y) (t := t) (simpleFusionP J χ x y ⟨t,h⟩) =
      leftCoefficient (localPivotalEquiv χ H j) τ x y • simpleFusionI J χ _ _ ⟨y,bend_channel h⟩ := by
  let ρ := localPivotalEquiv χ H j
  let z := PivotalCharacters.colour ρ.val x
  have hc := (cup_over χ (M x).q).scalar (↑z⁻¹ : k)
  have hb := Pivotal.Over.bendLeft (flagPairing (M x).q z) (flagPairing (N x).q z) hc (merge_over χ h)
  unfold pivotalLeftBend
  rw [pivotalOpposite_onStrand]
  exact same_image χ hb ((split_over χ (bend_channel h)).scalar (leftCoefficient ρ τ x y))
    (erasedLeftBend_projection χ H ρ h)

/-- The right cup slide in the additive local category. -/
theorem pivotalRightBend_projection {x y t : Option A} (h : out x y t) :
    pivotalRightBend χ (τ := τ) (x := x) (y := y) (t := t) (simpleFusionP J χ x y ⟨t,h⟩) =
      bendCoefficient τ x y • simpleFusionI J χ _ _ ⟨x,bendRight_channel h⟩ := by
  have hb := Pivotal.Over.bendRight (M y).p (N y).p (cup_over χ (M y).p) (merge_over χ h)
  exact same_image χ hb ((split_over χ (bendRight_channel h)).scalar (bendCoefficient τ x y))
    (erasedRightBend_projection χ H h)

/-- Inverse left cap slide with the cap of the given pivotal structure. -/
theorem pivotalLeftCap_splitting (j : LocalPivotalStructure χ (τ := τ) hn.out)
    {x y t : Option A} (h : out x y t) :
    (pivotalLeftBend χ j (x := x) (y := y) (t := t)).symm
      (simpleFusionI J χ _ _ ⟨y,bend_channel h⟩) =
      (leftCoefficient (localPivotalEquiv χ H j) τ x y)⁻¹ • simpleFusionP J χ x y ⟨t,h⟩ :=
  leftCap_of_cup (S := B y) (T := B t) (inStrandCoordinates (N x).p (j.val.app (B x))) _ _
    (mul_ne_zero (PivotalCharacters.colour (localPivotalEquiv χ H j).val x).ne_zero
      (bendCoefficient_ne_zero H x y)) (pivotalLeftBend_projection χ j h)

/-- Inverse right cap slide in the same singleton coordinates. -/
theorem pivotalRightCap_splitting {x y t : Option A} (h : out x y t) :
    (pivotalRightBend χ (τ := τ) (x := x) (y := y) (t := t)).symm
      (simpleFusionI J χ _ _ ⟨x,bendRight_channel h⟩) =
      (bendCoefficient τ x y)⁻¹ • simpleFusionP J χ x y ⟨t,h⟩ :=
  rightCap_of_cup (R := B x) (T := B t) (N y).p _ _
    (bendCoefficient_ne_zero H x y) (pivotalRightBend_projection χ (τ := τ) h)

end
end TYSemigroups.Diagram.ErasedWord
