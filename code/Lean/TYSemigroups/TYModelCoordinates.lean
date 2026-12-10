import TYSemigroups.ErasedDualChannels
import TYSemigroups.SingletonMonoidal
import TYSemigroups.BendTransport
import TYSemigroups.SimpleFusionResolution
import TYSemigroups.TYModelCoordinatesPositive

/-! The matrix of the associator in the reduced additive model, measured
between actual pairs of splitting and fusion vertices. The positive
representative and singleton comparison functors keep all unit erasures. -/
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace TYSemigroups.TYChannels.DiagramModel
open Diagram Diagram.DualChannels Diagram.ErasedWord Pivotal
noncomputable section

private theorem over_overlap {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]
    {X Y Z E J T : C} {x y z e j t : D}
    (a : F.obj X ≅ x) (b : F.obj Y ≅ y) (c : F.obj Z ≅ z)
    (d : F.obj E ≅ e) (r : F.obj J ≅ j) (o : F.obj T ≅ t)
    {i : T ⟶ E ⊗ Z} {i' : E ⟶ X ⊗ Y} {p : Y ⊗ Z ⟶ J} {p' : X ⊗ J ⟶ T}
    {I : t ⟶ e ⊗ z} {I' : e ⟶ x ⊗ y} {P : y ⊗ z ⟶ j} {P' : x ⊗ j ⟶ t}
    (h₁ : Over o (overTensor F d c) i I) (h₂ : Over d (overTensor F a b) i' I')
    (h₃ : Over (overTensor F b c) r p P) (h₄ : Over (overTensor F a r) o p' P') :
    Over o o (overlap i i' p p') (overlap I I' P P') :=
  h₁.comp ((h₂.tensor (.id c)).comp ((Over.assoc a b c).comp (((Over.id a).tensor h₃).comp h₄)))

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "H" => hn.out
local notation "J" => GroupIdeal.whole A
local notation "D" => globalRelations J χ τ
local notation "W" => ErasedWord.Object D
local notation "V" => Mat_ W
local notation "P" => ErasedWord.toPositive D
local notation "K" => Mat_.embedding W
local notation "X" x:arg => ErasedWord.pos D (Word.one x)
local notation "L" => strandObject J χ (τ := τ)
local notation "B" => simpleSum J χ (τ := τ)
local notation "E" => strandRepresentative χ (τ := τ)
local instance tyCoordinatesPositive : MonoidalCategory (Diagram.Object D) := positiveMonoidal J χ H
local instance tyCoordinatesWord : MonoidalCategory W := monoidal J χ H
local instance tyCoordinatesAdditive : MonoidalCategory V := additiveMonoidalCategory J χ H
local instance tyCoordinatesRepresentative : (P).Monoidal := (representativeCoreMonoidal J χ H).toMonoidal
local instance tyCoordinatesSingleton : (K).Monoidal := singletonMonoidal J χ H
local instance tyCoordinatesEmbeddingLinear : (K).Linear k := ⟨fun _ _ => rfl⟩
local instance tyCoordinatesRepresentativeLinear : (P).Linear k := ⟨fun _ _ => rfl⟩

private theorem repProj {x y t : Option A} (h : out x y t) :
    Over (overTensor P (E x) (E y)) (E t) (erasedProjection χ H h)
      (show X x ⊗ X y ⟶ X t from projection χ h) := by
  simp [Pivotal.Over, overTensor, erasedProjection_representative]

private theorem repIncl {x y t : Option A} (h : out x y t) :
    Over (E t) (overTensor P (E x) (E y)) (erasedSplitting χ H h)
      (show X t ⟶ X x ⊗ X y from splitting χ h) := by
  simp [Pivotal.Over, overTensor, erasedSplitting_representative]

private theorem tensor_pair (x y : Option A) :
    singletonTensorIso J χ (L x) (L y) = pairSingletonIso J χ x y := by
  apply Iso.ext
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp [singletonTensorIso, pairSingletonIso, permuteIso, permuteMap]

private theorem matProj {x y t : Option A} (h : out x y t) :
    Over (overTensor K (Iso.refl (B x)) (Iso.refl (B y)))
      (Iso.refl (B t)) (erasedProjection χ H h) (simpleFusionP J χ x y ⟨t,h⟩) := by
  simp only [Pivotal.Over, overTensor, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, tensorIso_hom,
    tensor_id, Category.comp_id, Functor.Monoidal.μIso_inv]
  rw [singleton_δ, tensor_pair]
  change _ = _ ≫ (pairSingletonIso J χ x y).hom ≫ _
  rw [Iso.inv_hom_id_assoc]
  rfl

private theorem matIncl {x y t : Option A} (h : out x y t) :
    Over (Iso.refl (B t)) (overTensor K (Iso.refl (B x)) (Iso.refl (B y)))
      (erasedSplitting χ H h) (simpleFusionI J χ x y ⟨t,h⟩) := by
  simp only [Pivotal.Over, overTensor, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, tensorIso_hom,
    tensor_id, Category.comp_id, Category.id_comp, Functor.Monoidal.μIso_inv]
  rw [singleton_δ, tensor_pair]
  rfl

/-- The actual associator of reduced additive diagrams has the forward TY
entry at target row r, source column l, including the three-red Fourier block. -/
theorem diagram_overlap {x y z t l r : Option A}
    (h₁ : out x y l) (h₂ : out l z t) (h₃ : out y z r) (h₄ : out x r t) :
    overlap (simpleFusionI J χ l z ⟨t,h₂⟩) (simpleFusionI J χ x y ⟨l,h₁⟩)
      (simpleFusionP J χ y z ⟨r,h₃⟩) (simpleFusionP J χ x r ⟨t,h₄⟩) =
      ChannelKernels.forward χ τ x y z t l r • 𝟙 (B t) := by
  let d := ChannelKernels.forward χ τ x y z t l r
  have hp := over_overlap (E x) (E y) (E z) (E l) (E r) (E t)
    (repIncl χ h₂) (repIncl χ h₁) (repProj χ h₃) (repProj χ h₄)
  rw [positive_overlap χ h₁ h₂ h₃ h₄] at hp
  have he := hp.eq_source ((Over.id (E t)).scalar d)
  let f (s : Option A) := Iso.refl (B s)
  have hm := over_overlap (F:=K) (f x) (f y) (f z) (f l) (f r) (f t)
    (matIncl χ h₂) (matIncl χ h₁) (matProj χ h₃) (matProj χ h₄)
  rw [he] at hm
  simpa [Pivotal.Over, f, Functor.map_smul] using hm.symm

end
end TYSemigroups.TYChannels.DiagramModel
