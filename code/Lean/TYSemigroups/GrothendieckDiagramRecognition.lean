import TYSemigroups.GrothendieckSumRealization
import TYSemigroups.TYRecognitionTheorem

/-! # The diagram model of the semisimple subcategory in Proposition 4E.14 -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.FusionSemisimplicity.Grothendieck
open TYChannels
noncomputable section
universe u v c d
variable {A : Type u} {k : Type v} {C : Type c}
    [Group A] [Fintype A] [Field k] [IsAlgClosed k]
    [Category.{d} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [Simple (𝟙_ C)] [HasFiniteBiproducts C]
    (X : Option A → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    [HasBiproduct (fun a : A => X (some a))]
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)
    (length : ∀ Y : C, ∃ s, Factors X Y s)
    (bb : ∀ a b, classOf (X (some a) ⊗ X (some b)) = classOf (X (some (a*b))))
    (bm : ∀ a, classOf (X (some a) ⊗ X none) = classOf (X none))
    (mb : ∀ b, classOf (X none ⊗ X (some b)) = classOf (X none))
    (mm : classOf (X none ⊗ X none) = ∑ a : A, classOf (X (some a)))
local notation "P" => (SumOf X : ObjectProperty C)
local notation "K" => (ObjectProperty.FullSubcategory P)
local notation "B" => simpleObject X


/-- Starting with equalities in K₀, the actual full subcategory of finite
sums of simple objects is linearly and monoidally equivalent to the reduced
diagram model. Each specified simple corresponds to its own strand. -/
theorem sumSubcategory_equivalent_diagram :
    ∃ h : ∀ a b : A, a*b=b*a,
      letI : CommGroup A := { (inferInstance : Group A) with mul_comm := h }
      letI := sumSubcategoryMonoidal X labels length bb bm mb mm
      ∃ (χ : TYBicharacter A k) (τ : k) (hn : (Fintype.card A : k)*τ^2=1)
        (E : K ≌ (Realization.diagram χ τ hn).C),
        E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal ∧
          ∀ a, Nonempty (E.functor.obj (B a) ≅ (Realization.diagram χ τ hn).strand a) := by
  let M := sumRealization (k:=k) X labels length bb bm mb mm
  obtain ⟨h,rest⟩ := M.recognizeFusionRules
  refine ⟨h, ?_⟩
  letI : CommGroup A := { (inferInstance : Group A) with mul_comm := h }
  letI := sumSubcategoryMonoidal X labels length bb bm mb mm
  obtain ⟨χ,τ,hn,mono⟩ := rest
  let D := Realization.diagram χ τ hn
  exact ⟨χ,τ,hn,M.additiveEquivalence D, inferInstanceAs (M.additiveEquivalence D).functor.Additive,
    inferInstanceAs ((M.additiveEquivalence D).functor.Linear k), mono, fun a => ⟨M.preservesStrand D a⟩⟩

end
end TYSemigroups.FusionSemisimplicity.Grothendieck
