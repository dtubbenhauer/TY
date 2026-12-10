import TYSemigroups.FusionSemisimplicityClosure
import TYSemigroups.OneRedBicharacter

/-! Downstream applications: construct the splitting maps from the literal
Grothendieck equations and normalize the categorical recoupling maps. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TYSemigroups
namespace RecognitionClient
noncomputable section
open FusionSemisimplicity FusionSemisimplicity.Grothendieck

/-- Every black simple is an actual retract of the red square; the projectors
sum to its identity. The hypothesis about the red square is only a K₀ equation. -/
theorem red_channels_from_K0 {C A : Type*} [Category C] [Abelian C]
    [MonoidalCategory C] [RightRigidCategory C] [Group A] [Fintype A]
    (X : Option A → C) [∀ x, Simple (X x)] [HasBiproduct (fun a : A => X (some a))]
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)
    (length : ∀ Y : C, ∃ s, Factors X Y s)
    (bb : ∀ a b, classOf (X (some a) ⊗ X (some b)) = classOf (X (some (a*b))))
    (bm : ∀ a, classOf (X (some a) ⊗ X none) = classOf (X none))
    (mm : classOf (X none ⊗ X none) = ∑ a : A, classOf (X (some a))) :
    ∃ (p : ∀ a : A, X none ⊗ X none ⟶ X (some a))
       (i : ∀ a : A, X (some a) ⟶ X none ⊗ X none),
       (∀ a, i a ≫ p a = 𝟙 _) ∧ (∀ a b, a ≠ b → i a ≫ p b = 0) ∧
       ∑ a, p a ≫ i a = 𝟙 _ := by
  classical
  let h := (redSquare_of_grothendieck X labels length bb bm mm).some
  let B := fun a : A => X (some a)
  refine ⟨fun a => h.hom ≫ biproduct.π B a, fun a => biproduct.ι B a ≫ h.inv, ?_, ?_, ?_⟩
  · intro a; simp [B]
  · intro a b hab; simp [hab]
  · calc
      _ = h.hom ≫ (∑ a, biproduct.π B a ≫ biproduct.ι B a) ≫ h.inv := by
        simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 _ := by
        have ht : ∑ a, biproduct.π B a ≫ biproduct.ι B a = 𝟙 _ := by
          apply biproduct.hom_ext
          intro a
          rw [Preadditive.sum_comp, Finset.sum_eq_single a]
          · simp
          · intro b _ hne
            simp [biproduct.ι_π, hne]
          · simp
        rw [ht]
        change h.hom ≫ (𝟙 _ ≫ h.inv) = _
        simp

open BlackAssociator
/-- Select black fusion vertices in the normal gauge and read off the ambient
mixed coefficient from the two ideal labels. No normalization, multiplicativity,
or formula for the ambient associator is a premise. -/
theorem normal_vertices_and_mixed_associator {S A k C : Type*}
    [Semigroup S] [Group A] [Field k] [IsAlgClosed k]
    [Category C] [Preadditive C] [Linear k C] [HasKernels C]
    (P : Semigroupal C) (X : S → C) (m : C) [Simple m] [FiniteDimensional k (m ⟶ m)]
    [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
    (v : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b))
    (L : ∀ a, P.tensor (X a) m ≅ m) (R : ∀ a, P.tensor m (X a) ≅ m)
    (lin : TensorScalars P k) (I : GroupIdeal A S) :
    ∃ (w : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b)) (χ : A →* (A →* kˣ)),
      (∀ a b c, coefficient (k:=k) P X w a b c = 1) ∧
      (∀ a b, absorptionCoefficient (k:=k) P X w m L a b = 1) ∧
      ∀ s t, (P.assocIso (X s) m (X t)).hom ≫ P.tensorMap (𝟙 _) (R t).hom ≫ (L s).hom =
        (χ (I.retraction s) (I.retraction t) : k) • (P.tensorMap (L s).hom (𝟙 _) ≫ (R t).hom) := by
  refine ⟨absorptionNormalizedVertices (k:=k) P X v m L, oneRedPairing P X v m L R lin I,
    coefficient_absorptionNormalizedVertices P X v m L lin, absorptionCoefficient_normalized P X v m L lin, ?_⟩
  intro s t
  change _ = (oneRedCharacter (k:=k) P X m L R (I.incl (I.retraction s)) (I.incl (I.retraction t)) : k) • _
  rw [oneRedCharacter_retraction P X v m L R lin I]
  exact oneRedCharacter_change P X m L R s t

end
end RecognitionClient
