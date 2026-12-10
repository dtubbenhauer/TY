import TYSemigroups.BlackStrandFourier
import TYSemigroups.MixedVertices
import TYSemigroups.PositiveRedCurl

/-! Moving the black strand between two red strands (6B.9) and closing the comparison (7G.4). -/
open CategoryTheory
namespace TYSemigroups.Diagram.AbsorptionComparison

open ThreeRedTrees RedSites
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}

local notation "D" => globalRelations I χ τ
local notation "obj" => Object.mk (R := D)
abbrev boundary (s : S) := ((red (S := S)).append (.one (some s))).append red

/-- Absorb the middle strand into its left neighbour. -/
noncomputable def left (s : S) : obj (boundary s) ≅ obj pair :=
  diagramTensorIso D (redBlackIso D s) (Iso.refl (obj red))

/-- Absorb the middle strand into its right neighbour. -/
noncomputable def right (s : S) : obj (boundary s) ≅ obj pair :=
  (wordSemigroupal D).assocIso (obj red) (obj (.one (some s))) (obj red) ≪≫
    diagramTensorIso D (Iso.refl (obj red)) (blackRedIso D s)

private noncomputable abbrev project (a : A) :=
  ofRaw D (Raw.proj none none (redChannels (I := I) a))
private noncomputable abbrev split (a : A) :=
  ofRaw D (Raw.incl none none (redChannels (I := I) a))

private theorem channel (s : S) (a : A) :
    compQ D (left I χ s).hom (project I χ a) =
    (χ.value (I.retraction s) a)⁻¹ • compQ D (right I χ s).hom (project I χ a) := by
  let π := (relationSpace D (boundary s) (Word.one (some (I.incl a)))).mkQ
  have l : (left I χ (τ := τ) s).hom = tensorQ D (redBlackIso D s).hom (ofRaw D (.id red)) := rfl
  have r : (right I χ (τ := τ) s).hom = tensorQ D (ofRaw D (.id red)) (blackRedIso D s).hom := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    rfl
  rw [l,r]
  change compQ D (tensorQ D (ofRaw D (.proj none (some s) ⟨none,by simp [outputs,FusionRules.simple]⟩)) (ofRaw D (.id red))) _ =
    _ • compQ D (tensorQ D (ofRaw D (.id red)) (ofRaw D (.proj (some s) none ⟨none,by simp [outputs,FusionRules.simple]⟩))) _
  simp only [project,tensorQ_ofRaw,compQ_ofRaw]
  change π (atom k (leftFusion I none (some s) none none (some (I.incl a)))) =
    (χ.value (I.retraction s) a)⁻¹ • π (atom k (rightFusion I none (some s) none none (some (I.incl a))))
  rw [← π.map_smul]
  exact recoupling_eq I χ τ (.mbm s a)

/-- Both fusions have the same source in the strict diagram quotient. The comparison
coefficient on the output channel is the inverse bicharacter. -/
theorem left_eq_weighted_right (s : S) :
    (left I χ (τ := τ) s).hom = (right I χ s).hom ≫
      ∑ a : A, (χ.value (I.retraction s) a)⁻¹ • binary D a := by
  have hc : (∑ a : A, binary D a) = (𝟙 (obj pair)) := binary_complete D
  calc
    _ = (left I χ s).hom ≫ ∑ a : A, binary D a := by rw [hc, Category.comp_id]
    _ = _ := by
      rw [Preadditive.comp_sum, Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro a _
      change compQ D (left I χ s).hom (compQ D (project I χ a) (split I χ a)) =
        compQ D (right I χ s).hom ((χ.value (I.retraction s) a)⁻¹ •
          compQ D (project I χ a) (split I χ a))
      rw [← compQ_assoc, channel]
      simp only [map_smul, LinearMap.smul_apply, compQ_assoc]

/-- Endomorphism multiplication reads the right-hand absorption inverse first. -/
theorem comparison_eq_clock (s : S) :
    (right I χ (τ := τ) s).inv ≫ (left I χ s).hom = u D χ 0 0 (I.retraction s)⁻¹ := by
  rw [left_eq_weighted_right, Iso.inv_hom_id_assoc, ← BlackStrand.diagonal_clock]
  simp only [BlackStrand.diagonal, TYBicharacter.value_inv_left]

open scoped Classical in
/-- Example 7G.4. The local closure is an endomorphism of the ideal identity,
even if the middle black strand has no ambient dual. -/
theorem close_comparison (H : (Fintype.card A : k) * τ ^ 2 = 1) (ρ : Pivotal.Sign k) (s : S) :
    PivotalClosure.closePair I χ (ρ.val : k) ((right I χ s).inv ≫ (left I χ s).hom) =
      (if I.retraction s = 1 then (Fintype.card A : k) else 0) •
        ofRaw D (.id (.one (some I.localUnit))) := by
  classical
  let L : B D 0 →ₗ[k] Hom D (.one (some I.localUnit)) (.one (some I.localUnit)) :=
    { toFun := PivotalClosure.closePair I χ (ρ.val : k)
      map_add' := by intros; simp only [PivotalClosure.closePair, PivotalClosure.closeRed,
        PivotalClosure.partialPair, map_add, LinearMap.add_apply]
      map_smul' := by
        intro x f
        rw [PivotalClosure.closePair, show PivotalClosure.partialPair I χ (ρ.val : k) (x • f) =
          x • PivotalClosure.partialPair I χ (ρ.val : k) f from
          (Braiding.partialPairLinear I χ (ρ.val : k)).map_smul x f,
          PivotalClosure.closeRed_smul]
        rfl }
  rw [comparison_eq_clock, ← BlackStrand.diagonal_clock]
  change L (∑ a : A, χ.value (I.retraction s)⁻¹ a • binary D a) = _
  rw [map_sum]
  have hb (a : A) : L (binary D a) = ofRaw D (.id (.one (some I.localUnit))) :=
    PivotalClosure.closePair_binaryProjector I χ H _ (Pivotal.val_sq ρ) a
  simp only [map_smul, hb, ← Finset.sum_smul, χ.character_sum, inv_eq_one]

end TYSemigroups.Diagram.AbsorptionComparison
