import TYSemigroups.RedCrossingExtension
import TYSemigroups.ReducedBraidingCounts
import TYSemigroups.AmbientRigidityCriterion

/-! For the monoid convention, test a braiding on the tensor square of the
actual reduced red singleton. This determines its components also at the
empty word and on every additive diagram object. -/

open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Braiding

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [hn : Fact ((Fintype.card A : k) * τ^2=1)]
local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (ErasedWord.Object D)
local notation "P" => additiveSemigroupal D
local notation "T" => ErasedWord.sumToPositive (I := I) (χ := χ) (τ := τ)
local notation "κ" => ErasedWord.sumAppendContract I χ τ
local notation "M" => ErasedWord.simpleSum I χ (τ := τ) none
attribute [local instance] reducedMonoidal

private noncomputable def wordRepresentativeEquiv :
    (Semigroupal.ofMonoidal C).Equivalence (additiveSemigroupal D) where
  underlying := (T).asEquivalence
  comparison := {
    μ := κ
    natural := ErasedWord.sumAppendContract_natural I χ τ
    assoc := fun U V W => by
      change sumTensorMap D _ _ ≫ _ ≫ (T).map (α_ U V W).hom = _
      rw [ErasedWord.monoidal_associator_eq I χ hn.out]
      exact ErasedWord.sumAppendContract_assoc I χ hn.out U V W }

local notation "E" => wordRepresentativeEquiv I χ (τ := τ)

private noncomputable def extendToReduced :
    (additiveSemigroupal D).Braiding ≃ BraidedCategory C :=
  (E).braidingEquiv.trans Semigroupal.braidingMonoidalEquiv

omit [Fintype S] hn in
/-- The concrete positive representative of the red singleton is the positive
red strand, including when the ambient black unit lies outside the ideal. -/
private theorem simpleSum_red_rep :
    (T).obj M = (Mat_.embedding (Object D)).obj ⟨Word.one none⟩ := by
  change (Mat_.embedding (Object D)).obj ⟨ErasedWord.rep (ErasedWord.strand (S := S) none)⟩ = _
  rw [ErasedWord.rep_strand]

/-- The positive morphism of the red crossing in the reduced category.
The source and target are tensors of the actual singleton reduced diagrams. -/
noncomputable def reducedRedCrossing (b : BraidedCategory C) : M ⊗ M ⟶ M ⊗ M :=
  (b.braiding M M).hom

/-- Equality at the red-red component implies equality of the full mathlib
braided structures on sums of reduced words over the original field. -/
theorem reducedRedCrossing_injective :
    Function.Injective (reducedRedCrossing I χ (τ := τ)) := by
  let F := extendToReduced I χ (τ := τ)
  rintro b c h
  obtain ⟨b, rfl⟩ := F.surjective b
  obtain ⟨c, rfl⟩ := F.surjective c
  apply congrArg F
  apply redCrossing_injective I χ hn.out
  have pull (t : (P).Braiding) :
      (κ M M).hom ≫ (T).map (reducedRedCrossing I χ (F t)) =
        (t.app ((T).obj M) ((T).obj M)).hom ≫ (κ M M).hom :=
    (E).pull_app t.toCrossing M M
  have he : (b.app ((T).obj M) ((T).obj M)).hom = (c.app ((T).obj M) ((T).obj M)).hom := by
    apply (cancel_mono (κ M M).hom).mp
    rw [← pull b, ← pull c, h]
  rw [simpleSum_red_rep I χ] at he
  exact congrArg (fun f => f (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit)) he

private abbrev positiveRedSum : DiagramSum D :=
  (Mat_.embedding (Object D)).obj ⟨Word.one (none : Option S)⟩

local notation "U" => positiveRedSum I χ (τ := τ)

private abbrev tensorEnd (V : DiagramSum D) := sumTensorObj D V V ⟶ sumTensorObj D V V

private def castTensorEnd {V W : DiagramSum D} (h : V = W) :
    tensorEnd I χ V → tensorEnd I χ W := fun f => h ▸ f

/-- Evaluate on the positive representative, conjugate by the tensor
comparison and take the unique matrix entry. -/
noncomputable def reducedCouponToPositive (z : M ⊗ M ⟶ M ⊗ M) : RedSites.B D 0 :=
  let v : tensorEnd I χ ((T).obj M) := (κ M M).hom ≫ (T).map z ≫ (κ M M).inv
  let w := castTensorEnd I χ (simpleSum_red_rep I χ (τ := τ)) v
  w (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit)

omit [Fintype S] hn in
private theorem singleton_entry_eq {f g : sumTensorObj D U U ⟶ sumTensorObj D U U}
    (h : f (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit) =
      g (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit)) : f = g := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
  exact h

omit [Fintype S] hn in
private theorem cast_entry_test (c : (P).Braiding) {V : DiagramSum D} (hV : V = U)
    (v : tensorEnd I χ V) :
    (c.app V V).hom = v ↔ redCrossing I χ c =
      (castTensorEnd I χ hV v) (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit) := by
  subst V
  constructor
  · intro h
    exact congrArg (fun f => f (PUnit.unit,PUnit.unit) (PUnit.unit,PUnit.unit)) h
  · exact singleton_entry_eq I χ

private theorem red_extension_test (c : (P).Braiding) (z : M ⊗ M ⟶ M ⊗ M) :
    reducedRedCrossing I χ ((extendToReduced I χ) c) = z ↔
      redCrossing I χ c = reducedCouponToPositive I χ z := by
  let v : sumTensorObj D ((T).obj M) ((T).obj M) ⟶ sumTensorObj D ((T).obj M) ((T).obj M) :=
    (κ M M).hom ≫ (T).map z ≫ (κ M M).inv
  have compare : reducedRedCrossing I χ ((extendToReduced I χ) c) = z ↔
      (c.app ((T).obj M) ((T).obj M)).hom = v := by
    have pull : (κ M M).hom ≫ (T).map (reducedRedCrossing I χ ((extendToReduced I χ) c)) =
        (c.app ((T).obj M) ((T).obj M)).hom ≫ (κ M M).hom :=
      (E).pull_app c.toCrossing M M
    constructor
    · intro h
      rw [h] at pull
      dsimp only [v]
      rw [← Category.assoc, pull, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · intro h
      apply (T).map_injective
      apply (cancel_epi (κ M M).hom).mp
      rw [pull, h]
      simp [v]
  exact compare.trans (cast_entry_test I χ c (simpleSum_red_rep I χ) v)

/-- On the category with the actual empty word, an arbitrary two-red
endomorphism extends uniquely precisely when its channel spectrum is admissible. -/
theorem existsUnique_reducedBraiding_of_redCoupon_iff (z : M ⊗ M ⟶ M ⊗ M) :
    (∃! b : BraidedCategory C, reducedRedCrossing I χ b = z) ↔
      AdmissibleRedCoupon I χ hn.out (reducedCouponToPositive I χ z) := by
  let F := extendToReduced I χ (τ := τ)
  rw [← existsUnique_braiding_of_redCoupon_iff I χ hn.out]
  constructor
  · rintro ⟨b,hb,_⟩
    obtain ⟨c,rfl⟩ := F.surjective b
    have hc := (red_extension_test I χ c z).mp hb
    exact ⟨c,hc,fun _ h => redCrossing_injective I χ hn.out (h.trans hc.symm)⟩
  · rintro ⟨c,hc,_⟩
    have hb := (red_extension_test I χ c z).mpr hc
    exact ⟨F c,hb,fun _ h => reducedRedCrossing_injective I χ (h.trans hb.symm)⟩

/-- The reduced categorical braidings and admissible reduced red crossing
diagrams are in bijection, including finite sums with the empty word. -/
noncomputable def reducedBraidingEquivAdmissibleRed :
    BraidedCategory C ≃ {z : M ⊗ M ⟶ M ⊗ M //
      AdmissibleRedCoupon I χ hn.out (reducedCouponToPositive I χ z)} := by
  let f (b : BraidedCategory C) : {z : M ⊗ M ⟶ M ⊗ M //
      AdmissibleRedCoupon I χ hn.out (reducedCouponToPositive I χ z)} :=
    ⟨reducedRedCrossing I χ b, (existsUnique_reducedBraiding_of_redCoupon_iff I χ _).mp
      ⟨b,rfl,fun _ h => reducedRedCrossing_injective I χ h⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro b c h
    exact reducedRedCrossing_injective I χ (congrArg Subtype.val h)
  · intro z
    obtain ⟨b,hb,_⟩ := (existsUnique_reducedBraiding_of_redCoupon_iff I χ z.val).mpr z.property
    exact ⟨b,Subtype.ext hb⟩

@[simp] theorem reducedBraidingEquivAdmissibleRed_apply (b : BraidedCategory C) :
    ((reducedBraidingEquivAdmissibleRed I χ) b).val = reducedRedCrossing I χ b := rfl

@[simp] theorem reducedBraidingEquivAdmissibleRed_symm_crossing
    (z : {z : M ⊗ M ⟶ M ⊗ M // AdmissibleRedCoupon I χ hn.out (reducedCouponToPositive I χ z)}) :
    reducedRedCrossing I χ ((reducedBraidingEquivAdmissibleRed I χ).symm z) = z.val :=
  congrArg Subtype.val ((reducedBraidingEquivAdmissibleRed I χ).apply_symm_apply z)

end TYSemigroups.Diagram.Braiding
