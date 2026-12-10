import TYSemigroups.BalancingUnit
import TYSemigroups.BalanceClassification
import TYSemigroups.MonoidalBraidings
import TYSemigroups.ErasedEvaluationLinear
import TYSemigroups.RibbonResolution

/-! Balancings on reduced diagram words, with their actual global unit.
The braided ambient monoidal category is ribbon exactly in the full-ideal case. -/
open CategoryTheory MonoidalCategory
namespace TYSemigroups.Diagram.Braiding
open PivotalCharacters

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "H" => hn.out
local notation "C" => Mat_ (ErasedWord.Object (globalRelations I χ τ))
local notation "E" => reducedFamilyEquiv I χ (τ := τ)
local notation "V" => ErasedWord.evaluationEquivalence I χ τ H
attribute [local instance] reducedMonoidal

/-- Both the balancing equation and the global-unit condition, on actual
finite sums of reduced words. -/
abbrev ReducedBalance (b : BraidedCategory C) :=
  {θ : Semigroupal.Balance (Semigroupal.braidingMonoidalEquiv.symm b) //
    θ.val.hom.app (ErasedWord.sumUnit (I := I) (χ := χ) (τ := τ)) = 𝟙 _}

noncomputable def forgetBalanceUnit (b : BraidedCategory C) :
    ReducedBalance I χ b ≃ Semigroupal.Balance (Semigroupal.braidingMonoidalEquiv.symm b) where
  toFun := Subtype.val
  invFun θ := ⟨θ, balancing_unit b θ.val θ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The classification with the empty boundary as tensor unit. -/
noncomputable def reducedBalanceEquiv (b : BraidedCategory C) :
    ReducedBalance I χ b ≃ Pivotal.Sign k :=
  (forgetBalanceUnit I χ b).trans <|
    ((E).backward.balanceEquiv (Semigroupal.braidingMonoidalEquiv.symm b)).trans
      (channelBalanceEquiv I χ H ((E).braidingEquiv.symm (Semigroupal.braidingMonoidalEquiv.symm b)))

/-- Parameters extracted from the given braided structure, with the empty
word retained on the source side of evaluation. -/
noncomputable def reducedBalanceParameters (b : BraidedCategory C) : χ.BraidingParameters τ :=
  channelParameters I χ H ((E).braidingEquiv.symm (Semigroupal.braidingMonoidalEquiv.symm b))

theorem reducedBalanceEquiv_symm_app (b : BraidedCategory C) (ρ : Pivotal.Sign k) (M : C) :
    (V).functor.map (((reducedBalanceEquiv I χ b).symm ρ).val.val.hom.app M) =
      diagonal (fun t => (balanceWeight I χ (reducedBalanceParameters I χ b) ρ t : k))
        ((V).functor.obj M) :=
  (E).backward.backward.map_pullIdentityAut_app
    (rootIso (balanceWeight I χ (reducedBalanceParameters I χ b) ρ)) M

theorem reducedBalanceEquiv_symm_simple (b : BraidedCategory C) (ρ : Pivotal.Sign k) (t : Option S) :
    ((reducedBalanceEquiv I χ b).symm ρ).val.val.hom.app (ErasedWord.simpleSum I χ (τ := τ) t) =
      (balanceWeight I χ (reducedBalanceParameters I χ b) ρ t : k) • 𝟙 _ := by
  let M := ErasedWord.simpleSum I χ (τ := τ) t
  let D := globalRelations I χ τ
  let w := balanceWeight I χ (reducedBalanceParameters I χ b) ρ
  apply (V).functor.map_injective
  rw [reducedBalanceEquiv_symm_app, Functor.map_smul]
  change _ = (w t : k) • (V).functor.map (𝟙 M)
  rw [(V).functor.map_id M]
  let B := fixedBlockFunctor I χ τ H
  let i : (V).functor.obj M ≅ B.obj ⟨.one t⟩ :=
    (additiveEvaluation_embedding I χ τ H).app (⟨ErasedWord.rep (ErasedWord.strand t)⟩ : Object D) ≪≫
      B.mapIso (eqToIso (congrArg (fun W => Object.mk (R := D) W) (ErasedWord.rep_strand t)))
  let g := rootIso w
  have n := g.hom.naturality i.hom
  have h : g.hom.app (B.obj ⟨.one t⟩) = (w t : k) • 𝟙 _ := by
    funext r
    apply LinearMap.ext
    intro v
    funext j
    change FusionProjection I (.of t) r at j
    cases j
    rfl
  apply (cancel_mono i.hom).mp
  change g.hom.app _ ≫ i.hom = _
  simp only [Functor.id_map] at n
  refine n.symm.trans ?_
  rw [h]
  change i.hom ≫ ((w t : k) • 𝟙 (B.obj _)) = ((w t : k) • 𝟙 ((V).functor.obj M)) ≫ i.hom
  exact (Linear.comp_smul _ _ _ i.hom (w t : k) _).trans <|
    ((congrArg ((w t : k) • ·) ((Category.comp_id i.hom).trans (Category.id_comp i.hom).symm))).trans
      (Linear.smul_comp _ _ _ (w t : k) _ i.hom).symm

theorem reducedBalanceEquiv_simple (b : BraidedCategory C) (θ : ReducedBalance I χ b) (t : Option S) :
    θ.val.val.hom.app (ErasedWord.simpleSum I χ (τ := τ) t) =
      (balanceWeight I χ (reducedBalanceParameters I χ b) (reducedBalanceEquiv I χ b θ) t : k) • 𝟙 _ := by
  simpa only [Equiv.symm_apply_apply] using
    reducedBalanceEquiv_symm_simple I χ b (reducedBalanceEquiv I χ b θ) t

theorem card_reducedBalance (b : BraidedCategory C) :
    Nat.card (ReducedBalance I χ b) = if ringChar k = 2 then 1 else 2 :=
  (Nat.card_congr (reducedBalanceEquiv I χ b)).trans (Pivotal.card_sign k)

/-- When the ideal has more than one element, exactly two ribbon signs
are available for a balancing, even when the ambient monoid is not rigid. -/
theorem card_reducedBalance_nontrivial (b : BraidedCategory C) (hN : 1 < Fintype.card A) :
    Nat.card (ReducedBalance I χ b) = 2 := by
  let ha := ((reducedBraiding_nonempty_iff I χ (τ := τ)).mp ⟨b⟩).2.1
  let p := reducedBalanceParameters I χ b
  exact (Nat.card_congr ((reducedBalanceEquiv I χ b).trans
    (balancingRowsEquiv I χ p ha).symm)).trans (card_balancingRows_nontrivial I χ p ha hN)

/-- In characteristic two every balancing fixes all finite sums of reduced
words, including the empty word and words with outside black labels. -/
theorem reducedBalance_char_two (b : BraidedCategory C) (hc : ringChar k = 2) :
    (∀ a : A, a=1) ∧ Nat.card (ReducedBalance I χ b) = 1 ∧
      ∀ (θ : ReducedBalance I χ b) (X : C), θ.val.val.hom.app X = 𝟙 X := by
  let p := reducedBalanceParameters I χ b
  let ha := ((reducedBraiding_nonempty_iff I χ (τ := τ)).mp ⟨b⟩).2.1
  refine ⟨χ.trivial_of_char_two ha hc, by rw [card_reducedBalance I χ b, if_pos hc], ?_⟩
  intro θ X
  let ρ := reducedBalanceEquiv I χ b θ
  have one := ((balanceWeight_rows I χ p ha ρ).all_one_of_char_two I χ p ha hc H).2.2
  have app := reducedBalanceEquiv_symm_app I χ b (reducedBalanceEquiv I χ b θ) X
  rw [Equiv.symm_apply_apply] at app
  apply (V).functor.map_injective
  rw [app]
  change _ = (V).functor.map (𝟙 X)
  rw [(V).functor.map_id X]
  funext t
  change (balanceWeight I χ p ρ t : k) • LinearMap.id = _
  rw [one, Units.val_one, one_smul]
  rfl

theorem reducedBalance_empty (b : BraidedCategory C)
    (θ : Semigroupal.Balance (Semigroupal.braidingMonoidalEquiv.symm b)) :
    θ.val.hom.app (ErasedWord.sumUnit (I := I) (χ := χ) (τ := τ)) = 𝟙 _ :=
  balancing_unit b θ.val θ.property

/-- A ribbon twist includes a rigidity structure and dual compatibility
for its components at every finite direct sum. -/
def AdmitsRibbonTwist (b : BraidedCategory C) : Prop :=
  ∃ θ : ReducedBalance I χ b, ∃ R : RigidCategory C, ∀ X : C,
    letI := R
    θ.val.val.hom.app (Xᘁ) = (θ.val.val.hom.app X)ᘁ

/-- Every balancing of the specified braiding is ribbon for the chosen
full-ideal duality when all black labels lie in the group ideal. -/
theorem fullIdeal_balancing_ribbon (b : BraidedCategory C) (θ : ReducedBalance I χ b)
    (h : Function.Surjective I.incl) (X : C) :
    letI := ErasedWord.fullIdealAdditiveRigid I χ H h
    θ.val.val.hom.app (Xᘁ) = (θ.val.val.hom.app X)ᘁ :=
  ErasedWord.fullIdeal_twist_rightDual I χ H h
    (((reducedBraiding_nonempty_iff I χ (τ := τ)).mp ⟨b⟩).2.1) _ X

theorem admitsRibbonTwist_iff (b : BraidedCategory C) :
    AdmitsRibbonTwist I χ b ↔ Function.Surjective I.incl := by
  constructor
  · rintro ⟨_,R,_⟩
    exact (ErasedWord.ambientRigid_iff I χ H).mp ⟨R⟩
  · intro h
    let θ := (reducedBalanceEquiv I χ b).symm ⟨1,one_pow _⟩
    exact ⟨θ, ErasedWord.fullIdealAdditiveRigid I χ H h, fullIdeal_balancing_ribbon I χ b θ h⟩

end TYSemigroups.Diagram.Braiding
