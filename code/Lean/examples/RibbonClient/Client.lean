import TYSemigroups.Examples.F17BraidingCheck
import TYSemigroups.BalancingPivot
import TYSemigroups.ReducedBalancing

/-! A separate Lake client of Propositions 8C.1, 8D.2 and Lemma 8D.4. -/
open CategoryTheory TYSemigroups TYSemigroups.Diagram Braiding

section Ambient

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
    (c : (additiveSemigroupal (globalRelations I χ τ)).Braiding)

/-- The equality of three-strand braid words holds in the client’s diagram algebra. -/
example :
    let x := ThreeRedBraid.first I χ c
    let y := ThreeRedBraid.second I χ c
    x * y * x = y * x * y := by
  classical
  exact ThreeRedBraid.braid_relation I χ H c

/-- Two arbitrary balancing structures with the same sign act identically on every object. -/
example (u v : Semigroupal.Balance c)
    (h : diagramBalanceEquiv I χ H c u = diagramBalanceEquiv I χ H c v)
    (X : DiagramSum (globalRelations I χ τ)) :
    u.val.hom.app X = v.val.hom.app X := by
  rw [(diagramBalanceEquiv I χ H c).injective h]

end Ambient

section Seventeen

open TYSemigroups.Examples.F17BraidingCheck TYSemigroups.ComplexOrderTwo

example :
    ThreeRedTrees.endThreeEquiv ideal pairing normalized
      (ThreeRedBraid.second ideal pairing braiding) g 1 = 9 := second_off_diagonal

example :
    PivotalClosure.partialPair ideal pairing (1 : K) (redCrossing ideal pairing braiding) =
      (5 : K) • ofRaw diagrams (.id ThreeRedTrees.red) ∧
    PivotalClosure.partialPair ideal pairing (-1 : K) (redCrossing ideal pairing braiding) =
      (12 : K) • ofRaw diagrams (.id ThreeRedTrees.red) := ⟨positive_curl_plus, positive_curl_minus⟩

/-- Construct the full positive-sign balancing and read its red component over F₁₇. -/
example :
    ((diagramBalanceEquiv ideal pairing normalized braiding).symm (Pivotal.plusSign K)).val.hom.app
        (balanceStrand ideal pairing (τ := 3) none) = (5 : K) • 𝟙 _ := by
  rw [balance_red ideal pairing normalized, Equiv.apply_symm_apply, extracted_parameters]
  have hb : (parameters.β : K)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
  rw [div_eq_mul_inv, hb]
  congr 1

end Seventeen

section LocalClosure

universe u
variable {A S : Type u} {k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [norm : Fact ((Fintype.card A : k) * τ^2 = 1)]

local notation "D" => globalRelations I χ τ
local notation "C" => Mat_ (ErasedWord.Object (globalRelations (GroupIdeal.whole A) χ τ))
local notation "m" => ErasedWord.simpleSum (GroupIdeal.whole A) χ (τ := τ) none

noncomputable local instance : MonoidalCategory C :=
  ErasedWord.additiveMonoidalCategory (GroupIdeal.whole A) χ norm.out
noncomputable local instance : RigidCategory C := ErasedWord.groupIdealAdditiveRigid χ norm.out

variable (c : (additiveSemigroupal D).Braiding) (θ : Semigroupal.Balance c)
local notation "hc" => commutative_of_braiding I χ norm.out c
local notation "b₀" => localRestrictionEquiv I χ hc c
local notation "θ₀" => restrictBalance I χ hc c θ
local notation "ρ" => diagramBalanceEquiv I χ norm.out c θ
local notation "j₀" => Equiv.symm (ErasedWord.localPivotalEquiv χ norm.out) ρ

/-- At an arbitrary finite sum, the recovered pivot is the twist followed by the
actual Drinfeld component. -/
example (X : C) :
    (θ₀).val.hom.app X ≫ Pivotal.drinfeldComponent b₀ X = ((j₀).val.app X).hom :=
  NatTrans.congr_app (twist_then_drinfeld_eq_pivot I χ c θ) X

/-- Close the second output in the chosen rigid structure and recover the red twist. -/
example :
    PivotalTrace.rightPartial ((j₀).val.app m) (((b₀).braiding m m).hom) = (θ₀).val.hom.app m :=
  positiveCurl_eq_twist I χ c θ

/-- The same positive curl read on the original positive-word diagram. -/
example :
    PivotalClosure.partialPair I χ ((ρ).val : k) (redCrossing I χ c) =
      (θ.val.hom.app (balanceStrand I χ (τ := τ) none)) PUnit.unit PUnit.unit :=
  ambientPositiveCurl_eq_twist I χ c θ

end LocalClosure

section AmbientRibbon

variable {A S k : Type*} [CommGroup A] [Monoid S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    [norm : Fact ((Fintype.card A : k) * τ^2 = 1)]
local notation "C" => Mat_ (ErasedWord.Object (globalRelations I χ τ))
noncomputable local instance : MonoidalCategory C := ErasedWord.additiveMonoidalCategory I χ norm.out

/-- One ambient black label outside the group ideal rules out a ribbon twist for every
braiding on the ambient reduced category. -/
example (b : BraidedCategory C) (s : S) (outside : ∀ a : A, I.incl a ≠ s) :
    ¬ AdmitsRibbonTwist I χ b := by
  intro hb
  obtain ⟨a, ha⟩ := ((admitsRibbonTwist_iff I χ b).mp hb) s
  exact outside a ha

end AmbientRibbon
