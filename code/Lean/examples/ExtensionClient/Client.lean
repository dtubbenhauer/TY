import TYSemigroups.Examples.OrderTwoPowerDecompositions
import TYSemigroups.Examples.DoubledGroupAbsorption
import TYSemigroups.AdjoinedUnitOldChannels
import TYSemigroups.Examples.OrderTwoErasedDecompositions
import TYSemigroups.AdjoinedUnitPairAssociator
import TYSemigroups.Examples.OrderTwoConjugatedPauli
import TYSemigroups.ComplexOrderTwoData

/-! Downstream applications using the complex group of order two. -/
open CategoryTheory CategoryTheory.Limits
namespace ExtensionClient
open TYSemigroups Diagram ComplexOrderTwo
open scoped AdjoinedUnit
noncomputable section

private def two : OrderTwoData bicharacter := ⟨g, g_ne_one, cases_eq, value_g_g⟩
local notation "H" => normalization sqrtTwo_sq
local notation "I" => AdjoinedUnit.ideal C₂
local notation "D" => globalRelations I bicharacter sqrtTwo⁻¹
local notation "J" => Mat_.embedding (Object D)

/-- In a proper group ideal the two identity-labelled summands in degree four
are copies of the old black strand. -/
def fourthPower :
    (J).obj ⟨Word.redPower 4 (by decide)⟩ ≅
      ⨁ fun i : Fin 4 => (J).obj ⟨Word.one (some ((I).incl (![1,1,g,g] i)))⟩ :=
  (OrderTwoDecompositions.example6E4_biproducts two D).2.1

theorem fourthPower_oldUnit : (I).incl 1 ≠ (1 : WithOne C₂) :=
  AdjoinedUnit.localUnit_ne_one C₂

/-- No summand of the reduced four-strand object is empty when the ideal is proper. -/
theorem proper_no_empty (i : Fin 4) :
    ((ErasedWord.combRootSum D
      (fun j : Fin 4 => some ((I).incl (![1,1,g,g] j)))).X i).word ≠ [] := by
  intro h
  exact AdjoinedUnit.localUnit_ne_one C₂ ((OrderTwoDecompositions.fourRed_empty_summand_iff
    I two sqrtTwo⁻¹ i).1 h).1

/-- For the whole group precisely the first two summands have empty boundary. -/
theorem whole_empty_iff (i : Fin 4) :
    let K := GroupIdeal.whole C₂
    let D₀ := globalRelations K bicharacter sqrtTwo⁻¹
    ((ErasedWord.combRootSum D₀
      (fun j : Fin 4 => some (K.incl (![1,1,g,g] j)))).X i).word = [] ↔ i.val < 2 := by
  dsimp only
  exact (OrderTwoDecompositions.fourRed_empty_summand_iff (GroupIdeal.whole C₂) two sqrtTwo⁻¹ i).trans
    (and_iff_right rfl)

/-- One of the two Fourier projections picks out the last two copies. -/
theorem gChannelProjector :
    RedSites.rootProjector D bicharacter 1 g =
      OrderTwoDecompositions.fourSummand two D 2 + OrderTwoDecompositions.fourSummand two D 3 :=
  (OrderTwoDecompositions.fourRedIso_centralProjectors two H).2

/-- With a middle new unit, stacking the splitting and fusion trees gives
the identity at the actual red or black output. -/
theorem middleUnitOverlap {x z t : Option (WithOne C₂)}
    (l : LeftChannel I x (some 1) z t) (r : RightChannel I x (some 1) z t) :
    compQ D ((leftChannelTree I x (some 1) z t l).includeTree D)
      (rightRow D x (some 1) z t r) = ofRaw D (Raw.id (.one t)) :=
  AdjoinedUnit.newUnit_tree_overlap bicharacter H (Or.inr (Or.inl rfl)) l r

/-- Adjoining the new unit preserves the old three-red Fourier operator on
every channel vector. This also checks the negative choice of normalization. -/
theorem negativeFourier (v : LeftChannel (GroupIdeal.whole C₂) none none none none →₀ ℂ) :
    let h := normalization neg_sqrtTwo_sq
    simpleAssociator I bicharacter h none none none none
      (Finsupp.domLCongr (R := ℂ) (AdjoinedUnit.oldLeftEquiv none none none none) v) =
    Finsupp.domLCongr (R := ℂ) (AdjoinedUnit.oldRightEquiv none none none none)
      (simpleAssociator (GroupIdeal.whole C₂) bicharacter h none none none none v) :=
  AdjoinedUnit.associator_old_natural bicharacter (normalization neg_sqrtTwo_sq) none none none none v

/-- The old and new factors really form a strong monoidal equivalence. -/
theorem complexExtension :
    letI := ErasedWord.additiveMonoidalCategory I bicharacter H
    letI := AdjoinedUnit.vecPlusTYCategory bicharacter H
    letI := AdjoinedUnit.vecPlusTYMonoidal bicharacter H
    letI := (AdjoinedUnit.vecPlusTY bicharacter H).inverseMonoidal
    (AdjoinedUnit.vecPlusTY bicharacter H).IsMonoidal :=
  AdjoinedUnit.vecPlusTY_isMonoidal bicharacter H

/-- The old-diagram associator, for three arbitrary pairs of finite sums,
has the matrix prescribed by the old TY data and the new unit. -/
theorem complexAssociator
    (X Y Z : ChannelFamily PUnit.{1} ℂ × Mat_ (ErasedWord.Object
      (globalRelations (GroupIdeal.whole C₂) bicharacter sqrtTwo⁻¹))) :
    letI := AdjoinedUnit.vecPlusTYCategory bicharacter H
    let L := AdjoinedUnit.oldDiagramPresentation bicharacter H
    (MonoidalCategory.associator X Y Z).hom = L.functor.map
      ((AdjoinedUnit.pairTensorMap (L.unitInv.app _) (𝟙 (L.inverse.obj Z)) ≫
        AdjoinedUnit.pairExtensionAssociatorMap bicharacter H (L.inverse.obj X) (L.inverse.obj Y)
          (L.inverse.obj Z)) ≫ AdjoinedUnit.pairTensorMap (𝟙 (L.inverse.obj X)) (L.unit.app _)) :=
  AdjoinedUnit.vecPlusTY_associator_eq_prescribed bicharacter H X Y Z

/-- Source zero and target one is the negative off-diagonal entry of Z X. -/
theorem clockShiftSign :
    let s := RedSites.u D bicharacter 1
    ((OrderTwoDecompositions.threeRedIso ComplexOrderTwo.data D).conj ((J).map (s 0 g * s 1 g)))
      (0 : Fin 2) (1 : Fin 2) = -ofRaw D (Raw.id (.one none)) :=
  (OrderTwoDecompositions.threeRedIso_clockShift I H).1

open Examples.DoubledGroup AbsorptionComparison
local notation "K" => Examples.DoubledGroup.ideal C₂
local notation "E" => globalRelations K bicharacter sqrtTwo⁻¹

/-- No red-channel closure distinguishes the two copies of g. -/
theorem bothBits (ρ : Pivotal.Sign ℂ) (a : C₂) :
    PivotalClosure.closePair K bicharacter (ρ.val : ℂ)
      (operator K bicharacter (τ := sqrtTwo⁻¹) (g,0) * RedSites.binary E a) =
    PivotalClosure.closePair K bicharacter (ρ.val : ℂ)
      (operator K bicharacter (g,1) * RedSites.binary E a) :=
  (closed_channels_iff bicharacter H ρ g g 0 1).2 rfl a

/-- Some channel distinguishes different group elements, even when the bit changes. -/
theorem distinguishesGroup (ρ : Pivotal.Sign ℂ) :
    ∃ a : C₂, PivotalClosure.closePair K bicharacter (ρ.val : ℂ)
        (operator K bicharacter (τ := sqrtTwo⁻¹) (g,0) * RedSites.binary E a) ≠
      PivotalClosure.closePair K bicharacter (ρ.val : ℂ)
        (operator K bicharacter (1,1) * RedSites.binary E a) := by
  classical
  by_contra! h
  exact g_ne_one ((closed_channels_iff bicharacter H ρ g 1 0 1).1 h)

/-- The bare black boundaries with different bits still have zero Hom. -/
theorem bareBlack (f : Hom E (.one (some (g,0))) (.one (some (g,1)))) : f = 0 :=
  boundary_hom_zero bicharacter H g g (by decide) f

end
end ExtensionClient
