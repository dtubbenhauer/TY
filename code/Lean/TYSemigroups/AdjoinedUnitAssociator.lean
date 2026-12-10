import TYSemigroups.AdjoinedUnit
import TYSemigroups.FamilyAssociatorEntries
import TYSemigroups.UnitRecoupling
import TYSemigroups.WholeGroupIdeal

/-!
# The associator after adjoining an exterior tensor unit

The associator in Proposition 3C.9 has two prescriptions. A triple of old
objects uses the original TY associator. In a triple containing the new
unit each admissible total label has one channel on each side, and the
change of channel has coefficient one. We assemble this prescription on
all finite graded objects and compare it, as a linear map, with the
associator of the diagram evaluation.
-/
namespace TYSemigroups.AdjoinedUnit
open CategoryTheory Diagram VertexGauge.RawCoefficients
open scoped AdjoinedUnit
noncomputable section

variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
local notation "J" => ideal A
local notation "G" => GroupIdeal.whole A
local notation "η" => (some (1 : WithOne A))
local notation "loc" => localLabel J

private theorem admissible_to_whole {x y t : Option A} (h : admissible x y t) :
    t ∈ outputs G x y := by
  classical
  cases x <;> cases y <;> cases t <;>
    simp_all [admissible, outputs, FusionRules.simple, GroupIdeal.whole, eq_comm]

private theorem local_output {x y t : Option (WithOne A)} (h : t ∈ outputs J x y) :
    loc t ∈ outputs G (loc x) (loc y) :=
  admissible_to_whole (((outputEquiv J x y) ⟨t,h⟩).property)

omit [Fintype A] in
theorem _root_.TYSemigroups.Diagram.localLabel_whole (x : Option A) : localLabel G x = x := by
  cases x with
  | none => rfl
  | some a => exact congrArg some ((G).retraction_incl a)

/-- Keep each old left channel label in its original TY group coordinates. -/
def oldLeftChannel {x y z t : Option (WithOne A)} (l : LeftChannel J x y z t) :
    LeftChannel G (loc x) (loc y) (loc z) (loc t) :=
  ⟨⟨loc l.1.1, local_output l.1.2⟩, local_output l.2⟩

/-- Keep each old right channel label in its original TY group coordinates. -/
def oldRightChannel {x y z t : Option (WithOne A)} (r : RightChannel J x y z t) :
    RightChannel G (loc x) (loc y) (loc z) (loc t) :=
  ⟨⟨loc r.1.1, local_output r.1.2⟩, local_output r.2⟩

private theorem forcedChannel {α : Type*} {F : Finset α} {P : F → Prop} {a : α}
    (h : ∀ e : {b : F // P b}, e.1.val = a) :
    Subsingleton {b : F // P b} :=
  ⟨fun i j => Subtype.ext (Subtype.ext ((h i).trans (h j).symm))⟩

/-- In a triple with an exterior unit, the total label fixes both possible
intermediates. There is thus no choice of matching between multiple channels. -/
theorem newUnit_channels_subsingleton {x y z t : Option (WithOne A)}
    (h : x = η ∨ y = η ∨ z = η) :
    Subsingleton (LeftChannel J x y z t) ∧ Subsingleton (RightChannel J x y z t) := by
  rcases h with rfl | rfl | rfl
  · exact ⟨forcedChannel (a := y) (fun e => (outputs_global_left J _ _).mp e.1.2),
      forcedChannel (a := t) (fun f => ((outputs_global_left J _ _).mp f.2).symm)⟩
  · exact ⟨forcedChannel (a := x) (fun e => (outputs_global_right J _ _).mp e.1.2),
      forcedChannel (a := z) (fun f => (outputs_global_left J _ _).mp f.1.2)⟩
  · exact ⟨forcedChannel (a := t) (fun e => ((outputs_global_right J _ _).mp e.2).symm),
      forcedChannel (a := y) (fun f => (outputs_global_right J _ _).mp f.1.2)⟩

variable (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k) * τ^2 = 1)

set_option maxHeartbeats 800000 in
omit [Fintype A] in
private theorem normalized_unit_entry (x y z t e f : Option A)
    (he : admissible x y e) (ht : admissible e z t)
    (hf : admissible y z f) (hu : admissible x f t)
    (one : x = some 1 ∨ y = some 1 ∨ z = some 1) :
    ChannelKernels.forward χ τ x y z t e f = 1 := by
  classical
  rw [ChannelKernels.forward, entry, if_pos ⟨he,ht,hf,hu⟩]
  rcases one with rfl | rfl | rfl
  · cases y <;> cases z <;> cases t <;> cases e <;> cases f <;>
      simp_all [admissible, scalar, normalized]
  · cases x <;> cases z <;> cases t <;> cases e <;> cases f <;>
      simp_all [admissible, scalar, normalized]
  · cases x <;> cases y <;> cases t <;> cases e <;> cases f <;>
      simp_all [admissible, scalar, normalized]

/-- A matrix entry prescribed solely by the old category and the new-unit
rule. The source channel is on the left bracketing and the target channel
is on the right. -/
def extensionEntry {x y z t : Option (WithOne A)}
    (l : LeftChannel J x y z t) (r : RightChannel J x y z t) : k := by
  classical
  exact if x = η ∨ y = η ∨ z = η then 1
    else simpleAssociator G χ hτ (loc x) (loc y) (loc z) (loc t)
      (Finsupp.single (oldLeftChannel l) 1) (oldRightChannel r)

/-- Identification on the actual splitting-tree coordinates of the two
bracketings, for every admissible source and target channel. -/
theorem simpleAssociator_extensionEntry {x y z t : Option (WithOne A)}
    (l : LeftChannel J x y z t) (r : RightChannel J x y z t) :
    simpleAssociator J χ hτ x y z t (Finsupp.single l 1) r =
      extensionEntry χ hτ l r := by
  classical
  rw [simpleAssociator_entry, extensionEntry]
  split_ifs with h
  · apply normalized_unit_entry χ
    · exact ((outputEquiv J _ _) l.1).property
    · exact ((outputEquiv J _ _) ⟨t,l.2⟩).property
    · exact ((outputEquiv J _ _) r.1).property
    · exact ((outputEquiv J _ _) ⟨t,r.2⟩).property
    · have hu : loc η = some 1 := congrArg some (J).retraction_one
      rcases h with rfl | rfl | rfl
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
      · exact Or.inr (Or.inr hu)
  · rw [simpleAssociator_entry]
    simp only [oldLeftChannel, oldRightChannel, localLabel_whole]

/-- On a triple meeting the exterior unit the actual change of splitting
coordinates has coefficient one at its admissible row. -/
theorem associator_newUnit_entry {x y z t : Option (WithOne A)}
    (unit : x = η ∨ y = η ∨ z = η) (l : LeftChannel J x y z t) (r : RightChannel J x y z t) :
    simpleAssociator J χ hτ x y z t (Finsupp.single l 1) r = 1 := by
  rw [simpleAssociator_extensionEntry]
  simp only [extensionEntry, if_pos unit]

include hτ in
/-- Diagrammatic form of the new-unit associator: include a left tree and
project onto its matching right tree, obtaining the unbroken output strand. -/
theorem newUnit_tree_overlap {x y z t : Option (WithOne A)}
    (unit : x = η ∨ y = η ∨ z = η) (l : LeftChannel J x y z t) (r : RightChannel J x y z t) :
    let D := globalRelations J χ τ
    compQ D ((leftChannelTree J x y z t l).includeTree D) (rightRow D x y z t r) =
      ofRaw D (Raw.id (.one t)) := by
  dsimp only
  rw [simpleAssociator_overlap J χ hτ, associator_newUnit_entry χ hτ unit l r, one_smul]

/-- The independently specified finite simple-channel matrix of Proposition 3C.9. -/
def extensionSimpleMap : SimpleChannelMap (k := k) J := by
  classical
  exact fun x y z t => Finsupp.linearCombination k (fun l =>
    (Finsupp.linearEquivFunOnFinite k k (RightChannel J x y z t)).symm
      (fun r => extensionEntry χ hτ l r))

theorem simpleAssociator_extensionMap (x y z t : Option (WithOne A)) :
    (simpleAssociator J χ hτ x y z t).toLinearMap = extensionSimpleMap χ hτ x y z t := by
  classical
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  ext r
  simpa [extensionSimpleMap] using simpleAssociator_extensionEntry χ hτ l r

/-- Extend the independent matrix to every triple of finite families. The
tensor copy construction retains each of the three exterior copy indices. -/
def extensionAssociatorMap (X Y Z : ChannelFamily (Option (WithOne A)) k) :
    familyTensor J (familyTensor J X Y) Z ⟶ familyTensor J X (familyTensor J Y Z) :=
  fun t => (Finsupp.linearEquivFunOnFinite k k _).toLinearMap.comp
    ((liftChannelMap (X := X.index) (Y := Y.index) (Z := Z.index) J
      (extensionSimpleMap χ hτ) t).comp (Finsupp.linearEquivFunOnFinite k k _).symm.toLinearMap)

/-- Equality of the whole associator morphism. In particular, all coefficients
between unrelated exterior copy triples vanish, including on finite sums with
repeated simples. -/
theorem extensionAssociator_hom (X Y Z : ChannelFamily (Option (WithOne A)) k) :
    (familyAssociator J χ hτ X Y Z).hom = extensionAssociatorMap χ hτ X Y Z := by
  have e : (fun x y z t => (simpleAssociator J χ hτ x y z t).toLinearMap) =
      extensionSimpleMap χ hτ := funext fun x => funext fun y => funext fun z => funext fun t =>
        simpleAssociator_extensionMap χ hτ x y z t
  funext t
  apply LinearMap.ext
  intro v
  change Finsupp.linearEquivFunOnFinite k k _ (liftChannelMap J
      (fun x y z t => (simpleAssociator J χ hτ x y z t).toLinearMap) t
      ((Finsupp.linearEquivFunOnFinite k k _).symm v)) = _
  rw [e]
  rfl

end
end TYSemigroups.AdjoinedUnit
