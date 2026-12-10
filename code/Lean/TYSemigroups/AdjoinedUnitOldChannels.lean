import TYSemigroups.AdjoinedUnitTensorComparison
import TYSemigroups.AdjoinedUnitAssociator

/-!
# Restriction of the adjoined-unit associator to the original category

Both sets of channels are preserved bijectively on old labels. After
these explicit bijections, the old-to-old associator entries are precisely
those of the original diagram category, including the three-red Fourier
matrix. The identities hold on left-tree/right-tree overlaps in the quotient.
-/
namespace TYSemigroups.AdjoinedUnit
open Diagram
open scoped AdjoinedUnit
noncomputable section
variable {A k : Type*} [CommGroup A] [Fintype A] [Field k]
local notation "J" => ideal A
local notation "G" => GroupIdeal.whole A
local notation "η" => (some (1 : WithOne A))
local notation "ι" => oldLabel A
local notation "loc" => localLabel J

omit [Fintype A] in
private theorem loc_old (x : Option A) : loc (ι x) = x := by
  cases x with
  | none => rfl
  | some a => exact congrArg some ((J).retraction_incl a)

/-- An intermediate channel between two old labels is characterized by its
original group coordinates. -/
private theorem restore {x y : Option A} {e : Option (WithOne A)}
    (h : e ∈ outputs J (ι x) (ι y)) : ι (loc e) = e := by
  rcases e with _ | (_|a)
  · rfl
  · exact (new_not_mem_outputs_oldLabel x y h).elim
  · exact congrArg (oldLabel A) (loc_old (some a))

private def embedLeft {x y z t : Option A} (l : LeftChannel G x y z t) :
    LeftChannel J (ι x) (ι y) (ι z) (ι t) :=
  ⟨⟨ι l.1.1,(mem_outputs_oldLabel _ _ _).2 l.1.2⟩,(mem_outputs_oldLabel _ _ _).2 l.2⟩

private def embedRight {x y z t : Option A} (r : RightChannel G x y z t) :
    RightChannel J (ι x) (ι y) (ι z) (ι t) :=
  ⟨⟨ι r.1.1,(mem_outputs_oldLabel _ _ _).2 r.1.2⟩,(mem_outputs_oldLabel _ _ _).2 r.2⟩

/-- Bijection of the old left intermediate channels with the ambient ones. -/
def oldLeftEquiv (x y z t : Option A) :
    LeftChannel G x y z t ≃ LeftChannel J (ι x) (ι y) (ι z) (ι t) where
  toFun := embedLeft
  invFun l :=
    ⟨⟨loc l.1.1,(mem_outputs_oldLabel _ _ _).1 (by rw [restore l.1.2]; exact l.1.2)⟩,
      (mem_outputs_oldLabel _ _ _).1 (by rw [restore l.1.2]; exact l.2)⟩
  left_inv l := Subtype.ext (Subtype.ext (loc_old l.1.1))
  right_inv l := Subtype.ext (Subtype.ext (restore l.1.2))

/-- Bijection of the old right intermediate channels with the ambient ones. -/
def oldRightEquiv (x y z t : Option A) :
    RightChannel G x y z t ≃ RightChannel J (ι x) (ι y) (ι z) (ι t) where
  toFun := embedRight
  invFun r :=
    ⟨⟨loc r.1.1,(mem_outputs_oldLabel _ _ _).1 (by rw [restore r.1.2]; exact r.1.2)⟩,
      (mem_outputs_oldLabel _ _ _).1 (by rw [restore r.1.2]; exact r.2)⟩
  left_inv r := Subtype.ext (Subtype.ext (loc_old r.1.1))
  right_inv r := Subtype.ext (Subtype.ext (restore r.1.2))

variable (χ : TYBicharacter A k) {τ : k} (hτ : (Fintype.card A : k)*τ^2=1)
local notation "D" => globalRelations J χ τ

/-- The actual associator at old exterior labels, with both coordinates
identified by the preceding bijections. -/
theorem associator_old_entry (x y z t : Option A)
    (l : LeftChannel G x y z t) (r : RightChannel G x y z t) :
    simpleAssociator J χ hτ (ι x) (ι y) (ι z) (ι t)
        (Finsupp.single (oldLeftEquiv x y z t l) 1) (oldRightEquiv x y z t r) =
      simpleAssociator G χ hτ x y z t (Finsupp.single l 1) r := by
  rw [simpleAssociator_entry, simpleAssociator_entry]
  simp only [oldLeftEquiv, oldRightEquiv, Equiv.coe_fn_mk, embedLeft, embedRight,
    loc_old, localLabel_whole]

/-- Reassociation of a general old channel vector commutes with extension
of both tree bases. This includes the full, possibly nondiagonal Fourier block. -/
theorem associator_old_natural (x y z t : Option A) (v : LeftChannel G x y z t →₀ k) :
    simpleAssociator J χ hτ (ι x) (ι y) (ι z) (ι t)
      (Finsupp.domLCongr (R := k) (oldLeftEquiv x y z t) v) =
    Finsupp.domLCongr (R := k) (oldRightEquiv x y z t) (simpleAssociator G χ hτ x y z t v) := by
  let left := Finsupp.domLCongr (R := k) (M := k) (oldLeftEquiv x y z t)
  let right := Finsupp.domLCongr (R := k) (M := k) (oldRightEquiv x y z t)
  let a := simpleAssociator J χ hτ (ι x) (ι y) (ι z) (ι t)
  let b := simpleAssociator G χ hτ x y z t
  have h : a.toLinearMap.comp left.toLinearMap = right.toLinearMap.comp b.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro l
    apply LinearMap.ext_ring
    ext r
    obtain ⟨r,rfl⟩ := (oldRightEquiv x y z t).surjective r
    simpa [left, right, a, b, Finsupp.domLCongr_apply] using associator_old_entry χ hτ x y z t l r
  exact DFunLike.congr_fun h v

/-- Include an old left tree and cap it with the corresponding right tree:
the resulting ambient diagram has exactly the original TY coefficient. -/
theorem old_tree_overlap (x y z t : Option A) (l : LeftChannel G x y z t) (r : RightChannel G x y z t) :
    compQ D ((leftChannelTree J (ι x) (ι y) (ι z) (ι t) (oldLeftEquiv x y z t l)).includeTree D)
        (rightRow D (ι x) (ι y) (ι z) (ι t) (oldRightEquiv x y z t r)) =
      simpleAssociator G χ hτ x y z t (Finsupp.single l 1) r • ofRaw D (Raw.id (.one (ι t))) := by
  rw [simpleAssociator_overlap J χ hτ, associator_old_entry]

end
end TYSemigroups.AdjoinedUnit
