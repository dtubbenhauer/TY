import TYSemigroups.BraidingChannels

/-! Equation (8A.1) in the existing tree coordinates, for all finite sums.
The two intermediate bracketings have different channel types. -/
open CategoryTheory
namespace TYSemigroups.Diagram.Braiding


universe u
variable {A k : Type*} {S : Type u} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k} (H : (Fintype.card A : k) * τ^2 = 1)

noncomputable abbrev Fentry (x y z t l r : Option S) : k :=
  ChannelKernels.forward χ τ (localLabel I x) (localLabel I y) (localLabel I z)
    (localLabel I t) (localLabel I l) (localLabel I r)

variable (hc : ∀ a b : S, a*b=b*a) (w : Weights I k)

def innerFlip {x y z t : Option S} : RightChannel I x y z t ≃ RightChannel I x z y t where
  toFun r := ⟨⟨r.1.1,swapAllowed I hc r.1.2⟩,r.2⟩
  invFun r := ⟨⟨r.1.1,swapAllowed I hc r.1.2⟩,r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coefficient of the recouple–cross–recouple path, at source l and
destination b. The middle sum ranges over precisely the admissible channels. -/
noncomputable def hexLeft {x y z t : Option S} (l : LeftChannel I x y z t) (b : RightChannel I y x z t) : k :=
  ∑ r : RightChannel I x y z t,
    Fentry I χ (τ := τ) x y z t l.1.1 r.1.1 * (w x r.1.1 t r.2 : k) *
    Fentry I χ (τ := τ) y z x t r.1.1 b.1.1

noncomputable def hexRight {x y z t : Option S} (l : LeftChannel I x y z t) (b : RightChannel I y x z t) : k :=
  (w x y l.1.1 l.1.2 : k) * Fentry I χ (τ := τ) y x z t l.1.1 b.1.1 * (w x z b.1.1 b.1.2 : k)

def VertexHexagon : Prop := ∀ x y z t (l : LeftChannel I x y z t) (b : RightChannel I y x z t),
  hexLeft I χ (τ := τ) w l b = hexRight I χ (τ := τ) w l b


private theorem assoc_sum (X Y Z : ChannelFamily.{u} (Option S) k) {x y z t : Option S}
    (i : X.index x) (j : Y.index y) (m : Z.index z) (a : LeftChannel I x y z t) :
    (familyAssociator I χ H X Y Z).hom t (Pi.basisFun k (FusionCopies I (FusionCopies I X.index Y.index) Z.index t) (leftTripleCopy I i j m a)) =
      ∑ b : RightChannel I x y z t, Fentry I χ (τ := τ) x y z t a.1.1 b.1.1 •
        Pi.basisFun k (FusionCopies I X.index (FusionCopies I Y.index Z.index) t) (rightTripleCopy I i j m b) := by
  classical
  erw [familyAssociator_column]
  have decomp (v : RightChannel I x y z t →₀ k) :
      v = ∑ b, v b • Finsupp.single b 1 := by
    ext a
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply, mul_ite]
  rw [decomp (simpleAssociator I χ H x y z t (Finsupp.single a 1))]
  simp [simpleAssociator_entry, Fentry, Finsupp.linearEquivFunOnFinite_single, Pi.basisFun_apply]
  apply Finset.sum_congr rfl
  intro b _
  ext v
  simp [Pi.single_apply, mul_ite]

private theorem tensor_column_scalar {X Y X' Y' : ChannelFamily.{u} (Option S) k} (f : X ⟶ X') (g : Y ⟶ Y')
    {x y t : Option S} (a : X.index x) (b : Y.index y) (a' : X'.index x) (b' : Y'.index y)
    (h : t ∈ outputs I x y) (s r : k)
    (ha : f x (Pi.basisFun k _ a) = s • Pi.basisFun k _ a')
    (hb : g y (Pi.basisFun k _ b) = r • Pi.basisFun k _ b') :
    familyTensorMap I f g t (Pi.basisFun k _ (⟨x,y,a,b,h⟩ : FusionCopies I X.index Y.index t)) =
      (s*r) • Pi.basisFun k _ (⟨x,y,a',b',h⟩ : FusionCopies I X'.index Y'.index t) := by
  classical
  erw [tensor_column_sum, ha, hb]
  simp [Pi.basisFun_apply, Pi.single_apply, ite_mul, mul_ite]

variable {X Y Z : ChannelFamily.{u} (Option S) k} {x y z t : Option S}
variable (i : X.index x) (j : Y.index y) (m : Z.index z) (l : LeftChannel I x y z t)

private theorem outer_col (r : RightChannel I x y z t) :
    weightedMap I hc w X (familyTensor I Y Z) t (Pi.basisFun k (FusionCopies I X.index (FusionCopies I Y.index Z.index) t) (rightTripleCopy I i j m r)) =
    (w x r.1.1 t r.2 : k) • Pi.basisFun k _
      (leftTripleCopy I j m i (⟨r.1,swapAllowed I hc r.2⟩ : LeftChannel I y z x t)) :=
  weightedMap_col I hc w _

private theorem left_col :
    familyTensorMap I (weightedMap I hc w X Y) (𝟙 Z) t (Pi.basisFun k (FusionCopies I (FusionCopies I X.index Y.index) Z.index t) (leftTripleCopy I i j m l)) =
    (w x y l.1.1 l.1.2 : k) • Pi.basisFun k _
      (leftTripleCopy I j i m (⟨⟨l.1.1, swapAllowed I hc l.1.2⟩,l.2⟩ : LeftChannel I y x z t)) := by
  simpa only [mul_one] using tensor_column_scalar I (weightedMap I hc w X Y) (𝟙 Z)
    (⟨x,y,i,j,l.1.2⟩ : FusionCopies I X.index Y.index l.1.1) m
    (⟨y,x,j,i,swapAllowed I hc l.1.2⟩ : FusionCopies I Y.index X.index l.1.1) m l.2
    (w _ _ _ l.1.2 : k) 1 (weightedMap_col I hc w _) (by rw [one_smul]; rfl)

private theorem right_col (b : RightChannel I y x z t) :
    familyTensorMap I (𝟙 Y) (weightedMap I hc w X Z) t (Pi.basisFun k (FusionCopies I Y.index (FusionCopies I X.index Z.index) t) (rightTripleCopy I j i m b)) =
    (w x z b.1.1 b.1.2 : k) • Pi.basisFun k _ (rightTripleCopy I j m i (innerFlip I hc b)) := by
  simpa only [one_mul] using tensor_column_scalar I (𝟙 Y) (weightedMap I hc w X Z) j
    (⟨x,z,i,m,b.1.2⟩ : FusionCopies I X.index Z.index b.1.1) j
    (⟨z,x,m,i,swapAllowed I hc b.1.2⟩ : FusionCopies I Z.index X.index b.1.1) b.2
    1 (w _ _ _ b.1.2 : k) (by rw [one_smul]; rfl) (weightedMap_col I hc w _)

private theorem lhs_col :
    (familyAssociator I χ H Y Z X).hom t (weightedMap I hc w X (familyTensor I Y Z) t
      ((familyAssociator I χ H X Y Z).hom t (Pi.basisFun k (FusionCopies I (FusionCopies I X.index Y.index) Z.index t) (leftTripleCopy I i j m l)))) =
    ∑ b : RightChannel I y x z t, hexLeft I χ (τ := τ) w l b •
      Pi.basisFun k _ (rightTripleCopy I j m i (innerFlip I hc b)) := by
  erw [assoc_sum I χ H X Y Z i j m l]
  simp only [map_sum, map_smul, outer_col I hc w i j m, assoc_sum I χ H Y Z X j m i, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← (innerFlip I hc (x := y) (y := x) (z := z) (t := t)).sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  simp only [hexLeft, Finset.sum_smul, innerFlip, Equiv.coe_fn_mk, mul_assoc]

private theorem rhs_col :
    familyTensorMap I (𝟙 Y) (weightedMap I hc w X Z) t ((familyAssociator I χ H Y X Z).hom t
      (familyTensorMap I (weightedMap I hc w X Y) (𝟙 Z) t (Pi.basisFun k (FusionCopies I (FusionCopies I X.index Y.index) Z.index t) (leftTripleCopy I i j m l)))) =
    ∑ b : RightChannel I y x z t, hexRight I χ (τ := τ) w l b •
      Pi.basisFun k _ (rightTripleCopy I j m i (innerFlip I hc b)) := by
  erw [left_col I hc w i j m l, map_smul, assoc_sum I χ H Y X Z j i m]
  simp only [map_sum, map_smul, right_col I hc w i j m, Finset.smul_sum, smul_smul, hexRight, mul_assoc]

private theorem read_col (f : RightChannel I y x z t → k) (a : RightChannel I y x z t) :
    (∑ b, f b • Pi.basisFun k _ (rightTripleCopy I j m i (innerFlip I hc b)))
      (rightTripleCopy I j m i (innerFlip I hc a)) = f a := by
  classical
  have hinj : Function.Injective (fun b : RightChannel I y x z t =>
    rightTripleCopy I j m i (innerFlip I hc b)) := fun p q eq =>
      Subtype.ext (Subtype.ext (congrArg FusionCopies.rightRoot eq))
  simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, hinj.eq_iff, mul_ite]

/-- On arbitrary finite sums the categorical hexagon holds exactly when its
entries on simple triples agree. Both implications use the categorical associator. -/
theorem weighted_hexagon_iff :
    (weightedCrossing (χ := χ) (H := H) I hc w).Hexagon ↔ VertexHexagon I χ (τ := τ) w := by
  constructor
  · intro h x y z t l b
    let X := strand x k
    let Y := strand y k
    let Z := strand z k
    let i : X.index x := ⟨⟨rfl⟩⟩
    let j : Y.index y := ⟨⟨rfl⟩⟩
    let m : Z.index z := ⟨⟨rfl⟩⟩
    have e := congrArg (fun f : familyTensor I (familyTensor I X Y) Z ⟶ familyTensor I Y (familyTensor I Z X) =>
        f t (Pi.basisFun k (FusionCopies I (FusionCopies I X.index Y.index) Z.index t) (leftTripleCopy I i j m l))) (h X Y Z)
    change (familyAssociator I χ H Y Z X).hom t (weightedMap I hc w X (familyTensor I Y Z) t
      ((familyAssociator I χ H X Y Z).hom t _)) = familyTensorMap I (𝟙 Y) (weightedMap I hc w X Z) t
      ((familyAssociator I χ H Y X Z).hom t (familyTensorMap I (weightedMap I hc w X Y) (𝟙 Z) t _)) at e
    erw [lhs_col, rhs_col] at e
    have eq := congrFun e (rightTripleCopy I j m i (innerFlip I hc b))
    rw [read_col, read_col] at eq
    exact eq
  · intro h X Y Z
    funext t
    apply (Pi.basisFun k _).ext
    rintro ⟨a,z,⟨x,y,i,j,ha⟩,m,ht⟩
    let l : LeftChannel I x y z t := ⟨⟨a,ha⟩,ht⟩
    exact (lhs_col I χ H hc w i j m l).trans ((Finset.sum_congr rfl fun b _ => by rw [h x y z t l b]).trans
      (rhs_col I χ H hc w i j m l).symm)

end TYSemigroups.Diagram.Braiding
