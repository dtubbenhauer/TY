import TYSemigroups.ChannelTensor
import TYSemigroups.RotationChannels

/-! Expand a change of simple channels on arbitrary copies in graded objects.
The three exterior simple roots and their copy indices are fixed. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S)
variable {X Y Z : Option S → Type*}

def leftTripleCopy {x y z t : Option S} (i : X x) (j : Y y) (l : Z z)
    (e : LeftChannel I x y z t) : FusionCopies I (FusionCopies I X Y) Z t :=
  ⟨e.1.1,z,⟨x,y,i,j,e.1.2⟩,l,e.2⟩

def rightTripleCopy {x y z t : Option S} (i : X x) (j : Y y) (l : Z z)
    (e : RightChannel I x y z t) : FusionCopies I X (FusionCopies I Y Z) t :=
  ⟨x,e.1.1,i,⟨y,z,j,l,e.1.2⟩,e.2⟩

abbrev SimpleChannelMap := ∀ x y z t : Option S, (LeftChannel I x y z t →₀ k) →ₗ[k]
  (RightChannel I x y z t →₀ k)
abbrev ReverseChannelMap := ∀ x y z t : Option S, (RightChannel I x y z t →₀ k) →ₗ[k]
  (LeftChannel I x y z t →₀ k)

/-- Apply the prescribed simple-channel matrix at the three child labels. -/
noncomputable def liftChannelMap (F : SimpleChannelMap (k := k) I) (t : Option S) :
    (FusionCopies I (FusionCopies I X Y) Z t →₀ k) →ₗ[k]
    (FusionCopies I X (FusionCopies I Y Z) t →₀ k) :=
  Finsupp.linearCombination k (fun c =>
    (Finsupp.lmapDomain k k (rightTripleCopy I c.leftTree.leftTree c.leftTree.rightTree c.rightTree))
      (F _ _ _ _ (Finsupp.single ⟨⟨c.leftRoot,c.leftTree.allowed⟩,c.allowed⟩ 1)))

noncomputable def liftReverseMap (G : ReverseChannelMap (k := k) I) (t : Option S) :
    (FusionCopies I X (FusionCopies I Y Z) t →₀ k) →ₗ[k]
    (FusionCopies I (FusionCopies I X Y) Z t →₀ k) :=
  Finsupp.linearCombination k (fun c =>
    (Finsupp.lmapDomain k k (leftTripleCopy I c.leftTree c.rightTree.leftTree c.rightTree.rightTree))
      (G _ _ _ _ (Finsupp.single ⟨⟨c.rightRoot,c.rightTree.allowed⟩,c.allowed⟩ 1)))

theorem liftChannelMap_vertex (F : SimpleChannelMap (k := k) I) {x y z t : Option S}
    (i : X x) (j : Y y) (l : Z z) (v : LeftChannel I x y z t →₀ k) :
    liftChannelMap I F t (Finsupp.lmapDomain k k (leftTripleCopy I i j l) v) =
      Finsupp.lmapDomain k k (rightTripleCopy I i j l) (F _ _ _ _ v) := by
  apply DFunLike.congr_fun (f := (liftChannelMap I F t).comp (Finsupp.lmapDomain k k (leftTripleCopy I i j l)))
      (g := (Finsupp.lmapDomain k k (rightTripleCopy I i j l)) ∘ₗ (F x y z t)) _ v
  apply Finsupp.lhom_ext'
  intro e
  apply LinearMap.ext_ring
  simp [liftChannelMap, leftTripleCopy]

theorem liftReverseMap_vertex (G : ReverseChannelMap (k := k) I) {x y z t : Option S}
    (i : X x) (j : Y y) (l : Z z) (v : RightChannel I x y z t →₀ k) :
    liftReverseMap I G t (Finsupp.lmapDomain k k (rightTripleCopy I i j l) v) =
      Finsupp.lmapDomain k k (leftTripleCopy I i j l) (G _ _ _ _ v) := by
  apply DFunLike.congr_fun (f := (liftReverseMap I G t).comp (Finsupp.lmapDomain k k (rightTripleCopy I i j l)))
      (g := (Finsupp.lmapDomain k k (leftTripleCopy I i j l)) ∘ₗ (G x y z t)) _ v
  apply Finsupp.lhom_ext'
  intro e
  apply LinearMap.ext_ring
  simp [liftReverseMap, rightTripleCopy]

/-- The blockwise change of association on arbitrary finite families. -/
noncomputable def liftChannelEquiv
    (F : ∀ x y z t, (LeftChannel I x y z t →₀ k) ≃ₗ[k] (RightChannel I x y z t →₀ k))
    (X Y Z : Option S → Type*) (t : Option S) :
    (FusionCopies I (FusionCopies I X Y) Z t →₀ k) ≃ₗ[k] (FusionCopies I X (FusionCopies I Y Z) t →₀ k) :=
  LinearEquiv.ofLinear (liftChannelMap (X := X) (Y := Y) (Z := Z) I (fun x y z t => (F x y z t).toLinearMap) t)
    (liftReverseMap (X := X) (Y := Y) (Z := Z) I (fun x y z t => (F x y z t).symm.toLinearMap) t)
    (by
      apply Finsupp.lhom_ext'
      intro c
      apply LinearMap.ext_ring
      rcases c with ⟨x,o,i,⟨y,z,j,l,h⟩,ht⟩
      let e : RightChannel I x y z t := ⟨⟨o,h⟩,ht⟩
      change liftChannelMap I (fun x y z t => (F x y z t).toLinearMap) t (liftReverseMap I (fun x y z t => (F x y z t).symm.toLinearMap) t (Finsupp.single (rightTripleCopy I i j l e) 1)) =
        Finsupp.single (rightTripleCopy I i j l e) 1
      rw [show Finsupp.single (rightTripleCopy I i j l e) (1:k) =
        Finsupp.lmapDomain k k (rightTripleCopy I i j l) (Finsupp.single e 1) by simp]
      rw [liftReverseMap_vertex, liftChannelMap_vertex]
      simp)
    (by
      apply Finsupp.lhom_ext'
      intro c
      apply LinearMap.ext_ring
      rcases c with ⟨o,z,⟨x,y,i,j,h⟩,l,ht⟩
      let e : LeftChannel I x y z t := ⟨⟨o,h⟩,ht⟩
      change liftReverseMap I (fun x y z t => (F x y z t).symm.toLinearMap) t (liftChannelMap I (fun x y z t => (F x y z t).toLinearMap) t (Finsupp.single (leftTripleCopy I i j l e) 1)) =
        Finsupp.single (leftTripleCopy I i j l e) 1
      rw [show Finsupp.single (leftTripleCopy I i j l e) (1:k) =
        Finsupp.lmapDomain k k (leftTripleCopy I i j l) (Finsupp.single e 1) by simp]
      rw [liftChannelMap_vertex, liftReverseMap_vertex]
      simp)

end TYSemigroups.Diagram
