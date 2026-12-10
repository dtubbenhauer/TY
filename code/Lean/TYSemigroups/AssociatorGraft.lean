import TYSemigroups.SimpleSplitting

/-! Applying the simple associator at the root of three arbitrary subtrees.
The three child maps may be any diagram morphisms with the indicated sources. -/

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
variable (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
variable (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ

private theorem cast_post {U V W W' : Word S} (h : W = W') (a : Hom D U V) (b : Hom D V W) :
    castQ rfl h (compQ D a b) = compQ D a (castQ rfl h b) := by cases h; rfl

set_option maxHeartbeats 800000 in
theorem associator_grafted {x y z t : Option S} {U V W : Word S}
    (P : Hom D (.one x) U) (Q : Hom D (.one y) V) (R : Hom D (.one z) W)
    (e : LeftChannel I x y z t) :
    castQ rfl (Word.append_assoc U V W)
      (compQ D (ofRaw D (Raw.incl e.1.1 z ⟨t,e.2⟩))
        (tensorQ D (compQ D (ofRaw D (Raw.incl x y e.1)) (tensorQ D P Q)) R)) =
    (Finsupp.linearCombination k (fun f : RightChannel I x y z t =>
      compQ D (ofRaw D (Raw.incl x f.1.1 ⟨t,f.2⟩))
        (tensorQ D P (compQ D (ofRaw D (Raw.incl y z f.1)) (tensorQ D Q R)))))
      (simpleAssociator I χ hτ x y z t (Finsupp.single e 1)) := by
  let a := ofRaw D (Raw.incl e.1.1 z ⟨t,e.2⟩)
  let b := ofRaw D (Raw.incl x y e.1)
  let iz := ofRaw D (Raw.id (.one z))
  let G := tensorQ D P (tensorQ D Q R)
  let g := (compQ D (U := .one t)).flip G
  let J : RightChannel I x y z t → Hom D (.one t) (U.append (V.append W)) := fun f =>
    compQ D (ofRaw D (Raw.incl x f.1.1 ⟨t,f.2⟩))
      (tensorQ D P (compQ D (ofRaw D (Raw.incl y z f.1)) (tensorQ D Q R)))
  let C := (Finsupp.domLCongr (R := k) (M := k) (rightChannelTree I x y z t)).toLinearMap
  have factor : Finsupp.linearCombination k J =
      g.comp ((realizeSplits I χ (τ := τ) (rightShape x y z) t).comp C) := by
    apply Finsupp.lhom_ext'
    intro f
    apply LinearMap.ext_ring
    change Finsupp.linearCombination k J (Finsupp.single f 1) =
      compQ D (realizeSplits I χ (rightShape x y z) t
        (Finsupp.domLCongr (R := k) (rightChannelTree I x y z t) (Finsupp.single f 1))) G
    rw [Finsupp.linearCombination_single, Finsupp.domLCongr_single, realizeSplits_single, one_smul,
      one_smul, rightChannelTree_include]
    let h₁ := ofRaw D (Raw.incl x f.1.1 ⟨t,f.2⟩)
    let h₂ := ofRaw D (Raw.incl y z f.1)
    let ix := ofRaw D (Raw.id (.one x))
    have j := tensorQ_interchange ix P h₂ (tensorQ D Q R)
    have hj : compQ D ix P = P := compQ_id_left D P
    rw [hj] at j
    exact (congrArg (compQ D h₁) j).trans (compQ_assoc D h₁ (tensorQ D ix h₂) G).symm
  have inner : tensorQ D (compQ D b (tensorQ D P Q)) R =
      compQ D (tensorQ D b iz) (tensorQ D (tensorQ D P Q) R) := by
    have j := tensorQ_interchange b (tensorQ D P Q) iz R
    have hj : compQ D iz R = R := compQ_id_left D R
    rwa [hj] at j
  let Φ := simpleAssociator I χ hτ x y z t (Finsupp.single e 1)
  change castQ rfl _ (compQ D a (tensorQ D (compQ D b (tensorQ D P Q)) R)) =
    Finsupp.linearCombination k J Φ
  rw [factor]
  change _ = compQ D (realizeSplits I χ (rightShape x y z) t (C Φ)) G
  have H : realizeSplits I χ (rightShape x y z) t (C Φ) =
      compQ D a (tensorQ D b iz) :=
    (simpleAssociator_realizes I χ hτ x y z t e).trans (leftChannelTree_include I χ x y z t e)
  rw [H,inner]
  have HA := compQ_assoc D a (tensorQ D b iz) (tensorQ D (tensorQ D P Q) R)
  rw [← HA, cast_post I χ (τ := τ) (Word.append_assoc U V W) (compQ D a (tensorQ D b iz))]
  exact congrArg (compQ D (compQ D a (tensorQ D b iz))) (tensorQ_assoc P Q R)

end TYSemigroups.Diagram
