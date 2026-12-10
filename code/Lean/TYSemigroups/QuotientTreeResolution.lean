import TYSemigroups.QuotientTrees
import Mathlib.Data.Fintype.BigOperators

/-!
# Resolution of a fixed bracketing in the diagram quotient

The index includes the output root. At a join we sum over a labelling of
each child and an admissible output of their two roots. Each step uses the
binary vertex equations in the presented Hom space.
-/

namespace TYSemigroups.Diagram.FusionProjection

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

abbrev Labelled (I : GroupIdeal A S) (T : FreeMagma (Option S)) := Σ x, FusionProjection I T x

private def leafEquiv (x : Option S) : Labelled I (.of x) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨x,.leaf x⟩
  left_inv := by rintro ⟨_, t⟩; cases t; rfl
  right_inv _ := rfl

private def joinEquiv (l r : FreeMagma (Option S)) :
    Labelled I (.mul l r) ≃ Σ p : Labelled I l, Σ q : Labelled I r, outputs I p.1 q.1 where
  toFun
    | ⟨_, .join p q z⟩ => ⟨⟨_,p⟩, ⟨_,q⟩, z⟩
  invFun
    | ⟨⟨_,p⟩, ⟨_,q⟩, z⟩ => ⟨_,.join p q z⟩
  left_inv := by rintro ⟨_,t⟩; cases t; rfl
  right_inv := by rintro ⟨⟨_,p⟩,⟨_,q⟩,z⟩; rfl

noncomputable instance labelledFintype :
    (T : FreeMagma (Option S)) → Fintype (Labelled I T)
  | .of x => Fintype.ofEquiv Unit (leafEquiv x).symm
  | .mul l r => by
    letI := labelledFintype l
    letI := labelledFintype r
    exact Fintype.ofEquiv _ (joinEquiv l r).symm

private theorem vertex_sum_between {X Y : Word S} {x y : Option S}
    (f : Hom R X ((Word.one x).append (.one y))) (g : Hom R ((Word.one x).append (.one y)) Y) :
    (∑ z : outputs I x y,
      compQ R (compQ R f (ofRaw R (Raw.proj x y z)))
        (compQ R (ofRaw R (Raw.incl x y z)) g)) = compQ R f g := by
  have h := congrArg (fun t => compQ R f (compQ R t g)) (vertex_complete R x y)
  simpa only [map_sum, LinearMap.sum_apply, compQ_assoc, compQ_id_left] using h

/-- Every identity on a nonempty bracketed word is a sum of actual tree pairs. -/
theorem complete (T : FreeMagma (Option S)) :
    (∑ p : Labelled I T, compQ R (p.2.project R) (p.2.includeTree R)) =
      ofRaw R (Raw.id (fusionWord T)) := by
  induction T using FreeMagma.rec with
  | of x =>
    rw [← (leafEquiv (I := I) x).symm.sum_comp]
    simp only [Fintype.sum_unique]
    exact compQ_id_left R (ofRaw R (Raw.id (Word.one x)))
  | mul l r hl hr =>
    rw [← (joinEquiv (I := I) l r).symm.sum_comp]
    simp only [Fintype.sum_sigma]
    change (∑ p : Labelled I l, ∑ q : Labelled I r, ∑ z : outputs I p.1 q.1,
      compQ R (compQ R (tensorQ R (p.2.project R) (q.2.project R)) (ofRaw R (Raw.proj _ _ z)))
        (compQ R (ofRaw R (Raw.incl _ _ z)) (tensorQ R (p.2.includeTree R) (q.2.includeTree R)))) = _
    simp_rw [vertex_sum_between, ← tensorQ_interchange]
    have tot := congrArg₂ (fun f g => tensorQ R f g) hl hr
    simp only [map_sum, LinearMap.sum_apply] at tot
    rw [Finset.sum_comm]
    exact tot.trans ((tensorQ_ofRaw R _ _).trans (law_eq R (.tensor_id _ _)))

/-- Two distinct labellings of the same bracketing cancel to zero, also if
their root words differ. -/
theorem orthogonal {T : FreeMagma (Option S)} {x y : Option S}
    (p : FusionProjection I T x) (q : FusionProjection I T y)
    (hne : (⟨x,p⟩ : Labelled I T) ≠ ⟨y,q⟩) :
    compQ R (p.includeTree R) (q.project R) = 0 := by
  induction p generalizing y with
  | leaf a => cases q; exact (hne rfl).elim
  | @join l r a b p q z hp hq =>
    cases ‹FusionProjection I (.mul l r) y› with
    | @join _ _ a' b' p' q' z' =>
      change compQ R
        (compQ R (ofRaw R (Raw.incl a b z)) (tensorQ R (p.includeTree R) (q.includeTree R)))
        (compQ R (tensorQ R (p'.project R) (q'.project R)) (ofRaw R (Raw.proj a' b' z'))) = 0
      rw [compQ_assoc, ← compQ_assoc R (tensorQ R (p.includeTree R) (q.includeTree R)),
        ← tensorQ_interchange]
      by_cases h₁ : (⟨a,p⟩ : Labelled I l) = ⟨a',p'⟩
      · cases h₁
        by_cases h₂ : (⟨b,q⟩ : Labelled I r) = ⟨b',q'⟩
        · cases h₂
          rw [p.cancel, q.cancel, tensorQ_ofRaw]
          have hid := law_eq R (.tensor_id (Word.one a) (Word.one b))
          change ofRaw R _ = ofRaw R _ at hid
          rw [hid, compQ_id_left]
          apply vertex_orthogonal
          rintro rfl
          exact hne rfl
        · rw [hq q' h₂]
          simp
      · rw [hp p' h₁]
        simp

end TYSemigroups.Diagram.FusionProjection
