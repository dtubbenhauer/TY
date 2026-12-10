import TYSemigroups.RedSites

/-! Interchange proves commutation of any two disjoint binary diagrams.
Tensor powers of length zero are not used at either boundary. -/

open CategoryTheory
namespace TYSemigroups.Diagram.RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

private theorem castEnd_trans {X Y Z : Word S} (p : X = Y) (q : Y = Z) (f : EndWord R X) :
    castEnd R q (castEnd R p f) = castEnd R (p.trans q) f := by cases p; cases q; rfl

private theorem tensorRight_cast {X Y : Word S} (p : X = Y) (Z : Word S) (f : EndWord R X) :
    tensorRight R Y Z (castEnd R p f) =
      castEnd R (congrArg (·.append Z) p) (tensorRight R X Z f) := by cases p; rfl

private theorem tensorRight_assoc (X Y Z : Word S) (f : EndWord R X) :
    castEnd R (Word.append_assoc X Y Z) (tensorRight R (X.append Y) Z (tensorRight R X Y f)) =
      tensorRight R X (Y.append Z) f := by
  rw [castEnd_apply]
  change castQ _ _ (tensorQ R (tensorQ R f (ofRaw R (Raw.id Y))) (ofRaw R (Raw.id Z))) =
    tensorQ R f (ofRaw R (Raw.id (Y.append Z)))
  rw [tensorQ_assoc]
  exact congrArg (tensorQ R f) ((wordSemigroupal R).tensor_id ⟨Y⟩ ⟨Z⟩)

/-- Extending twice is the identity on a two-strand suffix. -/
theorem extend_extend (d : ℕ) (f : B R d) :
    extend R (d+1) (extend R d f) =
    castEnd R (atEndWord (d+1)) (tensorRight R (word d) ThreeRedTrees.pair f) := by
  change castEnd R _ (tensorRight R _ _ (castEnd R _ (tensorRight R _ _ f))) = _
  rw [tensorRight_cast, castEnd_trans, ← tensorRight_assoc]
  rw [castEnd_trans]

private theorem tensor_disjoint (X Y : Word S) (f : EndWord R X) (g : EndWord R Y) :
    Commute (tensorRight R X Y f) (tensorLeft R X Y g) := by
  change compQ R (tensorQ R (ofRaw R (Raw.id X)) g) (tensorQ R f (ofRaw R (Raw.id Y))) =
    compQ R (tensorQ R f (ofRaw R (Raw.id Y))) (tensorQ R (ofRaw R (Raw.id X)) g)
  rw [← tensorQ_interchange, ← tensorQ_interchange, compQ_id_left, compQ_id_right,
    compQ_id_left, compQ_id_right]

/-- Two unused right-most strands leave room for an independent binary operator. -/
theorem extend_extend_commute (d : ℕ) (f : B R d) (g : B R 0) :
    Commute (extend R (d+1) (extend R d f)) (atEnd R (d+1) g) := by
  rw [extend_extend]
  exact (tensor_disjoint R _ _ f g).map (castEnd R (atEndWord (d+1)))

/-- Disjoint placement commutes for arbitrary diagrams on a pair of red strands. -/
theorem place_disjoint (d : ℕ) (i j : Fin (d+1)) (h : i.val + 1 < j.val) (f g : B R 0) :
    Commute (place R d i f) (place R d j g) := by
  induction d with
  | zero => omega
  | succ d ih =>
    induction j using Fin.lastCases with
    | cast j =>
      induction i using Fin.lastCases with
      | cast i =>
        rw [place_castSucc, place_castSucc]
        exact (ih i j h).map _
      | last => simp only [Fin.val_last, Fin.coe_castSucc] at h; omega
    | last =>
      cases d with
      | zero => simp only [Fin.val_last] at h; omega
      | succ d =>
        induction i using Fin.lastCases with
        | last => simp at h
        | cast i =>
          induction i using Fin.lastCases with
          | last => simp at h
          | cast i => simpa only [place_castSucc, place_last] using
              extend_extend_commute R d (place R d i f) g

/-- Relation (6C.4), in increasing site order. -/
theorem u_disjoint (χ : TYBicharacter A k) (d : ℕ) (i j : Fin (d+1))
    (h : i.val + 1 < j.val) (x y : A) :
    Commute (u R χ d i x) (u R χ d j y) := by
  rw [u_place R χ d i, u_place R χ d j]
  exact place_disjoint R d i j h _ _

end TYSemigroups.Diagram.RedSites
