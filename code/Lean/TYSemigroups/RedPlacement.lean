import TYSemigroups.MixedWordData
import TYSemigroups.PositiveSemigroupal
import TYSemigroups.ThreeRedTrees

/-! Placing an endomorphism of two red strands on consecutive strands
of a positive word. Unused boundary intervals of length zero require no
strand or identity element of the ambient semigroup. -/

open CategoryTheory
namespace TYSemigroups.Diagram.RedSites

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

/-- The boundary on `d+2` red strands. -/
abbrev word (d : ℕ) : Word S := Word.redPower (d+2) (by omega)

abbrev EndWord (W : Word S) := CategoryTheory.End (Object.mk (R := R) W)
abbrev B (d : ℕ) := EndWord R (word d)

/-- Identify endomorphism algebras along an equality of boundary words. -/
def castEnd {U V : Word S} (h : U = V) : EndWord R U →ₐ[k] EndWord R V := by
  subst V
  exact AlgHom.id _ _

theorem castEnd_apply {U V : Word S} (h : U = V) (f : EndWord R U) :
    castEnd R h f = castQ h h f := by cases h; rfl

/-- Add an unchanged nonempty word to the right of an endomorphism. -/
noncomputable def tensorRight (U V : Word S) : EndWord R U →ₐ[k] EndWord R (U.append V) :=
  AlgHom.ofLinearMap ((tensorQ R).flip (ofRaw R (Raw.id V)))
    ((wordSemigroupal R).tensor_id ⟨U⟩ ⟨V⟩) (fun f g => by
      change tensorQ R (compQ R g f) (ofRaw R (Raw.id V)) = compQ R (tensorQ R g _) (tensorQ R f _)
      rw [← tensorQ_interchange, compQ_id_left])

/-- Add an unchanged nonempty word to the left of an endomorphism. -/
noncomputable def tensorLeft (U V : Word S) : EndWord R V →ₐ[k] EndWord R (U.append V) :=
  AlgHom.ofLinearMap (tensorQ R (ofRaw R (Raw.id U)))
    ((wordSemigroupal R).tensor_id ⟨U⟩ ⟨V⟩) (fun f g => by
      change tensorQ R (ofRaw R (Raw.id U)) (compQ R g f) = compQ R (tensorQ R _ g) (tensorQ R _ f)
      rw [← tensorQ_interchange, compQ_id_left])

omit [Semigroup S] in
theorem append_redPower {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (Word.redPower (S := S) m hm).append (Word.redPower n hn) =
      Word.redPower (m+n) (by omega) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Word.append, Word.redPower, Nat.add_one_sub_one]
  congr 1
  rw [← List.replicate_succ, ← List.replicate_add]
  congr 1
  omega

omit [Semigroup S] in
theorem extendWord (d : ℕ) :
    (word (S := S) d).append (Word.one none) = word (d+1) :=
  append_redPower (by omega : 0 < d+2) (by decide : 0 < 1)

omit [Semigroup S] in
theorem atEndWord (d : ℕ) :
    (Word.redPower (S := S) (d+1) (by omega)).append ThreeRedTrees.pair = word (d+1) :=
  append_redPower (by omega : 0 < d+1) (by decide : 0 < 2)

/-- Append a single red strand to an endomorphism. -/
noncomputable def extend (d : ℕ) : B R d →ₐ[k] B R (d+1) :=
  (castEnd R (extendWord d)).comp (tensorRight R _ _)

/-- Place a binary endomorphism at the very end of `d+3` strands. -/
noncomputable def atEnd (d : ℕ) : B R 0 →ₐ[k] B R (d+1) :=
  (castEnd R (atEndWord d)).comp (tensorLeft R _ _)

/-- Site `i.val+1` on `d+2` red strands. Recursion appends unchanged red
strands on the right, stopping either at the binary word or at a final pair. -/
noncomputable def place : (d : ℕ) → Fin (d+1) → B R 0 →ₐ[k] B R d
  | 0, _ => AlgHom.id _ _
  | d+1, i => Fin.lastCases (atEnd R d) (fun j => (extend R d).comp (place d j)) i

@[simp] theorem place_zero (i : Fin 1) (f : B R 0) : place R 0 i f = f := rfl

@[simp] theorem place_castSucc (d : ℕ) (i : Fin (d+1)) (f : B R 0) :
    place R (d+1) i.castSucc f = extend R d (place R d i f) := by
  simp [place]

@[simp] theorem place_last (d : ℕ) (f : B R 0) :
    place R (d+1) (Fin.last (d+1)) f = atEnd R d f := by simp [place]

end TYSemigroups.Diagram.RedSites
