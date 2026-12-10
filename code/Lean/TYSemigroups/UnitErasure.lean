import TYSemigroups.MonoidWords

/-! # Removing and inserting a global unit in the diagram quotient

Both directions of a unit contraction are diagrams. The inverses use
cancellation and completeness of the single allowed output. Tensoring and
composing these contractions erases every global-unit occurrence in an
arbitrary boundary word.
-/

namespace TYSemigroups.Diagram.ErasedWord

open CategoryTheory
variable {A M k : Type*} [Group A] [Monoid M] [Fintype A] [Field k]
    {I : GroupIdeal A M} (R : Relations I k)

abbrev pos (W : Word M) : Diagram.Object R := ⟨W⟩

private noncomputable def wordIso {U V : Word M} (h : U = V) : pos R U ≅ pos R V :=
  eqToIso (congrArg (pos R) h)

private theorem tensor_id (U V : Word M) :
    tensorQ R (ofRaw R (Raw.id U)) (ofRaw R (Raw.id V)) = ofRaw R (Raw.id (U.append V)) := by
  rw [tensorQ_ofRaw]
  exact law_eq R (.tensor_id U V)

/-- Juxtapose two diagram isomorphisms before erasing the boundary. -/
noncomputable def positiveTensorIso {U V X Y : Word M}
    (f : pos R U ≅ pos R V) (g : pos R X ≅ pos R Y) :
    pos R (U.append X) ≅ pos R (V.append Y) where
  hom := tensorQ R f.hom g.hom
  inv := tensorQ R f.inv g.inv
  hom_inv_id := by
    change compQ R (tensorQ R f.hom g.hom) (tensorQ R f.inv g.inv) = _
    rw [← tensorQ_interchange]
    change tensorQ R (f.hom ≫ f.inv) (g.hom ≫ g.inv) = _
    rw [f.hom_inv_id, g.hom_inv_id]; exact tensor_id R _ _
  inv_hom_id := by
    change compQ R (tensorQ R f.inv g.inv) (tensorQ R f.hom g.hom) = _
    rw [← tensorQ_interchange]
    change tensorQ R (f.inv ≫ f.hom) (g.inv ≫ g.hom) = _
    rw [f.inv_hom_id, g.inv_hom_id]; exact tensor_id R _ _

private noncomputable def singleVertexIso (x y t : Option M)
    (h : ∀ z, z ∈ outputs I x y ↔ z = t) :
    pos R ((Word.one x).append (Word.one y)) ≅ pos R (Word.one t) := by
  classical
  let v : outputs I x y := ⟨t, (h t).mpr rfl⟩
  refine ⟨ofRaw R (Raw.proj x y v), ofRaw R (Raw.incl x y v), ?_, vertex_cancel R x y v⟩
  change compQ R (ofRaw R (Raw.proj x y v)) (ofRaw R (Raw.incl x y v)) = _
  have hv : ∀ b : outputs I x y, b = v := fun b => Subtype.ext ((h b).mp b.property)
  have H := vertex_complete R x y
  rwa [Finset.sum_eq_single v (fun b _ hb => False.elim (hb (hv b))) (by simp)] at H

/-- The prescribed projection and inclusion for a global unit on the left. -/
noncomputable def leftVertex (x : Option M) :
    pos R ((Word.one (some 1)).append (Word.one x)) ≅ pos R (Word.one x) :=
  singleVertexIso R _ _ _ (by intro z; cases x <;> simp [outputs, FusionRules.simple])

/-- The prescribed projection and inclusion for a global unit on the right. -/
noncomputable def rightVertex (x : Option M) :
    pos R ((Word.one x).append (Word.one (some 1))) ≅ pos R (Word.one x) :=
  singleVertexIso R _ _ _ (by intro z; cases x <;> simp [outputs, FusionRules.simple])

/-- Remove a left endpoint unit by fusing it with the adjacent first strand. -/
noncomputable def leftContract : (W : Word M) → pos R ((Word.one (some 1)).append W) ≅ pos R W
  | ⟨x, []⟩ => leftVertex R x
  | ⟨x, y::ys⟩ => positiveTensorIso R (leftVertex R x) (Iso.refl (pos R ⟨y,ys⟩))

/-- Remove a right endpoint unit by fusing it with the adjacent last strand. -/
noncomputable def rightContract : (W : Word M) → pos R (W.append (Word.one (some 1))) ≅ pos R W
  | ⟨x, []⟩ => rightVertex R x
  | ⟨x, y::ys⟩ => positiveTensorIso R (Iso.refl (pos R (.one x))) (rightContract ⟨y,ys⟩)

/-- The comparison from concatenated representatives to the representative of
the concatenation. For two nonempty lists it is the identity. -/
noncomputable def appendContract : (U V : ErasedWord M) →
    pos R ((rep U).append (rep V)) ≅ pos R (rep (U ++ V))
  | [], V => leftContract R (rep V)
  | x::xs, [] => (rightContract R (rep (x::xs))) ≪≫ wordIso R (by simp)
  | x::xs, y::ys => wordIso R (by simp [Word.append, rep, List.map_append])

/-- An explicit isomorphism from each positive word to its reduced
representative, formed by deleting global-unit strands. -/
noncomputable def eraseIso : (W : Word M) → pos R W ≅ pos R (rep (erase (W.head :: W.tail)))
  | ⟨x, []⟩ => wordIso R (by simp [erase, Word.one])
  | ⟨x, y::ys⟩ =>
    positiveTensorIso R (wordIso R (rep_strand x).symm) (eraseIso ⟨y,ys⟩) ≪≫
      appendContract R (strand x) (erase (y::ys))

instance : (toPositive R).EssSurj where
  mem_essImage W := ⟨⟨erase (W.word.head :: W.word.tail)⟩, ⟨(eraseIso R W.word).symm⟩⟩

instance : (toPositive R).IsEquivalence where

/-- The categories before and after global-unit erasure have equivalent
underlying linear categories. This uses only the binary vertex laws. -/
noncomputable def positiveEquivalence : Object R ≌ Diagram.Object R := (toPositive R).asEquivalence

/-- Juxtaposition of diagrams on reduced boundaries: insert any necessary
representative unit, juxtapose, then contract at the target. -/
noncomputable def tensorHom {U V X Y : ErasedWord M} (f : Hom R U V) (g : Hom R X Y) :
    Hom R (U ++ X) (V ++ Y) :=
  (appendContract R U X).inv ≫ (tensorQ R f g : pos R ((rep U).append (rep X)) ⟶
    pos R ((rep V).append (rep Y))) ≫ (appendContract R V Y).hom

@[simp] theorem tensorHom_id (U V : ErasedWord M) :
    tensorHom R (U := U) (V := U) (X := V) (Y := V)
      (ofRaw R (Raw.id (rep U))) (ofRaw R (Raw.id (rep V))) =
      ofRaw R (Raw.id (rep (U ++ V))) := by
  unfold tensorHom
  rw [tensor_id]; change _ ≫ 𝟙 _ ≫ _ = 𝟙 _
  simp

/-- Interchange on all reduced words, including words with empty boundary. -/
theorem tensorHom_comp {U V W X Y Z : ErasedWord M} (f : Hom R U V) (g : Hom R V W)
    (p : Hom R X Y) (q : Hom R Y Z) :
    tensorHom R (U := U) (V := W) (X := X) (Y := Z) (compQ R f g) (compQ R p q) =
    compQ R (tensorHom R (U := U) (V := V) (X := X) (Y := Y) f p)
      (tensorHom R (U := V) (V := W) (X := Y) (Y := Z) g q) := by
  rw [tensorHom, tensorQ_interchange]
  change _ ≫ (_ ≫ _) ≫ _ = (_ ≫ _ ≫ _) ≫ (_ ≫ _ ≫ _)
  simp

end TYSemigroups.Diagram.ErasedWord
