import TYSemigroups.UnitErasure

/-! Binary generators on reduced words, including a vertex whose output is
the global unit. The global unit input acts as an identity after erasure. -/
open CategoryTheory
namespace TYSemigroups.Diagram.ErasedWord

variable {A S k : Type*} [Group A] [Monoid S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

private noncomputable def liftStrand (x : Option S) : pos R (rep (strand x)) ≅ pos R (.one x) :=
  eqToIso (congrArg (pos R) (rep_strand x))

/-- Transport of the incident singleton strands at a trivalent generator. -/
private noncomputable def atStrands {x y : Option S} (U V : ErasedWord S)
    (hu : rep U = Word.one x) (hv : rep V = Word.one y) :
    pos R (rep (U ++ V)) ≅ pos R ((Word.one x).append (Word.one y)) :=
  (appendContract R U V).symm ≪≫ positiveTensorIso R
    (eqToIso (congrArg (pos R) hu)) (eqToIso (congrArg (pos R) hv))

/-- The two incident strands before unit contraction at their inputs. -/
private noncomputable def binaryBoundary (x y : Option S) :
    pos R (rep (strand x ++ strand y)) ≅ pos R ((Word.one x).append (Word.one y)) :=
  atStrands R _ _ (rep_strand x) (rep_strand y)

noncomputable def fusionVertex (x y : Option S) (t : outputs I x y) :
    Hom R (strand x ++ strand y) (strand t.val) :=
  (binaryBoundary R x y).hom ≫ (ofRaw R (Raw.proj x y t) : pos R _ ⟶ pos R _) ≫
    (liftStrand R t.val).inv

noncomputable def splittingVertex (x y : Option S) (t : outputs I x y) :
    Hom R (strand t.val) (strand x ++ strand y) :=
  (liftStrand R t.val).hom ≫ (ofRaw R (Raw.incl x y t) : pos R _ ⟶ pos R _) ≫
    (binaryBoundary R x y).inv

theorem splitting_fusion (x y : Option S) (t : outputs I x y) :
    compQ R (splittingVertex R x y t) (fusionVertex R x y t) = ofRaw R (Raw.id _) := by
  have h : (ofRaw R (Raw.incl x y t) : pos R _ ⟶ pos R _) ≫ ofRaw R (Raw.proj x y t) =
      𝟙 (pos R (.one t.val)) := vertex_cancel R x y t
  change ((liftStrand R t.val).hom ≫ _ ≫ (binaryBoundary R x y).inv) ≫
    (binaryBoundary R x y).hom ≫ _ ≫ (liftStrand R t.val).inv = 𝟙 _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h' := congrArg (fun f => f ≫ (liftStrand R t.val).inv) h
  simp only [Category.assoc, Category.id_comp] at h'
  rw [h', Iso.hom_inv_id]

theorem fusion_splitting_complete (x y : Option S) :
    ∑ t : outputs I x y, compQ R (fusionVertex R x y t) (splittingVertex R x y t) =
      ofRaw R (Raw.id _) := by
  let W := pos R ((Word.one x).append (Word.one y))
  have h : (∑ t : outputs I x y, (ofRaw R (Raw.proj x y t) : W ⟶ pos R (.one t.val)) ≫
    ofRaw R (Raw.incl x y t)) = 𝟙 W := vertex_complete R x y
  calc
    _ = ∑ t : outputs I x y, (binaryBoundary R x y).hom ≫
        ((ofRaw R (Raw.proj x y t) : W ⟶ pos R (.one t.val)) ≫ ofRaw R (Raw.incl x y t)) ≫
          (binaryBoundary R x y).inv := by
      apply Finset.sum_congr rfl
      intro t _
      change ((binaryBoundary R x y).hom ≫ _ ≫ (liftStrand R t.val).inv) ≫
        (liftStrand R t.val).hom ≫ _ ≫ (binaryBoundary R x y).inv = _
      simp [Category.assoc]
    _ = _ := by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, h, Category.id_comp]
      exact (binaryBoundary R x y).hom_inv_id

/-- Canonical output of fusion with the ambient unit on the left. -/
def leftUnitOutput (x : Option S) : outputs I (some 1) x :=
  ⟨x, by cases x <;> simp [outputs, FusionRules.simple]⟩

/-- Canonical output of fusion with the ambient unit on the right. -/
def rightUnitOutput (x : Option S) : outputs I x (some 1) :=
  ⟨x, by cases x <;> simp [outputs, FusionRules.simple]⟩

private theorem positiveTensorIso_refl (U V : Word S) :
    positiveTensorIso R (Iso.refl (pos R U)) (Iso.refl (pos R V)) = Iso.refl (pos R (U.append V)) := by
  apply Iso.ext
  change tensorQ R (ofRaw R (.id _)) (ofRaw R (.id _)) = ofRaw R (.id _)
  rw [tensorQ_ofRaw]
  exact law_eq R (.tensor_id _ _)

private theorem unitBranchLeft (x : Option S) :
    ((leftVertex R x).inv ≫ (positiveTensorIso R (Iso.refl (pos R (.one (some 1))))
      (Iso.refl (pos R (.one x)))).hom) ≫ (leftVertex R x).hom ≫ 𝟙 _ = 𝟙 _ := by
  rw [positiveTensorIso_refl]
  simp

private theorem atStrands_left (x : Option S) (U V : ErasedWord S)
    (hu : rep U = Word.one (some (1 : S))) (hv : rep V = Word.one x) (hU : U = []) :
    (atStrands R U V hu hv).hom ≫ (leftVertex R x).hom ≫ eqToHom (congrArg (pos R) hv.symm) =
      eqToHom (congrArg (fun W => pos R (rep W)) (show U ++ V = V by simp [hU])) := by
  subst U
  cases V with
  | nil =>
    have hx : some (1 : S) = x := congrArg Word.head hv
    subst x
    exact unitBranchLeft R (some 1)
  | cons a as =>
    have hx : a.val = x := congrArg Word.head hv
    subst x
    cases as with
    | nil => exact unitBranchLeft R a.val
    | cons b bs => simp [rep, Word.one] at hv

/-- A projection with the global unit on its left input erases to the
identity, with the source identified by list concatenation. -/
theorem fusion_left_unit (x : Option S) :
    fusionVertex R (some 1) x (leftUnitOutput (I := I) x) =
      eqToHom (congrArg (fun W => pos R (rep W)) (show strand (some (1 : S)) ++ strand x =
        strand x by simp)) :=
  atStrands_left R x _ _ (rep_strand _) (rep_strand _) strand_unit

private theorem unitBranchRight (x : Option S) :
    (((Iso.refl _).inv ≫ (rightVertex R x).inv) ≫
       (positiveTensorIso R (Iso.refl (pos R (.one x))) (Iso.refl (pos R (.one (some 1))))).hom) ≫
       (rightVertex R x).hom ≫ 𝟙 _ = 𝟙 _ := by
  rw [positiveTensorIso_refl]
  simp

private theorem atStrands_right (x : Option S) (U V : ErasedWord S)
    (hu : rep U = Word.one x) (hv : rep V = Word.one (some (1 : S))) (hV : V = []) :
    (atStrands R U V hu hv).hom ≫ (rightVertex R x).hom ≫ eqToHom (congrArg (pos R) hu.symm) =
      eqToHom (congrArg (fun W => pos R (rep W)) (show U ++ V = U by simp [hV])) := by
  subst V
  cases U with
  | nil =>
    have hx : some (1 : S) = x := congrArg Word.head hu
    subst x
    exact unitBranchLeft R (some 1)
  | cons a as =>
    have hx : a.val = x := congrArg Word.head hu
    subst x
    cases as with
    | nil =>
      simp only [atStrands, appendContract, rightContract, rep, Iso.trans_hom, Iso.symm_hom,
        Iso.trans_inv, List.map_nil]
      change ((𝟙 _ ≫ (rightVertex R a.val).inv) ≫
        (positiveTensorIso R (Iso.refl _) (Iso.refl _)).hom) ≫ (rightVertex R a.val).hom ≫
          𝟙 _ = 𝟙 _
      exact unitBranchRight R a.val
    | cons b bs => simp [rep, Word.one] at hu

/-- Erasing a right global-unit input gives the canonical identity. -/
theorem fusion_right_unit (x : Option S) :
    fusionVertex R x (some 1) (rightUnitOutput (I := I) x) =
      eqToHom (congrArg (fun W => pos R (rep W)) (show strand x ++ strand (some (1 : S)) =
        strand x by simp)) :=
  atStrands_right R x _ _ (rep_strand _) (rep_strand _) strand_unit

private theorem reverse_cast {X Y : Diagram.Object R} (h : X = Y) (f : Y ⟶ X)
    (p : f ≫ eqToHom h = 𝟙 Y) : f = eqToHom h.symm := by
  subst Y
  simpa using p

theorem splitting_left_unit (x : Option S) :
    splittingVertex R (some 1) x (leftUnitOutput (I := I) x) =
      eqToHom (congrArg (fun W => pos R (rep W)) (show strand x = strand (some (1 : S)) ++
        strand x by simp)) := by
  apply reverse_cast
  rw [← fusion_left_unit R x]
  exact splitting_fusion R _ _ _

theorem splitting_right_unit (x : Option S) :
    splittingVertex R x (some 1) (rightUnitOutput (I := I) x) =
      eqToHom (congrArg (fun W => pos R (rep W)) (show strand x = strand x ++
        strand (some (1 : S)) by simp)) := by
  apply reverse_cast
  rw [← fusion_right_unit R x]
  exact splitting_fusion R _ _ _

end TYSemigroups.Diagram.ErasedWord
