import TYSemigroups.FourStrandBlock
import TYSemigroups.RedCellUnits
import TYSemigroups.RedCellColumns

/-! # Pairwise fusion on four red strands (§6E)

In root `t` the left and right binary channels are `a` and `a⁻¹*t`.
The change to the splitting comb is the black–red–red row of (5B.3).
Multiplication of endomorphisms acts first by the factor at the right.
-/
open CategoryTheory
namespace TYSemigroups.Diagram.FourStrandBlock
open RedPath RedBlocks RedClock RedSites ThreeRedTrees
open scoped Classical
noncomputable section
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Fintype S] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (H : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "idt" => (fun W => ofRaw D (Raw.id W))
local notation "inc" => (fun {x y} (z : outputs I x y) => ofRaw D (Raw.incl x y z))
local notation "prj" => (fun {x y} (z : outputs I x y) => ofRaw D (Raw.proj x y z))
private def rootChannel (t a : A) : outputs I (some (I.incl a)) (some (I.incl (a⁻¹*t))) :=
  ⟨some (I.incl t), by classical simp [outputs, FusionRules.simple, ← map_mul]⟩

/-- Split `t` as `a, a⁻¹t`, then split both black labels into red pairs. -/
def J (t a : A) : Hom D (.one (some (I.incl t))) (evenWord 1) :=
  compQ D (inc (rootChannel I t a)) (tensorQ D (inc (rr I a)) (inc (rr I (a⁻¹*t))))

/-- Fuse the two red pairs independently, then merge the two black outputs. -/
def Q (t a : A) : Hom D (evenWord 1) (.one (some (I.incl t))) :=
  compQ D (tensorQ D (prj (rr I a)) (prj (rr I (a⁻¹*t)))) (prj (rootChannel I t a))

omit [Fintype S] in
private theorem ident_tensor (U V : Word S) : tensorQ D (idt U) (idt V) = idt (U.append V) := by
  rw [tensorQ_ofRaw]; exact law_eq D (.tensor_id ..)

omit [Fintype S] in
include H in
private theorem split_row (t a : A) :
    compQ D (inc (rr I t)) (tensorQ D (inc (br I a)) (idt red)) =
    compQ D (inc (rootChannel I t a))
      (tensorQ D (idt (.one (some (I.incl a)))) (inc (rr I (a⁻¹*t)))) := by
  let p : RightChannel I (some (I.incl a)) none none (some (I.incl t)) :=
    ⟨rr I (a⁻¹*t), (rootChannel I t a).property⟩
  have eq : relativeRightChannel I (I.incl a) t = p := by
    apply Subtype.ext; apply Subtype.ext
    simp [relativeRightChannel, p, rr, I.retraction_incl]
  have h := black_red_red_splitting I χ H (I.incl a) t
  rw [eq, leftChannelTree_include, rightChannelTree_include] at h
  exact h

omit [Fintype S] in
private theorem fuse_row (t a : A) :
    compQ D (tensorQ D (prj (br I a)) (idt red)) (prj (rr I t)) =
    compQ D (tensorQ D (idt (.one (some (I.incl a)))) (prj (rr I (a⁻¹*t))))
      (prj (rootChannel I t a)) := by
  let p : RightChannel I (some (I.incl a)) none none (some (I.incl t)) :=
    ⟨rr I (a⁻¹*t), (rootChannel I t a).property⟩
  have eq : relativeRightChannel I (I.incl a) t = p := by
    apply Subtype.ext; apply Subtype.ext
    simp [relativeRightChannel, p, rr, I.retraction_incl]
  have row : leftRow D _ _ _ _ (blackLeftChannel I (I.incl a) t) =
      rightRow D _ _ _ _ (relativeRightChannel I (I.incl a) t) :=
    recoupling_eq I χ τ (Recoupling.bmm (I.incl a) t)
  rw [eq] at row
  rw [tensorQ_ofRaw, compQ_ofRaw, tensorQ_ofRaw, compQ_ofRaw]
  exact row

include H in
/-- The splitting comb at prefix `a` is the pairwise splitting map itself. -/
theorem comb_split_eq_J (t a : A) :
    (fixedComb D).J (evenIndexEquiv D 1 t (fun _ => a)) = J I χ t a := by
  rw [evenIndex_J]
  change compQ D (inc (rr I t)) (tensorQ D (compQ D (inc (br I a))
    (tensorQ D (compQ D (inc (rr I a)) (tensorQ D (idt red) (idt red))) (idt red))) (idt red)) = _
  rw [ident_tensor I χ, compQ_id_right]
  have g := snocSplit_two I χ (br I a) (rr I t) (inc (rr I a))
  change compQ D (inc (rr I t)) (tensorQ D (compQ D (inc (br I a))
    (tensorQ D (inc (rr I a)) (idt red))) (idt red)) =
    compQ D (compQ D (inc (rr I t)) (tensorQ D (inc (br I a)) (idt red)))
      (tensorQ D (inc (rr I a)) (idt pair)) at g
  rw [g, split_row I χ H]
  have int := tensorQ_interchange (R := D) (idt (.one (some (I.incl a)))) (inc (rr I a))
    (inc (rr I (a⁻¹*t))) (idt pair)
  rw [compQ_id_left, compQ_id_right] at int
  exact (compQ_assoc D (inc (rootChannel I t a))
    (tensorQ D (idt (.one (some (I.incl a)))) (inc (rr I (a⁻¹*t))))
    (tensorQ D (inc (rr I a)) (idt pair))).trans
      (congrArg (compQ D (inc (rootChannel I t a))) int.symm)

/-- Equality of the corresponding fusion maps, directly from the imposed fusion row. -/
theorem comb_fuse_eq_Q (t a : A) :
    (fixedComb D).P (evenIndexEquiv D 1 t (fun _ => a)) = Q I χ t a := by
  change compQ D (tensorQ D (compQ D (tensorQ D
    (compQ D (tensorQ D (idt red) (idt red)) (prj (rr I a))) (idt red)) (prj (br I a))) (idt red))
    (prj (rr I t)) = _
  rw [ident_tensor I χ, compQ_id_left]
  have inter := tensorQ_interchange (R := D) (tensorQ D (prj (rr I a)) (idt red)) (prj (br I a)) (idt red) (idt red)
  rw [compQ_id_left] at inter
  rw [inter, compQ_assoc]
  erw [fuse_row I χ (τ := τ) t a]
  have ass := tensorQ_assoc (R := D) (prj (rr I a)) (idt red) (idt red)
  change tensorQ D (tensorQ D (prj (rr I a)) (idt red)) (idt red) =
    tensorQ D (prj (rr I a)) (tensorQ D (idt red) (idt red)) at ass
  rw [ident_tensor I χ] at ass
  have int := tensorQ_interchange (R := D) (prj (rr I a)) (idt (.one (some (I.incl a))))
    (idt pair) (prj (rr I (a⁻¹*t)))
  erw [compQ_id_left D (prj (rr I (a⁻¹*t))), compQ_id_right D (prj (rr I a))] at int
  let h := compQ D (tensorQ D (idt (.one (some (I.incl a)))) (prj (rr I (a⁻¹*t))))
    (prj (rootChannel I t a))
  exact (congrArg (fun z => compQ D z h) ass).trans
    ((compQ_assoc D (tensorQ D (prj (rr I a)) (idt pair))
      (tensorQ D (idt (.one (some (I.incl a)))) (prj (rr I (a⁻¹*t))))
      (prj (rootChannel I t a))).symm.trans
        (congrArg (fun z => compQ D z (prj (rootChannel I t a))) int.symm))

private def prefixEquiv : A ≃ (Fin 1 → A) where
  toFun a := fun _ => a
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by funext i; rw [Subsingleton.elim i (0 : Fin 1)]

/-- The pairwise splitting trees give the paper's A-indexed basis at root t. -/
def splittingBasis (t : A) : Basis A k (RedCells.Column D (evenWord 1) (some (I.incl t))) :=
  (RedCells.splitBasis I χ τ H (evenWord 1) _).reindex
    ((prefixEquiv.trans (evenIndexEquiv D 1 t)).symm)

@[simp] theorem splittingBasis_apply (t a : A) :
    splittingBasis I χ H t a = J I χ t a := by
  rw [splittingBasis, Basis.reindex_apply, RedCells.splitBasis_apply]
  exact comb_split_eq_J I χ H t a

/-- The corresponding pairwise fusion trees give the dual A-indexed basis. -/
def fusionBasis (t : A) : Basis A k (Hom D (evenWord 1) (.one (some (I.incl t)))) :=
  (RedCells.fuseBasis I χ τ H (evenWord 1) _).reindex
    ((prefixEquiv.trans (evenIndexEquiv D 1 t)).symm)

@[simp] theorem fusionBasis_apply (t a : A) :
    fusionBasis I χ H t a = Q I χ t a := by
  rw [fusionBasis, Basis.reindex_apply, RedCells.fuseBasis_apply]
  exact comb_fuse_eq_Q I χ t a

/-- The elementary endomorphism with row `b` and column `a` in root `t`. -/
def pairUnit (t b a : A) : End (Object.mk (R := D) (evenWord 1)) :=
  compQ D (Q I χ t a) (J I χ t b)

include H in
theorem pairUnit_eq_fixedPair (t b a : A) :
    pairUnit I χ t b a = fixedPairMap I χ τ _ _
      ⟨some (I.incl t), evenIndexEquiv D 1 t (fun _ => a), evenIndexEquiv D 1 t (fun _ => b)⟩ := by
  rw [pairUnit, ← comb_fuse_eq_Q, ← comb_split_eq_J I χ H]
  rfl

theorem evenEquiv_pairUnit (t b a : A) :
    evenEquiv I χ τ H 1 (pairUnit I χ t b a) =
      Pi.single t (Matrix.stdBasisMatrix (fun _ => b) (fun _ => a) 1) := by
  rw [pairUnit_eq_fixedPair I χ H, evenEquiv_matrixUnit]

include H in
/-- Equation (6E.1), including products with different roots. -/
theorem pairUnit_mul (t u b a d c : A) :
    pairUnit I χ (τ := τ) t b a * pairUnit I χ u d c =
      if t = u ∧ a = d then pairUnit I χ t b c else 0 := by
  have fixed (v y x : A) : pairUnit I χ v y x = RedCells.matrixUnit I χ τ (evenWord 1) _
      (evenIndexEquiv D 1 v (fun _ => y)) (evenIndexEquiv D 1 v (fun _ => x)) :=
    pairUnit_eq_fixedPair I χ H v y x
  simp only [fixed]
  by_cases hu : t = u
  · subst u
    rw [RedCells.matrixUnit_mul_same]
    by_cases h : a = d
    · subst d; simp
    · have h' : evenIndexEquiv D 1 t (fun _ => a) ≠ evenIndexEquiv D 1 t (fun _ => d) :=
        fun eq => h (congrFun ((evenIndexEquiv D 1 t).injective eq) 0)
      simp [h, h']
  · have ne : some (I.incl t) ≠ some (I.incl u) := fun eq => hu (I.incl_injective (Option.some.inj eq))
    rw [RedCells.matrixUnit_mul_other I χ τ _ ne]
    simp [hu]

include H in
/-- (6E.2) in the endomorphism algebra, with the literal pairwise trees on the right. -/
theorem sandwich_pair_trees (t a b c : A) :
    rootProjector D χ 1 t * e D 2 0 a * e D 2 1 b * e D 2 2 c =
      (χ.value (a*c*t⁻¹) b / (Fintype.card A : k)) • pairUnit I χ t a (t*c⁻¹) := by
  rw [pairUnit_eq_fixedPair I χ H, sandwich I χ H]

end
end TYSemigroups.Diagram.FourStrandBlock
