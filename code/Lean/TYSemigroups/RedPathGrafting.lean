import TYSemigroups.ThreeRedSiteAction
import TYSemigroups.SimpleSplitting
import TYSemigroups.SimpleComponents
import TYSemigroups.RedPathCoordinates

/-! Grafting a prefix splitting diagram into the local clock and shift calculations of §6B. -/
namespace TYSemigroups.Diagram.RedPath

open ThreeRedTrees
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ
local notation "qid" => (fun W => ofRaw D (Raw.id W))
noncomputable section

def blackRedOutput (s : S) : outputs I (some s) none :=
  ⟨none, by classical simp [outputs,FusionRules.simple]⟩

def binaryFourier (x : A) : Hom D pair pair := ∑ b, χ.value x b • binaryProjector D b

theorem binary_split_fourier (x a : A) :
    compQ D (ofRaw D (.incl none none (rr I a))) (binaryFourier I χ x) =
      χ.value x a • ofRaw D (.incl none none (rr I a)) := by
  classical
  unfold binaryFourier
  rw [map_sum, Finset.sum_eq_single a]
  · rw [map_smul]
    congr 1
    change compQ D _ (compQ D (ofRaw D (.proj _ _ (rr I a))) _) = _
    rw [← compQ_assoc, vertex_cancel, compQ_id_left]
    rfl
  · intro b _ hb
    rw [map_smul]
    change _ • compQ D _ (compQ D (ofRaw D (.proj _ _ (rr I b))) _) = _
    rw [← compQ_assoc, vertex_orthogonal D _ _ _ _ (fun e => hb.symm
      (I.incl_injective (Option.some.inj (congrArg Subtype.val e))))]
    simp
  · simp

/-- Left channel of a black prefix followed by two reds. -/
def blackLeftChannel (s : S) (a : A) : LeftChannel I (some s) none none (some (I.incl a)) :=
  ⟨blackRedOutput I s, (rr I a).property⟩

/-- Right channel after reassociating the black prefix and the last two reds. -/
def relativeRightChannel (s : S) (a : A) : RightChannel I (some s) none none (some (I.incl a)) :=
  ⟨rr I ((I.retraction s)⁻¹ * a), by
    classical
    change some (I.incl a) ∈ outputs I (some s) (some (I.incl _))
    simp only [outputs,FusionRules.simple,Finset.mem_singleton,Option.some.injEq]
    rw [← I.incl_retraction_mul, mul_inv_cancel_left]
    simp⟩

private theorem blackRight_unique (s : S) (a : A)
    (r : RightChannel I (some s) none none (some (I.incl a))) : r = relativeRightChannel I s a := by
  classical
  obtain ⟨⟨o,ho⟩,h⟩ := r
  simp [outputs, FusionRules.simple] at ho
  obtain ⟨b,rfl⟩ := ho
  have he : a = I.retraction s * b := I.incl_injective (by
    simpa [outputs,FusionRules.simple,I.incl_retraction_mul] using h)
  subst a
  apply Subtype.ext
  apply Subtype.ext
  simp [relativeRightChannel,rr]

include hτ in
/-- The (black,red,red) splitting relation. Its binary red channel is measured relative to
the retracted black prefix, including a prefix in a semigroup without a global identity. -/
theorem black_red_red_splitting (s : S) (a : A) :
    (leftChannelTree I _ _ _ _ (blackLeftChannel I s a)).includeTree D =
    (rightChannelTree I _ _ _ _ (relativeRightChannel I s a)).includeTree D := by
  classical
  have H := simpleAssociator_realizes I χ hτ _ _ _ _ (blackLeftChannel I s a)
  have hs : simpleAssociator I χ hτ _ _ _ _ (Finsupp.single (blackLeftChannel I s a) 1) =
      Finsupp.single (relativeRightChannel I s a) 1 := by
    ext r
    rw [blackRight_unique I s a r, Finsupp.single_eq_same,
      simpleAssociator_black I χ hτ _ _ _ _ _ _ (by simp)]
    simp [localLabel,relativeRightChannel,blackLeftChannel,rr,blackRedOutput, ChannelKernels.forward,
      VertexGauge.RawCoefficients.entry, VertexGauge.RawCoefficients.scalar,
      VertexGauge.RawCoefficients.normalized,VertexGauge.RawCoefficients.admissible,I.retraction_incl]
  rw [hs,Finsupp.domLCongr_single,realizeSplits_single,one_smul] at H
  exact H.symm

include hτ in
theorem black_red_red_fourier (s : S) (a x : A) :
    compQ D ((leftChannelTree I _ _ _ _ (blackLeftChannel I s a)).includeTree D)
      (tensorQ D (qid (.one (some s))) (binaryFourier I χ x)) =
      χ.value x ((I.retraction s)⁻¹ * a) •
        (leftChannelTree I _ _ _ _ (blackLeftChannel I s a)).includeTree D := by
  rw [black_red_red_splitting I χ hτ s a, rightChannelTree_include]
  erw [compQ_assoc D (ofRaw D (.incl _ _ _)) (tensorQ D (qid (.one (some s)))
    (ofRaw D (.incl _ _ (rr I ((I.retraction s)⁻¹*a))))) _]
  rw [← tensorQ_interchange, compQ_id_left]
  rw [binary_split_fourier, map_smul, map_smul]
  rfl

/-- Attach one more red leaf to a splitting map. -/
def snocSplit {U : Word S} {s : Option S} (t : outputs I s none)
    (p : Hom D (.one s) U) : Hom D (.one t.val) (U.append red) :=
  compQ D (ofRaw D (.incl _ _ t)) (tensorQ D p (qid red))

private theorem castComp {U V W U' V' W' : Word S} (hU : U = U') (hV : V = V')
    (hW : W = W') (p : Hom D U V) (q : Hom D V W) :
    castQ hU hW (compQ D p q) = compQ D (castQ hU hV p) (castQ hV hW q) := by
  cases hU; cases hV; cases hW; rfl

/-- A two-leaf extension factors as the elementary triple followed by expansion
of the first strand to its entire prefix. -/
theorem snocSplit_two {U : Word S} {s : Option S} (t : outputs I s none)
    (v : outputs I t.val none) (p : Hom D (.one s) U) :
    castQ rfl (Word.append_assoc U red red) (snocSplit I χ v (snocSplit I χ t p)) =
    compQ D (snocSplit I χ v (ofRaw D (.incl _ _ t)))
      (tensorQ D p (qid pair)) := by
  unfold snocSplit
  have hh : compQ D (qid red) (qid red) = qid red := compQ_id_left D _
  rw [show tensorQ D (compQ D (ofRaw D (.incl _ _ t)) (tensorQ D p (qid red))) (qid red) =
    compQ D (tensorQ D (ofRaw D (.incl _ _ t)) (qid red))
      (tensorQ D (tensorQ D p (qid red)) (qid red)) by
      rw [← tensorQ_interchange,hh], ← compQ_assoc]
  rw [castComp I χ rfl (rfl : ((Word.one s).append red).append red =
    (Word.one s).append pair) (Word.append_assoc U red red)]
  change compQ D _ (castQ (Word.append_assoc (.one s) red red) _
    (tensorQ D (tensorQ D p (qid red)) (qid red))) = _
  rw [tensorQ_assoc, show tensorQ D (qid red) (qid red) = qid pair by
    rw [tensorQ_ofRaw]; exact law_eq D (.tensor_id ..)]
  rfl

theorem prefix_slide {U : Word S} {s : Option S} (p : Hom D (.one s) U) (f : Hom D pair pair) :
    compQ D (tensorQ D p (qid pair)) (tensorQ D (qid U) f) =
    compQ D (tensorQ D (qid (.one s)) f) (tensorQ D p (qid pair)) := by
  rw [← tensorQ_interchange, ← tensorQ_interchange, compQ_id_left, compQ_id_left,
    compQ_id_right,compQ_id_right]

end
end TYSemigroups.Diagram.RedPath
