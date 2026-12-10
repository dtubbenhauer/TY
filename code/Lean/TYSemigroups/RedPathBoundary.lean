import TYSemigroups.RedSites
import TYSemigroups.RedPathGrafting

/-! Terminal sites on the fixed splitting comb, for every positive odd and even
power with at least three red strands. -/
namespace TYSemigroups.Diagram.RedPath
open ThreeRedTrees RedSites
variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ
local notation "qid" => (fun W => ofRaw D (Raw.id W))
noncomputable section

private theorem castTarget_trans {W U V Y : Word S} (h₁ : U = V) (h₂ : V = Y) (f : Hom D W U) :
    castQ rfl (h₁.trans h₂) f = castQ rfl h₂ (castQ rfl h₁ f) := by
  cases h₁
  cases h₂
  rfl

private theorem realize_pair {U U' V : Word S} {s : Option S} (h : U = U')
    (hF : U'.append pair = V) (hw : (U.append red).append red = V)
    (t : outputs I s none) (v : outputs I t.val none) (p : Hom D (.one s) U) :
    castQ rfl hw (snocSplit I χ v (snocSplit I χ t p)) =
    castQ rfl hF (compQ D (snocSplit I χ v (ofRaw D (.incl _ _ t)))
      (tensorQ D (castQ rfl h p) (qid pair))) := by
  subst U'
  change _ = castQ rfl hF (compQ D _ (tensorQ D p (qid pair)))
  refine Eq.trans ?_ (congrArg (castQ rfl hF) (snocSplit_two I χ t v p))
  exact castTarget_trans I χ (Word.append_assoc U red red) hF _

private theorem act_pair {T U V : Word S} {s : Option S} (hF : U.append pair = V)
    (p : Hom D (.one s) U) (L L' : Hom D T ((Word.one s).append pair))
    (f : Hom D pair pair) (c : k) (hL : compQ D L (tensorQ D (qid (.one s)) f) = c • L') :
    compQ D (castQ rfl hF (compQ D L (tensorQ D p (qid pair))))
      (castQ hF hF (tensorQ D (qid U) f)) =
      c • castQ rfl hF (compQ D L' (tensorQ D p (qid pair))) := by
  subst V
  change compQ D (compQ D L (tensorQ D p (qid pair))) (tensorQ D (qid U) f) =
    c • compQ D L' (tensorQ D p (qid pair))
  rw [compQ_assoc, prefix_slide I χ p f, ← compQ_assoc, hL, map_smul, LinearMap.smul_apply]

variable [Fintype S]

private theorem odd_realize_pair (r : ℕ) (a : Fin r → A) (t : A) :
    (fixedComb D).J (oddIndexEquiv D (r+1) (Fin.snoc a t)) =
      castQ rfl (atEndWord (2*r)) (compQ D (IL D t)
        (tensorQ D ((fixedComb D).J (oddIndexEquiv D r a)) (qid pair))) := by
  rw [oddIndex_J, oddIndex_J, oddTree_snoc]
  exact realize_pair I χ (oddShape_word r) (atEndWord (2*r)) (oddShape_word (r+1))
    (rr I t) (br I t) ((oddTree I r a).includeTree D)

include hτ in
/-- At the last (even-numbered) site of an odd power the newest free
prefix is shifted, while the earlier coordinates of the splitting are fixed. -/
theorem odd_action_last (r : ℕ) (a : Fin r → A) (t x : A) :
    compQ D ((fixedComb D).J (oddIndexEquiv D (r+1) (Fin.snoc a t)))
      (u D χ (2*r+1) (Fin.last (2*r+1)) x) =
      (fixedComb D).J (oddIndexEquiv D (r+1) (Fin.snoc a (x⁻¹*t))) := by
  rw [odd_realize_pair, odd_realize_pair, u_last]
  change compQ D _ (castEnd D _ (tensorLeft D _ _ _)) = _
  rw [castEnd_apply]
  exact (act_pair I χ (atEndWord (2*r)) ((fixedComb D).J (oddIndexEquiv D r a))
    (IL D t) (IL D (x⁻¹*t)) (binaryFourier I χ x) 1 (by
      rw [one_smul]; exact IL_right_fourier I χ hτ x t)).trans (one_smul _ _)

private def blackTriple (b t : A) :=
  snocSplit I χ (rr I t) (ofRaw D (.incl _ _ (br I b)))

private theorem even_realize_pair (r : ℕ) (a : Fin r → A) (b t : A) :
    (fixedComb D).J (evenIndexEquiv D (r+1) t (Fin.snoc a b)) =
      castQ rfl (atEndWord (2*r+1)) (compQ D (blackTriple I χ b t)
        (tensorQ D ((fixedComb D).J (evenIndexEquiv D r b a)) (qid pair))) := by
  rw [evenIndex_J, evenIndex_J]
  simp only [evenTree, oddTree_snoc]
  exact realize_pair I χ (evenShape_word r) (atEndWord (2*r+1)) (evenShape_word (r+1))
    (br I b) (rr I t) ((evenTree I r b a).includeTree D)

include hτ in
/-- At the last (odd-numbered) site of an even power, the clock uses the
relative channel from the last free prefix to the fixed black endpoint. -/
theorem even_action_last (r : ℕ) (a : Fin r → A) (b t x : A) :
    compQ D ((fixedComb D).J (evenIndexEquiv D (r+1) t (Fin.snoc a b)))
      (u D χ (2*r+2) (Fin.last (2*r+2)) x) =
      χ.value x (b⁻¹*t) • (fixedComb D).J (evenIndexEquiv D (r+1) t (Fin.snoc a b)) := by
  rw [even_realize_pair, u_last]
  change compQ D _ (castEnd D _ (tensorLeft D _ _ _)) = _
  rw [castEnd_apply]
  apply act_pair I χ (atEndWord (2*r+1)) ((fixedComb D).J (evenIndexEquiv D r b a))
    (blackTriple I χ b t) (blackTriple I χ b t) (binaryFourier I χ x)
  have H := black_red_red_fourier I χ hτ (I.incl b) t x
  rw [leftChannelTree_include, I.retraction_incl] at H
  exact H

end
end TYSemigroups.Diagram.RedPath
