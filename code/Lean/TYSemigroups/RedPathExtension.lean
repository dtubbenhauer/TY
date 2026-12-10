import TYSemigroups.RedPathCoordinates
import TYSemigroups.RedSites
import TYSemigroups.RedPathGrafting

/-! Propagation of the fixed splitting-comb action under a rightmost
red leaf. The two propagations preserve the actual character or shift
coefficient on all earlier sites. -/

namespace TYSemigroups.Diagram.RedPath

open RedSites ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (R : Relations I k)

private noncomputable def graftJ {W W' : Word S} (h : W.append red = W')
    {s : Option S} (z : outputs I s none) (p : Hom R (.one s) W) :
    Hom R (.one z.val) W' :=
  castQ rfl h (compQ R (ofRaw R (.incl _ _ z)) (tensorQ R p (ofRaw R (.id red))))

private theorem graftJ_smul {W W' : Word S} (h : W.append red = W')
    {s : Option S} (z : outputs I s none) (p : Hom R (.one s) W) (c : k) :
    graftJ I R h z (c • p) = c • graftJ I R h z p := by simp [graftJ]

private theorem include_join_red {T : FreeMagma (Option S)} {s : Option S} {W W' : Word S}
    (h : fusionWord T = W) (h' : W.append red = W')
    (p : FusionProjection I T s) (z : outputs I s none) :
    castQ (R := R) rfl ((congrArg (·.append red) h).trans h')
      ((p.join (.leaf none) z).includeTree R) =
    graftJ I R h' z (castQ rfl h (p.includeTree R)) := by cases h; cases h'; rfl

private theorem graftJ_comp {s : Option S} (z : outputs I s none) {W W' : Word S}
    (h : W.append red = W') (p : Hom R (.one s) W) (f : EndWord R W) :
    compQ R (graftJ I R h z p) (castEnd R h (tensorRight R W red f)) =
    graftJ I R h z (compQ R p f) := by
  cases h
  change compQ R (compQ R (ofRaw R (.incl _ _ z)) (tensorQ R p (ofRaw R (.id red))))
    (tensorQ R f (ofRaw R (.id red))) = compQ R (ofRaw R (.incl _ _ z)) (tensorQ R (compQ R p f) (ofRaw R (.id red)))
  rw [compQ_assoc, ← tensorQ_interchange, compQ_id_left]

variable [Fintype S]

private theorem oddJ_append (r : ℕ) (t : A) (a : Fin r → A) :
    (fixedComb R).J (oddIndexEquiv R (r+1) (Fin.snoc a t)) =
    graftJ I R (extendWord (2*r)) (br I t) ((fixedComb R).J (evenIndexEquiv R r t a)) := by
  rw [oddIndex_J, evenIndex_J, oddTree_snoc]
  exact include_join_red I R (evenShape_word r) (extendWord (2*r)) (evenTree I r t a) (br I t)

private theorem evenJ_append (r : ℕ) (t : A) (a : Fin (r+1) → A) :
    (fixedComb R).J (evenIndexEquiv R (r+1) t a) =
    graftJ I R (extendWord (2*r+1)) (rr I t) ((fixedComb R).J (oddIndexEquiv R (r+1) a)) := by
  rw [oddIndex_J, evenIndex_J]
  exact include_join_red I R (oddShape_word (r+1)) (extendWord (2*r+1)) (oddTree I (r+1) a) (rr I t)

variable (χ : TYBicharacter A k) {τ : k}
local notation "D" => globalRelations I χ τ

/-- Earlier sites of the even word act identically after the forced black-red split.
The old even endpoint becomes the newest free prefix. -/
theorem even_to_odd_action (r : ℕ) (t : A) (a b : Fin r → A) (i : Fin (2*r+1)) (x : A) (c : k)
    (h : compQ D ((fixedComb D).J (evenIndexEquiv D r t a)) (u D χ (2*r) i x) =
      c • (fixedComb D).J (evenIndexEquiv D r t b)) :
    compQ D ((fixedComb D).J (oddIndexEquiv D (r+1) (Fin.snoc a t))) (u D χ (2*r+1) i.castSucc x) =
      c • (fixedComb D).J (oddIndexEquiv D (r+1) (Fin.snoc b t)) := by
  rw [u_castSucc, oddJ_append, oddJ_append]
  refine (graftJ_comp I D (br I t) (extendWord (2*r))
    ((fixedComb D).J (evenIndexEquiv D r t a)) (u D χ (2*r) i x)).trans ?_
  rw [h, graftJ_smul]

/-- Earlier sites of the odd word act identically after appending the
red-red splitting vertex for any chosen black endpoint. -/
theorem odd_to_even_action (r : ℕ) (t : A) (a b : Fin (r+1) → A) (i : Fin (2*r+2)) (x : A) (c : k)
    (h : compQ D ((fixedComb D).J (oddIndexEquiv D (r+1) a)) (u D χ (2*r+1) i x) =
      c • (fixedComb D).J (oddIndexEquiv D (r+1) b)) :
    compQ D ((fixedComb D).J (evenIndexEquiv D (r+1) t a)) (u D χ (2*r+2) i.castSucc x) =
      c • (fixedComb D).J (evenIndexEquiv D (r+1) t b) := by
  rw [u_castSucc, evenJ_append, evenJ_append]
  refine (graftJ_comp I D (rr I t) (extendWord (2*r+1))
    ((fixedComb D).J (oddIndexEquiv D (r+1) a)) (u D χ (2*r+1) i x)).trans ?_
  exact (congrArg (graftJ I D (extendWord (2*r+1)) (rr I t)) h).trans (graftJ_smul ..)

private theorem evenJ_two (a : Fin 0 → A) (t : A) :
    (fixedComb R).J (evenIndexEquiv R 0 t a) = ofRaw R (.incl none none (rr I t)) := by
  rw [evenIndex_J]
  change compQ R (ofRaw R (.incl none none (rr I t))) (tensorQ R (ofRaw R (.id red)) (ofRaw R (.id red))) = _
  rw [tensorQ_ofRaw, show ofRaw R ((Raw.id red).tensor (Raw.id red)) = ofRaw R (.id pair)
    from law_eq R (.tensor_id ..), compQ_id_right]

/-- Base of the action induction. The only site on two strands measures their black root. -/
theorem even_action_two (t : A) (a : Fin 0 → A) (x : A) :
    compQ D ((fixedComb D).J (evenIndexEquiv D 0 t a)) (u D χ 0 0 x) =
      χ.value x t • (fixedComb D).J (evenIndexEquiv D 0 t a) := by
  rw [evenJ_two]
  exact binary_split_fourier I χ x t

end TYSemigroups.Diagram.RedPath
