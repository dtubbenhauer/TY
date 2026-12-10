import TYSemigroups.MixedVertices
import TYSemigroups.MixedWordData

/-! # Absorbing black blocks (Proposition 5E.3)

Each maximal black block is multiplied from the left. Its product is fused
with the red strand immediately following it, or with the preceding red
strand if the block ends the word. The inverse splits these vertices in
reverse order. All maps are in the diagram quotient, using (4A.3).
-/

open CategoryTheory
namespace TYSemigroups.Diagram

variable {A S k : Type*} [Group A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

local notation "obj" => Object.mk (R := R)

/-- Apply a binary fusion to the first two strands and keep the rest vertical. -/
private noncomputable def fuseFront {x y z : Option S}
    (v : obj ((Word.one x).append (.one y)) ≅ obj (.one z)) :
    (xs : List (Option S)) → obj ⟨x, y :: xs⟩ ≅ obj ⟨z, xs⟩
  | [] => v
  | t :: ts => diagramTensorIso R v (Iso.refl (obj ⟨t,ts⟩))

omit [Semigroup S] in
private theorem red_head_positive (xs : List (Option S)) :
    0 < (Word.mk none xs).redCount := by simp [Word.redCount]

private noncomputable def fuseBlackBlock (s : S) :
    (xs : List (Option S)) → (a : S) → ((Word.mk (some s) xs).blackProduct = some a) →
      (obj ⟨some s, xs⟩ ≅ obj (.one (some a)))
  | [], a, h => eqToIso (congrArg (fun x : Option S => obj (.one x)) h)
  | none :: xs, a, h => by
    have p : 0 < (Word.mk (some s) (none :: xs)).redCount := by simp [Word.redCount]
    have h' := (Word.blackProduct_eq_none_iff _).mpr p
    exact False.elim (Option.noConfusion (h'.symm.trans h))
  | some t :: xs, a, h =>
    fuseFront R (blackBlackIso R s t) xs ≪≫ fuseBlackBlock (s * t) xs a h

/-- Multiply a nonempty all-black boundary to its product by successively
fusing adjacent black strands in their original order. -/
noncomputable def blackWordFusion (w : Word S) (a : S) (h : w.blackProduct = some a) :
    obj w ≅ obj (.one (some a)) := by
  obtain ⟨x,xs⟩ := w
  cases x with
  | some s => exact fuseBlackBlock R s xs a h
  | none =>
    have h' := (Word.blackProduct_eq_none_iff _).mpr (red_head_positive xs)
    exact False.elim (Option.noConfusion (h'.symm.trans h))

omit [Semigroup S] in
private theorem keepRed {n : ℕ} (h : 0 < n) :
    (Word.one (S := S) none).append (Word.redPower n h) =
      Word.redPower (n+1) (by omega) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  simp [Word.append, Word.one, Word.redPower, List.replicate_succ]

private noncomputable def absorb :
    (xs : List (Option S)) → (x : Option S) → (h : 0 < (Word.mk x xs).redCount) →
      obj ⟨x,xs⟩ ≅ obj (Word.redPower (Word.mk x xs).redCount h)
  | [], none, _ => Iso.refl _
  | [], some _, h => by simp [Word.redCount] at h
  | some t :: xs, some s, h => by
    have step : (Word.mk (some s) (some t :: xs)).redCount =
        (Word.mk (some (s*t)) xs).redCount := by simp [Word.redCount]
    exact fuseFront R (blackBlackIso R s t) xs ≪≫ absorb xs (some (s*t)) (step ▸ h) ≪≫
      eqToIso (congrArg obj (show Word.redPower _ (step ▸ h) = Word.redPower _ h by
        simp only [Word.redPower, step]))
  | none :: xs, some s, h => by
    have step : (Word.mk (some s) (none :: xs)).redCount = (Word.mk (none : Option S) xs).redCount := by
      simp [Word.redCount]
    exact fuseFront R (blackRedIso R s) xs ≪≫ absorb xs none (step ▸ h) ≪≫
      eqToIso (congrArg obj (show Word.redPower _ (step ▸ h) = Word.redPower _ h by
        simp only [Word.redPower, step]))
  | y :: ys, none, h => by
    let tail : Word S := ⟨y,ys⟩
    have count : (Word.mk none (y :: ys)).redCount = tail.redCount + 1 := by
      simp [tail, Word.redCount]
    by_cases ht : 0 < tail.redCount
    · exact diagramTensorIso R (Iso.refl (obj (.one none))) (absorb ys y ht) ≪≫
        eqToIso (congrArg obj ((keepRed ht).trans (by simp only [Word.redPower, count])))
    · cases hp : tail.blackProduct with
      | none => exact (ht ((Word.blackProduct_eq_none_iff _).mp hp)).elim
      | some a =>
        have one : (Word.mk none (y :: ys)).redCount = 1 := by omega
        exact diagramTensorIso R (Iso.refl (obj (.one none))) (blackWordFusion R tail a hp) ≪≫
          redBlackIso R a ≪≫ eqToIso (congrArg obj (by simp [Word.redPower, one, Word.one]))

/-- The isomorphism κ of Proposition 5E.3. It fuses maximal black blocks
left to right, absorbs a leading or interior block into the next red strand,
and absorbs a terminal block into the last red strand. -/
noncomputable def mixedWordAbsorption (w : Word S) (h : 0 < w.redCount) :
    obj w ≅ obj (Word.redPower w.redCount h) :=
  absorb R w.tail w.head h

/-- Absorption followed by the reverse splitting returns the mixed boundary. -/
theorem mixedWordAbsorption_hom_inv (w : Word S) (h : 0 < w.redCount) :
    (mixedWordAbsorption R w h).hom ≫ (mixedWordAbsorption R w h).inv = 𝟙 (obj w) :=
  (mixedWordAbsorption R w h).hom_inv_id

/-- Reverse splitting followed by absorption returns the pure red boundary. -/
theorem mixedWordAbsorption_inv_hom (w : Word S) (h : 0 < w.redCount) :
    (mixedWordAbsorption R w h).inv ≫ (mixedWordAbsorption R w h).hom = 𝟙 (obj (Word.redPower w.redCount h)) :=
  (mixedWordAbsorption R w h).inv_hom_id

/-- On `m s m` the middle black strand fuses with the *right* red strand.
The equality of isomorphisms also identifies the inverse splitting. -/
theorem mixedWordAbsorption_red_black_red (s : S) :
    mixedWordAbsorption R ⟨none, [some s, none]⟩ (by simp [Word.redCount]) =
      diagramTensorIso R (Iso.refl (obj (.one none))) (blackRedIso R s) := by
  simp [mixedWordAbsorption, absorb, Word.redCount, fuseFront]

/-- On `m s t` first multiply the terminal block `s t`, then absorb the
product into the red strand on its left. -/
theorem mixedWordAbsorption_terminal_pair (s t : S) :
    mixedWordAbsorption R ⟨none, [some s, some t]⟩ (by simp [Word.redCount]) =
      diagramTensorIso R (Iso.refl (obj (.one none))) (blackBlackIso R s t) ≪≫
        redBlackIso R (s*t) := by
  simp [mixedWordAbsorption, absorb, blackWordFusion, fuseBlackBlock, fuseFront,
    Word.redCount, Word.blackProduct, Word.mulBlack]

end TYSemigroups.Diagram
