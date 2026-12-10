import TYSemigroups.FixedComb
import TYSemigroups.MixedWordData
import TYSemigroups.MixedRootCount

/-! The comparison between labelled vertices in the diagram calculus and the
choices at red-red forks in the coloured fusion tree of Proposition 5E.3. -/

namespace TYSemigroups.Diagram
open FusionTree

universe u v
variable {A : Type u} {S : Type v} [Group A] [Semigroup S] [Fintype A] (I : GroupIdeal A S)

omit [Semigroup S] in
private theorem ambientLabel_injective (c : Colour) : Function.Injective (ambientLabel (S := S) c) := by
  cases c
  · exact Option.some_injective S
  · exact fun _ _ _ => Subsingleton.elim _ _

/-- Put the original ambient boundary labels back on the leaves of a shape. -/
def bracketedBoundary : {c : Colour} → (T : Shape c) → Boundary S T → FreeMagma (Option S)
  | _, .leaf c, b => .of (ambientLabel c b)
  | _, .join l r, b => .mul (bracketedBoundary l b.1) (bracketedBoundary r b.2)

/-- A coloured fork gives exactly the allowed binary diagram outputs. -/
noncomputable def forkOutputEquiv (p q : Colour) (x : Label S p) (y : Label S q) :
    Fork A p q ≃ outputs I (ambientLabel p x) (ambientLabel q y) := by
  classical
  let f (a : Fork A p q) : outputs I (ambientLabel p x) (ambientLabel q y) :=
    ⟨ambientLabel (p.fuse q) (fuseLabel I.incl p q x y a), by
      cases p <;> cases q <;> simp [outputs, FusionRules.simple, ambientLabel, Colour.fuse, fuseLabel]⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have h := congrArg Subtype.val hab
    cases p <;> cases q
    · change (a : PUnit) = b; rfl
    · change (a : PUnit) = b; rfl
    · change (a : PUnit) = b; rfl
    · exact I.incl_injective (Option.some.inj h)
  · rintro ⟨s,hs⟩
    cases p <;> cases q <;> simp [outputs, FusionRules.simple, ambientLabel] at hs
    all_goals first | exact ⟨PUnit.unit, Subtype.ext hs.symm⟩ |
      (obtain ⟨a,ha⟩ := hs; exact ⟨a, Subtype.ext ha⟩)

@[simp] theorem forkOutputEquiv_val (p q : Colour) (x : Label S p) (y : Label S q) (a : Fork A p q) :
    (forkOutputEquiv I p q x y a).val = ambientLabel _ (fuseLabel I.incl p q x y a) := rfl

private def packVertex (l r : FreeMagma (Option S)) :
    (Σ p : FusionProjection.Labelled I l, Σ q : FusionProjection.Labelled I r, outputs I p.1 q.1) ≃
      FusionProjection.Labelled I (.mul l r) where
  toFun v := ⟨v.2.2.val, .join v.1.2 v.2.1.2 v.2.2⟩
  invFun | ⟨_, .join p q x⟩ => ⟨⟨_,p⟩, ⟨_,q⟩, x⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨_,p⟩; cases p; rfl

/-- All the red-red choices, retaining the ambient root and the labelling of
every single binary vertex in a projection. -/
private noncomputable def labelledChoices :
    {c : Colour} → (t : Shape c) → (b : Boundary S t) →
      {e : Choices A t ≃ FusionProjection.Labelled I (bracketedBoundary t b) //
        ∀ z, (e z).1 = ambientLabel c (root I.incl t b z)}
  | _, .leaf c, b => by
    refine ⟨⟨fun _ => ⟨_, .leaf _⟩, fun _ => PUnit.unit, fun _ => rfl, ?_⟩, fun _ => rfl⟩
    rintro ⟨_,p⟩
    cases p
    rfl
  | _, .join (p := p) (q := q) l r, b => by
    let el := labelledChoices l b.1
    let er := labelledChoices r b.2
    let fork (a : Choices A l) (b' : Choices A r) :
        Fork A p q ≃ outputs I (el.val a).1 (er.val b').1 :=
      (forkOutputEquiv I p q (root I.incl l b.1 a) (root I.incl r b.2 b')).trans
        (Equiv.cast (congrArg₂ (fun x y => ↥(outputs I x y)) (el.property a).symm (er.property b').symm))
    let left : (Σ _ : Choices A l, Choices A r × Fork A p q) ≃
          Σ a : FusionProjection.Labelled I _, Σ v : FusionProjection.Labelled I _, outputs I a.1 v.1 :=
      Equiv.sigmaCongr el.val (fun a =>
      (Equiv.sigmaEquivProd (Choices A r) (Fork A p q)).symm.trans
        (Equiv.sigmaCongr (β₁ := fun _ => Fork A p q) (β₂ := fun v => ↥(outputs I (el.val a).1 v.1))
          er.val (fork a)))
    refine ⟨((Equiv.sigmaEquivProd _ _).symm.trans left).trans (packVertex I _ _), ?_⟩
    rintro ⟨a,b',w⟩
    change (fork a b' w).val = _
    have cast_val {x y x' y' : Option S} (hx : x = x') (hy : y = y') (z : outputs I x y) :
        (Equiv.cast (congrArg₂ (fun i j => ↥(outputs I i j)) hx hy) z).val = z.val := by
      cases hx; cases hy; rfl
    exact (cast_val (el.property a).symm (er.property b').symm _).trans (forkOutputEquiv_val I _ _ _ _ _)

private def projectionFibre (T : FreeMagma (Option S)) (s : Option S) :
    {p : FusionProjection.Labelled I T // p.1 = s} ≃ FusionProjection I T s where
  toFun p := p.property ▸ p.val.2
  invFun p := ⟨⟨s,p⟩,rfl⟩
  left_inv := by rintro ⟨⟨x,p⟩,hx⟩; subst s; rfl
  right_inv _ := rfl

/-- Match the two descriptions of a labelled tree without changing its ambient root. -/
noncomputable def FusionProjection.ambientChannelsEquiv {c : Colour} (T : Shape c) (b : Boundary S T)
    (s : Option S) : FusionProjection I (bracketedBoundary T b) s ≃ AmbientRootChannels I T b s :=
  (projectionFibre I _ s).symm.trans ((labelledChoices I T b).val.subtypeEquiv
    (fun z => by rw [(labelledChoices I T b).property z])).symm

/-- At a label of the correct colour, the diagram indices are the existing
`FusionTree.RootChannels`, with the same original boundary. -/
noncomputable def FusionProjection.rootChannelsEquiv {c : Colour} (T : Shape c) (b : Boundary S T)
    (s : Label S c) :
    FusionProjection I (bracketedBoundary T b) (ambientLabel c s) ≃ RootChannels I.incl T b s :=
  (FusionProjection.ambientChannelsEquiv I T b _).trans
    (Equiv.subtypeEquivRight fun _ => (ambientLabel_injective c).eq_iff)

structure ColouredBoundary (S : Type v) where
  colour : Colour
  shape : Shape colour
  boundary : Boundary S shape

/-- Retain the planar bracketing and all original black leaf labels. -/
def colouredBoundary : FreeMagma (Option S) → ColouredBoundary S
  | .of none => ⟨.red,.leaf .red,PUnit.unit⟩
  | .of (some s) => ⟨.black,.leaf .black,s⟩
  | .mul l r => ⟨_, .join (colouredBoundary l).shape (colouredBoundary r).shape,
      (colouredBoundary l |>.boundary, colouredBoundary r |>.boundary)⟩

omit [Semigroup S] in
theorem bracketed_colouredBoundary (T : FreeMagma (Option S)) :
    bracketedBoundary (colouredBoundary T).shape (colouredBoundary T).boundary = T := by
  induction T with
  | ih1 a => cases a <;> rfl
  | ih2 l r hl hr => exact congrArg₂ FreeMagma.mul hl hr

omit [Semigroup S] in
/-- The colour statistic and the strand statistic count the same leaves. -/
theorem redCount_bracketedBoundary {c : Colour} (T : Shape c) (b : Boundary S T) :
    (fusionWord (bracketedBoundary T b)).redCount = redCount T := by
  induction T with
  | leaf c => cases c <;> rfl
  | join l r hl hr =>
    simp only [bracketedBoundary, fusionWord, Word.redCount_append, redCount, hl, hr]

/-- The ordinary semigroup product, irrespective of which tree brackets the
black leaves. -/
theorem blackProduct_bracketedBoundary_of_pure {c : Colour} (T : Shape c) (b : Boundary S T)
    (h : ¬ HasRed T) :
    (fusionWord (bracketedBoundary T b)).blackProduct = some (allBlackProduct T b h) := by
  induction T with
  | leaf c =>
    cases c with
    | red => exact (h trivial).elim
    | black => rfl
  | join l r hl hr =>
    simp only [bracketedBoundary, fusionWord, Word.blackProduct_append,
      hl _ (fun hh => h (Or.inl hh)), hr _ (fun hh => h (Or.inr hh))]
    rfl

theorem blackProduct_bracketedBoundary {c : Colour} (T : Shape c) (b : Boundary S T) :
    (fusionWord (bracketedBoundary T b)).blackProduct = blackProduct? T b := by
  classical
  by_cases h : HasRed T
  · rw [blackProduct?, dif_pos h, Word.blackProduct_eq_none_iff, redCount_bracketedBoundary]
    exact (hasRed_iff T).1 h
  · rw [blackProduct?, dif_neg h]
    exact blackProduct_bracketedBoundary_of_pure T b h

variable {k : Type*} [Field k] [Fintype S] {I} (R : Relations I k)

/-- The precise index used in the tree-basis dimension formula is the fibre
of the coloured comb's choices over the given ambient root. -/
noncomputable def fixedComb_ambientChannelsEquiv (U : Word S) (s : Option S) :
    (fixedComb R).Index U s ≃ AmbientRootChannels I (colouredBoundary U.leftComb).shape
      (colouredBoundary U.leftComb).boundary s :=
  (Equiv.cast (congrArg (fun T => FusionProjection I T s) (bracketed_colouredBoundary U.leftComb).symm)).trans
    (FusionProjection.ambientChannelsEquiv I _ _ s)

noncomputable def fixedComb_rootChannelsEquiv (U : Word S) (s : Label S (colouredBoundary U.leftComb).colour) :
    (fixedComb R).Index U (ambientLabel _ s) ≃ RootChannels I.incl (colouredBoundary U.leftComb).shape
      (colouredBoundary U.leftComb).boundary s :=
  (fixedComb_ambientChannelsEquiv R _ _).trans
    (Equiv.subtypeEquivRight fun _ => (ambientLabel_injective _).eq_iff)

section Cardinality

variable {B : Type*} [CommGroup B] [Fintype B] {J : GroupIdeal B S}
attribute [local instance] CombFamily.finiteIndex

/-- Fixed-comb channel multiplicities in the actual diagram basis, at every
ambient simple label. The result requires no choice of recoupling relations. -/
theorem fixedComb_channel_card (D : Relations J k) (U : Word S) (t : Option S) :
    Fintype.card ((fixedComb D).Index U t) =
      mixedRootMultiplicity J U.redCount U.blackProduct t := by
  let T := colouredBoundary U.leftComb
  have hU : fusionWord (bracketedBoundary T.shape T.boundary) = U :=
    (congrArg fusionWord (bracketed_colouredBoundary U.leftComb)).trans U.leftComb_word
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (fixedComb_ambientChannelsEquiv D U t),
    card_ambientRootChannels]
  change mixedRootMultiplicity J (redCount T.shape) (blackProduct? T.shape T.boundary) t = _
  rw [← redCount_bracketedBoundary T.shape T.boundary, ← blackProduct_bracketedBoundary, hU]

end Cardinality
end TYSemigroups.Diagram
