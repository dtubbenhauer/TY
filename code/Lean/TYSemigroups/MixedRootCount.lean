import TYSemigroups.MixedDimensionSum

/-! The per-root multiplicity of any labelled bracketing of a mixed word. -/

namespace TYSemigroups.FusionTree

universe u v
variable {A : Type u} {S : Type v}

/-- The simple label in the ambient category, with the red simple represented by `none`. -/
def ambientLabel : (c : Colour) → Label S c → Option S
  | .black, a => some a
  | .red, _ => none

/-- A fibre over an arbitrary ambient label. A root of the wrong colour has empty fibre. -/
abbrev AmbientRootChannels [Group A] [Semigroup S] (I : GroupIdeal A S)
    {c : Colour} (T : Shape c) (b : Boundary S T) (s : Option S) :=
  {z : Choices A T // ambientLabel c (root I.incl T b z) = s}

open scoped Classical in
/-- The product at an all-black tree. It has no value if any leaf is red. -/
noncomputable def blackProduct? [Mul S] {c : Colour} (T : Shape c) (b : Boundary S T) : Option S :=
  if h : HasRed T then none else some (allBlackProduct T b h)

variable [CommGroup A] [Semigroup S] [Fintype A] (I : GroupIdeal A S)

private def ambientBlackEquiv (T : Shape .black) (b : Boundary S T) (s : S) :
    AmbientRootChannels I T b (some s) ≃ RootChannels I.incl T b s :=
  Equiv.subtypeEquivRight fun _ => Option.some_inj

private def ambientRedEquiv (T : Shape .red) (b : Boundary S T) :
    AmbientRootChannels I T b none ≃ RootChannels I.incl T b PUnit.unit :=
  Equiv.subtypeEquivRight fun _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩

/-- The ambient root multiplicity at every label, calculated from the red count
and black product of the coloured tree. -/
theorem card_ambientRootChannels {c : Colour} (T : Shape c) (b : Boundary S T) (s : Option S) :
    Nat.card (AmbientRootChannels I T b s) =
      Diagram.mixedRootMultiplicity I (redCount T) (blackProduct? T b) s := by
  classical
  cases c with
  | red =>
    have odd : redCount T = 2 * redForks T + 1 := by simpa using redCount_eq T
    have hn : redCount T ≠ 0 := by omega
    have hp : redCount T % 2 = 1 := by omega
    simp only [Diagram.mixedRootMultiplicity, if_neg hn, if_pos hp]
    cases s with
    | none =>
      rw [Nat.card_congr (ambientRedEquiv I T b), card_mixed_red, redForks_eq_half, if_pos rfl]
    | some t =>
      letI : IsEmpty (AmbientRootChannels I T b (some t)) :=
        ⟨fun z => Option.noConfusion z.property⟩
      simp
  | black =>
    have even : redCount T = 2 * redForks T := by simpa using redCount_eq T
    have hp : redCount T % 2 ≠ 1 := by omega
    by_cases h : HasRed T
    · have hn : redCount T ≠ 0 := Nat.ne_of_gt ((hasRed_iff T).mp h)
      simp only [Diagram.mixedRootMultiplicity, if_neg hn, if_neg hp]
      cases s with
      | none =>
        letI : IsEmpty (AmbientRootChannels I T b none) :=
          ⟨fun z => Option.noConfusion z.property⟩
        simp
      | some t =>
        rw [Nat.card_congr (ambientBlackEquiv I T b t)]
        by_cases ht : ∃ a, I.incl a = t
        · obtain ⟨a,rfl⟩ := ht
          simp [card_mixed_black I T b a h, redForks_eq_half]
        · letI : IsEmpty (RootChannels I.incl T b t) := ⟨fun z => by
            apply ht
            rw [← z.property]
            exact root_local_of_hasRed I T b z.val h⟩
          simp [ht]
    · have hn : redCount T = 0 := Nat.eq_zero_of_not_pos (fun hp => h ((hasRed_iff T).mpr hp))
      simp only [Diagram.mixedRootMultiplicity, hn, if_pos rfl, blackProduct?, dif_neg h]
      cases s with
      | none =>
        letI : IsEmpty (AmbientRootChannels I T b none) :=
          ⟨fun z => Option.noConfusion z.property⟩
        simp
      | some t =>
        rw [Nat.card_congr (ambientBlackEquiv I T b t), card_allBlack I.incl T b h]
        simp

end TYSemigroups.FusionTree
