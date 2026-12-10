import TYSemigroups.TYClassification
import TYSemigroups.PivotalSigns

/-! # Counting actual one-channel categories up to monoidal equivalence -/
open CategoryTheory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe u v c d c' d' c'' d''
variable {A : Type u} {k : Type v} [CommGroup A] [Fintype A] [Field k]

/-- Existence of a linear strong monoidal equivalence, with arbitrary
action on the named simple objects. -/
def Equivalent (M : Realization.{c,d} A k) (N : Realization.{c',d'} A k) : Prop :=
  ∃ E : M.C ≌ N.C, E.functor.Additive ∧ E.functor.Linear k ∧ Nonempty E.functor.CoreMonoidal

theorem Equivalent.refl (M : Realization.{c,d} A k) : Equivalent M M :=
  ⟨CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 M.C).Additive,
    inferInstanceAs ((𝟭 M.C).Linear k), ⟨Functor.CoreMonoidal.ofLaxMonoidal (𝟭 M.C)⟩⟩

theorem Equivalent.symm {M : Realization.{c,d} A k} {N : Realization.{c',d'} A k}
    (h : Equivalent M N) : Equivalent N M := by
  obtain ⟨E, add, lin, ⟨str⟩⟩ := h
  letI := str.toMonoidal
  letI := E.inverseMonoidal
  exact ⟨E.symm, inferInstanceAs E.inverse.Additive, inferInstanceAs (E.inverse.Linear k),
    ⟨Functor.CoreMonoidal.ofLaxMonoidal E.inverse⟩⟩

theorem Equivalent.trans {M : Realization.{c,d} A k} {N : Realization.{c',d'} A k}
    {P : Realization.{c'',d''} A k} (h : Equivalent M N) (g : Equivalent N P) : Equivalent M P := by
  obtain ⟨E, add, lin, ⟨e⟩⟩ := h
  obtain ⟨F, add', lin', ⟨f⟩⟩ := g
  letI := e.toMonoidal
  letI := f.toMonoidal
  exact ⟨E.trans F, inferInstanceAs (E.functor ⋙ F.functor).Additive,
    inferInstanceAs ((E.functor ⋙ F.functor).Linear k),
    ⟨Functor.CoreMonoidal.ofLaxMonoidal (E.functor ⋙ F.functor)⟩⟩

def linearMonoidalSetoid (A : Type u) (k : Type v) [CommGroup A] [Fintype A] [Field k] :
    Setoid (Realization.{max 1 u,max u v} A k) where
  r := Equivalent
  iseqv := ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

variable (A k) [Subsingleton A] [IsAlgClosed k]

def oneChannelPairing : TYBicharacter A k where
  pairing := 1
  symmetric _ _ := rfl
  nondegenerate a h := (h (Subsingleton.elim a 1)).elim

omit [IsAlgClosed k] in
private theorem sign_norm (ρ : Pivotal.Sign k) :
    (Fintype.card A : k)*(ρ.val : k)^2=1 := by
  letI : Unique A := uniqueOfSubsingleton 1
  simp [Fintype.card_unique, Pivotal.val_sq]

/-- The representative at a sign is the actual reduced diagram category.
Surjectivity ranges over every realization in the model's universe. -/
def oneChannelClassEquiv : Pivotal.Sign k ≃ Quotient (linearMonoidalSetoid A k) := by
  let D (ρ : Pivotal.Sign k) := diagram (oneChannelPairing A k) (ρ.val : k) (sign_norm A k ρ)
  let Q (ρ : Pivotal.Sign k) : Quotient (linearMonoidalSetoid A k) := Quotient.mk _ (D ρ)
  apply Equiv.ofBijective Q
  constructor
  · intro ρ σ h
    have eqv : Equivalent (D ρ) (D σ) := Quotient.exact h
    have val := (classify_one_channel (oneChannelPairing A k) (oneChannelPairing A k)
      _ _ (sign_norm A k ρ) (sign_norm A k σ)).1 eqv
    exact Subtype.ext (Units.ext val.symm)
  · intro q
    induction q using Quotient.inductionOn with
    | _ M =>
      obtain ⟨_,_,_,_,χ,τ,hn,_,_,⟨c⟩⟩ := realizeFourierModel M
      have e : Equivalent M (diagram χ τ hn) :=
        ⟨_, inferInstanceAs (M.additiveEquivalence _).functor.Additive,
          inferInstanceAs ((M.additiveEquivalence _).functor.Linear k), ⟨c⟩⟩
      letI : Unique A := uniqueOfSubsingleton 1
      have ht : τ^2=1 := by simpa [Fintype.card_unique] using hn
      have ne : τ ≠ 0 := by rintro rfl; simp at ht
      let ρ : Pivotal.Sign k := ⟨Units.mk0 τ ne, Units.ext (by simpa using ht)⟩
      refine ⟨ρ, Quotient.sound (Equivalent.trans ?_ e.symm)⟩
      exact (classify_one_channel _ _ _ _ (sign_norm A k ρ) hn).2 rfl

/-- The one-channel addendum after (4E.11), counted up to arbitrary linear
strong monoidal equivalence of the actual categories. -/
theorem card_oneChannel_classes :
    Nat.card (Quotient (linearMonoidalSetoid A k)) = if ringChar k=2 then 1 else 2 :=
  (Nat.card_congr (oneChannelClassEquiv A k).symm).trans (Pivotal.card_sign k)

end
end TYSemigroups.TYChannels.Realization
