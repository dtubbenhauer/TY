import TYSemigroups.TYOneChannelClasses

/-! # The classes for a fixed finite abelian black group

The map from bicharacter orbits and normalized scalars sends each representative
to the actual reduced diagram category. The quotient in the target ranges over
all realizations in the universe of that model. -/
namespace TYSemigroups.TYChannels.Realization
noncomputable section
variable (A k : Type*) [CommGroup A] [Fintype A] [Field k]

/-- Orbits of symmetric nondegenerate bicharacters under group automorphisms. -/
def bicharacterIsometry : Setoid (TYBicharacter A k) where
  r χ ψ := ∃ f : A ≃* A, ∀ a b, ψ.value (f a) (f b) = χ.value a b
  iseqv := {
    refl χ := ⟨MulEquiv.refl A, fun _ _ => rfl⟩
    symm := by
      rintro χ ψ ⟨f,h⟩
      exact ⟨f.symm,fun a b => by simpa using (h (f.symm a) (f.symm b)).symm⟩
    trans := by
      rintro χ ψ ω ⟨f,h⟩ ⟨g,j⟩
      exact ⟨f.trans g, fun a b => (j (f a) (f b)).trans (h a b)⟩ }

/-- All matrix entries of a bicharacter lie among the group-order roots of
unity. Thus the orbit count below is finite even for an infinite field. -/
theorem finiteBicharacters : Finite (TYBicharacter A k) := by
  letI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  let f (χ : TYBicharacter A k) (a b : A) : rootsOfUnity (Fintype.card A) k :=
    ⟨χ.pairing a b, by rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]⟩
  apply Finite.of_injective f
  intro χ ψ h
  have hp : χ.pairing = ψ.pairing := MonoidHom.ext fun a => MonoidHom.ext fun b =>
    congrArg Subtype.val (congrFun (congrFun h a) b)
  cases χ
  cases ψ
  congr

/-- The two choices can coincide in characteristic two. This formulation
retains the empty case when the group order vanishes in the field. -/
abbrev NormalizedScalar := {τ : k // (Fintype.card A : k)*τ^2=1}

omit [CommGroup A] in
private theorem scalar_ne_zero (t : NormalizedScalar A k) : t.val ≠ 0 := by
  intro h
  have := t.property
  simp [h] at this

/-- After a choice of one normalization, all normalizations are its scalar
multiples by square roots of unity. -/
def scalarSignEquiv (t : NormalizedScalar A k) : Pivotal.Sign k ≃ NormalizedScalar A k where
  toFun ρ := ⟨t.val * (ρ.val : k), by rw [mul_pow, ← mul_assoc, t.property, Pivotal.val_sq, one_mul]⟩
  invFun u := ⟨Units.mk0 (u.val/t.val) (div_ne_zero (scalar_ne_zero A k u) (scalar_ne_zero A k t)), by
    apply Units.ext
    change (u.val/t.val)^2=1
    have hcard : (Fintype.card A : k) ≠ 0 := by
      intro h
      have := t.property
      simp [h] at this
    have eq : u.val^2 = t.val^2 := mul_left_cancel₀ hcard (u.property.trans t.property.symm)
    rw [div_pow, eq, div_self (pow_ne_zero 2 (scalar_ne_zero A k t))]⟩
  left_inv ρ := by
    apply Subtype.ext
    apply Units.ext
    change t.val * (ρ.val:k) / t.val = _
    exact mul_div_cancel_left₀ _ (scalar_ne_zero A k t)
  right_inv u := by
    apply Subtype.ext
    change t.val * (u.val/t.val) = u.val
    exact mul_div_cancel₀ _ (scalar_ne_zero A k t)

variable [IsAlgClosed k]

private def diagramOrbit (t : NormalizedScalar A k) :
    Quotient (bicharacterIsometry A k) → Quotient (linearMonoidalSetoid A k) :=
  Quotient.lift (fun χ => Quotient.mk _ (diagram χ t.val t.property)) (by
    rintro χ ψ ⟨f,h⟩
    apply Quotient.sound
    exact (classifyData χ ψ _ _ t.property t.property).mpr ⟨f,h,rfl⟩)

/-- The paragraph after (4E.11), as a bijection on equivalence classes of
actual categories. Its surjectivity uses the monoidal recognition theorem. -/
def classParameterEquiv :
    (Quotient (bicharacterIsometry A k) × NormalizedScalar A k) ≃
      Quotient (linearMonoidalSetoid A k) := by
  refine Equiv.ofBijective (fun z => diagramOrbit A k z.2 z.1) ⟨?_,?_⟩
  · rintro ⟨o,t⟩ ⟨p,u⟩
    induction o using Quotient.inductionOn with
    | _ χ =>
      induction p using Quotient.inductionOn with
      | _ ψ =>
        intro h
        have eqv : Equivalent (diagram χ t.val t.property) (diagram ψ u.val u.property) :=
          Quotient.exact h
        obtain ⟨f,hf,ht⟩ := (classifyData χ ψ _ _ t.property u.property).mp eqv
        exact Prod.ext (Quotient.sound ⟨f,hf⟩) (Subtype.ext ht.symm)
  · intro q
    induction q using Quotient.inductionOn with
    | _ M =>
      obtain ⟨_,_,_,_,χ,τ,hn,_,_,⟨c⟩⟩ := realizeFourierModel M
      have e : Equivalent M (diagram χ τ hn) :=
        ⟨_, inferInstanceAs (M.additiveEquivalence _).functor.Additive,
          inferInstanceAs ((M.additiveEquivalence _).functor.Linear k), ⟨c⟩⟩
      exact ⟨⟨Quotient.mk _ χ, ⟨τ,hn⟩⟩, Quotient.sound e.symm⟩

@[simp] theorem classParameterEquiv_mk (χ : TYBicharacter A k) (t : NormalizedScalar A k) :
    classParameterEquiv A k (Quotient.mk _ χ,t) = Quotient.mk _ (diagram χ t.val t.property) := rfl

/-- For any base normalization the second factor is a copy of the sign
group, including characteristic two. -/
def classSignEquiv (t : NormalizedScalar A k) :
    (Quotient (bicharacterIsometry A k) × Pivotal.Sign k) ≃ Quotient (linearMonoidalSetoid A k) :=
  (Equiv.prodCongr (Equiv.refl _) (scalarSignEquiv A k t)).trans (classParameterEquiv A k)

theorem finiteClasses : Finite (Quotient (linearMonoidalSetoid A k)) := by
  classical
  letI := finiteBicharacters A k
  letI : Finite (NormalizedScalar A k) := by
    by_cases h : Nonempty (NormalizedScalar A k)
    · exact Finite.of_equiv _ (scalarSignEquiv A k h.some)
    · letI : IsEmpty (NormalizedScalar A k) := not_nonempty_iff.mp h
      infer_instance
  exact Finite.of_equiv _ (classParameterEquiv A k)

theorem card_classes (t : NormalizedScalar A k) :
    Nat.card (Quotient (linearMonoidalSetoid A k)) =
      Nat.card (Quotient (bicharacterIsometry A k)) * (if ringChar k = 2 then 1 else 2) := by
  rw [Nat.card_congr (classSignEquiv A k t).symm, Nat.card_prod, Pivotal.card_sign]

end
end TYSemigroups.TYChannels.Realization
