import TYSemigroups.EmbeddedLocalCoherence
import TYSemigroups.TYChannels
import TYSemigroups.TwoRedGauge
import TYSemigroups.TYChannelPentagon

/-! # The eight categorical coefficient types (4B.1)

Their scalar entries include the given three-red associator matrix (target
row, source column). All seven multiplicity-one coefficients are units. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels
open BlackAssociator VertexGauge VertexGauge.RawCoefficients
noncomputable section
variable {A C k : Type*} [Group A] [Fintype A] [Field k] [IsAlgClosed k]
  [Category C] [Preadditive C] [Linear k C] [HasKernels C] [MonoidalCategory C] [MonoidalPreadditive C]
  (X : Option A → C) [∀ a, Simple (X a)] [∀ a, FiniteDimensional k (X a ⟶ X a)]
  [HasBiproduct (fun a : A => X (some a))]
  (v : ∀ a b : A, X (some a) ⊗ X (some b) ≅ X (some (a*b)))
  (L : ∀ a : A, X (some a) ⊗ X none ≅ X none)
  (R : ∀ a : A, X none ⊗ X (some a) ≅ X none)
  (sq : X none ⊗ X none ≅ ⨁ fun a : A => X (some a))
  (labels : ∀ {a b}, (X a ≅ X b) → a = b)
local notation "P" => Semigroupal.ofMonoidal C
local notation "Y" => (fun a : A => X (some a))
local notation "m" => X none
local notation "p" => proj X v L R sq
local notation "i" => incl X v L R sq
local notation "F" => ChannelAssociator.entry (k:=k) X p i
local notation "sep" => (fun {a b : A} (f : X (some a) ≅ X (some b)) => Option.some.inj (labels f))

def raw : RawCoefficients A k where
  omega := coefficient (k:=k) P Y v
  u := absorptionCoefficient (k:=k) P Y v m L
  v := rightAbsorptionCoefficient (k:=k) P Y v m R
  chi := oneRedCharacter (k:=k) P Y m L R
  B a x := leftChannelCoefficient (k:=k) P Y m v L sq sep a (a⁻¹*x)
  E b x := rightChannelCoefficient (k:=k) P Y m v R sq sep (x*b⁻¹) b
  d := middleChannelCoefficient (k:=k) P Y m L R sq sep
  T := ThreeRedExtraction.associatorMatrix (k:=k) (ThreeRedExtraction.splittingOfIso sq) L R

omit [Fintype A] [MonoidalPreadditive C] in
private theorem scalarOfChange {a b c e j t : Option A} {z : k}
    (h₁ : admissible a b e) (h₂ : admissible e c t)
    (h : (α_ (X a) (X b) (X c)).hom ≫ X a ◁ p b c j ≫ p a j t =
      z • ((p a b e ▷ X c) ≫ p e c t)) : F a b c t e j = z := by
  apply smul_left_injective k (id_nonzero (X t))
  dsimp only
  rw [ChannelAssociator.entry_eq]
  simp only [ChannelAssociator.fusionRight, h, ChannelAssociator.splittingLeft, Linear.comp_smul]
  congr 1
  have u := same X v L R sq h₁
  have w := same X v L R sq h₂
  simp only [Category.assoc, ← comp_whiskerRight_assoc, u, id_whiskerRight, Category.id_comp, w]

omit [Fintype A] [HasKernels C] [MonoidalPreadditive C] [∀ a, Simple (X a)] in
private theorem proj_vertex {a b t : A} (h : a*b=t) :
    p (some a) (some b) (some t) = (vertex P Y v h).hom := by
  subst t
  simp [proj,vertex]

/-- On every admissible pair of boundary trees the actual diagram contraction
is the scalar in the eight-case table. -/
theorem raw_scalar {a b c e j t : Option A}
    (h1 : admissible a b e) (h2 : admissible e c t) (h3 : admissible b c j) (h4 : admissible a j t) :
    F a b c t e j = (raw (k:=k) X v L R sq labels).scalar a b c t e j := by
  cases a with
  | some a =>
    cases b with
    | some b =>
      cases c with
      | some c =>
        change some (a*b)=e at h1; subst e
        change some (b*c)=j at h3; subst j
        change some (a*(b*c))=t at h4; subst t
        apply scalarOfChange X v L R sq <;> try first | assumption | rfl | exact congrArg some (mul_assoc _ _ _)
        rw [proj_vertex X v L R sq rfl, proj_vertex X v L R sq rfl,
          proj_vertex X v L R sq rfl, proj_vertex X v L R sq (mul_assoc a b c).symm]
        simpa [raw,scalar,Semigroupal.ofMonoidal] using
          (fusion_change (k:=k) P Y v (a:=a) (b:=b) (c:=c) rfl rfl rfl (mul_assoc a b c).symm)
      | none =>
        change some (a*b)=e at h1; subst e
        change j=none at h3; subst j
        change t=none at h4; subst t
        apply scalarOfChange X v L R sq <;> try first | assumption | rfl | exact congrArg some (mul_assoc _ _ _)
        simpa [raw,scalar,proj,vertex,Semigroupal.ofMonoidal] using
          (absorption_change (k:=k) P Y v m L (a:=a) (b:=b) rfl)
    | none =>
      change e=none at h1; subst e
      cases c with
      | some c =>
        change j=none at h3; subst j
        change t=none at h2; subst t
        apply scalarOfChange X v L R sq <;> try first | assumption | rfl | exact congrArg some (mul_assoc _ _ _)
        simpa [raw,scalar,proj,Semigroupal.ofMonoidal] using
          (oneRedCharacter_change (k:=k) P Y m L R a c)
      | none =>
        cases j with
        | none => exact False.elim (by cases h3)
        | some j =>
          change some (a*j)=t at h4; subst t
          apply scalarOfChange X v L R sq <;> try first | assumption | rfl | exact congrArg some (mul_assoc _ _ _)
          simpa [raw,scalar,proj,vertex,squareProjection,Semigroupal.ofMonoidal] using
            (leftChannel_change (k:=k) P Y m v L sq sep (a:=a) (b:=j) rfl)
  | none =>
    cases b with
    | some b =>
      change e=none at h1; subst e
      cases c with
      | some c =>
        change some (b*c)=j at h3; subst j
        change t=none at h2; subst t
        apply scalarOfChange X v L R sq <;> try first | assumption | rfl | exact congrArg some (mul_assoc _ _ _)
        simpa [raw,scalar,proj,Semigroupal.ofMonoidal] using
          (rightAbsorption_change (k:=k) P Y v m R b c)
      | none =>
        change j=none at h3; subst j
        cases t with
        | none => exact False.elim (by cases h2)
        | some x =>
          apply scalarOfChange X v L R sq <;> try first | assumption | rfl | exact congrArg some (mul_assoc _ _ _)
          simpa [raw,scalar,proj,squareProjection,Semigroupal.ofMonoidal] using
            (middleChannel_change (k:=k) P Y m L R sq sep b x)
    | none =>
      cases e with
      | none => exact False.elim (by cases h1)
      | some e =>
        cases c with
        | some c =>
          change j=none at h3; subst j
          change some (e*c)=t at h2; subst t
          apply scalarOfChange X v L R sq <;> try first | assumption | rfl | exact congrArg some (mul_assoc _ _ _)
          simpa [raw,scalar,proj,vertex,squareProjection,Semigroupal.ofMonoidal] using
            (rightChannel_change (k:=k) P Y m v R sq sep (a:=e) (b:=c) rfl)
        | none =>
          change t=none at h2; subst t
          cases j with
          | none => exact False.elim (by cases h3)
          | some j =>
            apply smul_left_injective k (id_nonzero (X none))
            dsimp only
            rw [ChannelAssociator.entry_eq]
            simpa [raw,scalar,ChannelAssociator.splittingLeft,ChannelAssociator.fusionRight,proj,incl,
              ThreeRedExtraction.splittingOfIso] using
              (ThreeRedExtraction.associatorMatrix_entry (k:=k) (ThreeRedExtraction.splittingOfIso sq) L R e j).symm
/-- Equality of the two entry functions at all indices, including absent channels. -/
theorem raw_entry (a b c t e j : Option A) :
    (raw (k:=k) X v L R sq labels).entry a b c t e j = F a b c t e j := by
  classical
  unfold VertexGauge.RawCoefficients.entry
  split_ifs with h
  · exact (raw_scalar X v L R sq labels h.1 h.2.1 h.2.2.1 h.2.2.2).symm
  · exact (entry_zero X v L R sq _ _ _ _ _ _ h).symm

/-- The given categorical pentagon implies (4B.2) for the extracted eight-entry table. -/
theorem raw_component [MonoidalLinear k C] : (raw (k:=k) X v L R sq labels).ComponentPentagon := by
  intro a b c w e f j l t
  simp_rw [raw_entry X v L R sq labels]
  exact component X v L R sq labels a b c w e f j l t

include labels in
/-- At every admissible boundary of a triple containing a black label, the
actual associator entry is a unit. -/
theorem entry_nonzero (a b c t e j : Option A)
    (hc : a ≠ none ∨ b ≠ none ∨ c ≠ none)
    (h : admissible a b e ∧ admissible e c t ∧ admissible b c j ∧ admissible a j t) :
    F a b c t e j ≠ 0 := by
  rw [raw_scalar X v L R sq labels h.1 h.2.1 h.2.2.1 h.2.2.2]
  cases a <;> cases b <;> cases c <;> cases t <;> cases e <;> cases j <;>
    simp_all [scalar, admissible]

end
end TYSemigroups.TYChannels
