import TYSemigroups.ChannelKernels
import TYSemigroups.PathOutputs
import TYSemigroups.PathTensor

/-! A uniform check of all eight ambient fusion relators on a regular path
with a spectator. The two elementary contractions are exhibited separately:
their equality is the inverse pentagon on the four local input labels.
-/

namespace TYSemigroups.PathRecoupling

open Diagram PathTensor ChannelKernels
open VertexGauge.RawCoefficients

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]

variable (I : GroupIdeal A S) (χ : TYBicharacter A k) (τ : k)

/-- A matrix entry of a linear evaluation on ambient diagrams. -/
abbrev EntryFamily :=
    ∀ {U V : Word S} (o q : Option A),
      Path (localWord I V) o q → Path (localWord I U) o q →
        Diagram.Linear (I := I) k U V →ₗ[k] k

/-- Coefficient of the right-comb two-vertex fusion with intermediate local
label `h`, evaluated against the right-comb path with interior labels `l,b`. -/
noncomputable def rightValue (r s t q z b l o h : Option A) : k :=
  backward χ τ s t q l h b * backward χ τ r h q o z l

/-- Coefficient of the left-comb two-vertex fusion on that same input path. -/
noncomputable def leftValue (r s t q z b l o e : Option A) : k :=
  backward χ τ r s b o e l * backward χ τ e t q o z b

variable [DecidableEq A]

theorem value_recouple (hτ : (Fintype.card A : k) * τ^2 = 1)
    (r s t q z b l o e : Option A) :
    leftValue χ τ r s t q z b l o e =
      ∑ h, rightValue χ τ r s t q z b l o h * backward χ τ r s t z e h :=
  (backward_pentagon χ τ hτ r s t q e z b l o).symm

variable (E : EntryFamily (k := k) I)

/-- The two local computations a matrix evaluation must supply. -/
structure FusionEntries : Prop where
  left (x y z t e : Option S) (o q : Option A) (v : Path [localLabel I t] o q)
    (p : Path [localLabel I x, localLabel I y, localLabel I z] o q) (he : e ∈ outputs I x y) (ht : t ∈ outputs I e z) :
      E (U := (Word.one x).append ((Word.one y).append (Word.one z))) (V := Word.one t)
        o q v p (atom k (leftFusion I x y z e t he ht)) =
        leftValue χ τ (localLabel I x) (localLabel I y) (localLabel I z) q
          (localLabel I t) p.2.2.1 p.1 o (localLabel I e)
  right (x y z t h : Option S) (o q : Option A) (v : Path [localLabel I t] o q)
    (p : Path [localLabel I x, localLabel I y, localLabel I z] o q) (hh : h ∈ outputs I y z) (ht : t ∈ outputs I x h) :
      E (U := (Word.one x).append ((Word.one y).append (Word.one z))) (V := Word.one t)
        o q v p (atom k (rightFusion I x y z h t hh ht)) =
        rightValue χ τ (localLabel I x) (localLabel I y) (localLabel I z) q
          (localLabel I t) p.2.2.1 p.1 o (localLabel I h)

/-- Every fusion relator (5B.2)–(5B.5) is respected when vertices have the
two stated regular path contractions. The four-input pentagon supplies the
relation before reading off the sparse entries. -/
theorem respects (hτ : (Fintype.card A : k) * τ ^ 2 = 1) (hE : FusionEntries I χ τ E)
    {U V : Word S} {f g : Diagram.Linear (I := I) k U V} (h : Recoupling I χ τ f g)
    (o q : Option A) (v : Path (localWord I V) o q) (p : Path (localWord I U) o q) :
    E o q v p f = E o q v p g := by
  classical
  cases h with
  | bbb s t u =>
    simp only [map_smul, map_sum, smul_eq_mul, hE.left (some s) (some t) (some u) (some (s*t*u)) (some (s*t)) o q v p,
      hE.right (some s) (some t) (some u) (some (s*t*u)) (some (t*u)) o q v p, value_recouple χ τ hτ]
    simp only [localLabel, Option.map, map_mul, I.retraction_incl]
    simp [backward, entry, scalar, normalized, admissible, mul_assoc, TYBicharacter.value]
    rw [Finset.sum_eq_single (I.retraction t * I.retraction u)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  | bbm s t =>
    simp only [map_smul, map_sum, smul_eq_mul, hE.left (some s) (some t) none none (some (s*t)) o q v p,
      hE.right (some s) (some t) none none none o q v p, value_recouple χ τ hτ]
    simp only [localLabel, Option.map, map_mul, I.retraction_incl]
    simp [backward, entry, scalar, normalized, admissible, mul_assoc, TYBicharacter.value]
  | bmb s t =>
    simp only [map_smul, map_sum, smul_eq_mul, hE.left (some s) none (some t) none none o q v p,
      hE.right (some s) none (some t) none none o q v p, value_recouple χ τ hτ]
    simp only [localLabel, Option.map, map_mul, I.retraction_incl]
    simp [backward, entry, scalar, normalized, admissible, mul_assoc, TYBicharacter.value]
    exact mul_comm _ _
  | mbb s t =>
    simp only [map_smul, map_sum, smul_eq_mul, hE.left none (some s) (some t) none none o q v p,
      hE.right none (some s) (some t) none (some (s*t)) o q v p, value_recouple χ τ hτ]
    simp only [localLabel, Option.map, map_mul, I.retraction_incl]
    simp [backward, entry, scalar, normalized, admissible, mul_assoc, TYBicharacter.value]
  | bmm s x =>
    simp only [map_smul, map_sum, smul_eq_mul, hE.left (some s) none none (some (I.incl x)) none o q v p,
      hE.right (some s) none none (some (I.incl x)) (some (I.incl ((I.retraction s)⁻¹*x))) o q v p, value_recouple χ τ hτ]
    simp only [localLabel, Option.map, map_mul, I.retraction_incl]
    simp [backward, entry, scalar, normalized, admissible, mul_assoc, TYBicharacter.value]
    rw [Finset.sum_eq_single ((I.retraction s)⁻¹ * x)]
    · simp
    · intro b _ hb
      have hx : I.retraction s * b ≠ x := fun he => hb (eq_inv_mul_iff_mul_eq.mpr he)
      simp [hx]
    · simp
  | mbm s x =>
    simp only [map_smul, map_sum, smul_eq_mul, hE.left none (some s) none (some (I.incl x)) none o q v p,
      hE.right none (some s) none (some (I.incl x)) none o q v p, value_recouple χ τ hτ]
    simp only [localLabel, Option.map, map_mul, I.retraction_incl]
    simp [backward, entry, scalar, normalized, admissible, mul_assoc, TYBicharacter.value]
    exact mul_comm _ _
  | mmb s x =>
    simp only [map_smul, map_sum, smul_eq_mul, hE.left none none (some s) (some (I.incl x)) (some (I.incl (x*(I.retraction s)⁻¹))) o q v p,
      hE.right none none (some s) (some (I.incl x)) none o q v p, value_recouple χ τ hτ]
    simp only [localLabel, Option.map, map_mul, I.retraction_incl]
    simp [backward, entry, scalar, normalized, admissible, mul_assoc, TYBicharacter.value]
  | mmm a =>
    simp only [map_smul, map_sum, smul_eq_mul, hE.left none none none none (some (I.incl a)) o q v p,
      (fun b => hE.right none none none none (some (I.incl b)) o q v p), value_recouple χ τ hτ]
    simp only [localLabel, Option.map, map_mul, I.retraction_incl]
    simp [backward, entry, scalar, normalized, admissible, mul_assoc, TYBicharacter.value]

    apply Finset.sum_congr rfl
    intro b _
    rw [TYBicharacter.inverseFourier, TYBicharacter.inverseFourier, χ.value_symm b a, mul_comm]

end TYSemigroups.PathRecoupling
