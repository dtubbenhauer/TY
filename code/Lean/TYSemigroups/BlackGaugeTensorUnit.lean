import TYSemigroups.BlackGaugeOnSums
import TYSemigroups.BlackGradedMonoidal

/-! Proposition 2F.1 for a semigroup with no chosen global unit.
A prospective unit may be an arbitrary finite graded vector space.
The converse works even when the given cocycle has not been normalized. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Duality
noncomputable section
variable {S k : Type*} [Semigroup S] [Field k] (ω : S → S → S → kˣ)
  (hω : BlackCocycle.IsCocycle ω)
local notation "L" => Gauge.single (k := k)
local notation "Z" => BlackGraded.semigroupal ω hω

omit [Semigroup S] in
private theorem uniqueOfIso {M : Space S k} {s : S} (e : M ≅ L s) : Nonempty (Unique M.ι) := by
  obtain ⟨hn,hs⟩ := (Gauge.one_summand_iff (L s)).mp ⟨inferInstanceAs (Unique PUnit)⟩
  apply (Gauge.one_summand_iff M).mpr
  constructor
  · intro h
    apply hn
    have he := congrArg (fun f : End M => e.inv ≫ f ≫ e.hom) h
    simpa using he
  · intro p
    obtain ⟨c,hc⟩ := hs (e.inv ≫ p ≫ e.hom)
    exact ⟨c, by simpa using congrArg (fun f => e.hom ≫ f ≫ e.inv) hc⟩

/-- Conditional unitors at an actual two-sided identity, with ω arbitrary.
Their scalars are 1 for a normalized cocycle. -/
def unitFromIdentity (e : S) (hl : ∀ a, e*a=a) (hr : ∀ a, a*e=a) : (Z).UnitData := by
  let U : (Line.semigroupal ω hω).UnitData := {
    obj := ⟨e⟩
    left := fun X => Line.unitIso (hl _) (ω e e X.degree)⁻¹
    right := fun X => Line.unitIso (hr _) (ω X.degree e e)
    left_natural := by
      intro X Y f
      apply Subtype.ext
      change (1 * f.val) * (↑((ω e e Y.degree)⁻¹) : k) = (↑((ω e e X.degree)⁻¹) : k) * f.val
      by_cases h : X.degree = Y.degree
      · rw [congrArg (ω e e) h]; simp [mul_comm]
      · simp [f.property h]
    right_natural := by
      intro X Y f
      apply Subtype.ext
      change (f.val * 1) * (ω Y.degree e e : k) = (ω X.degree e e : k) * f.val
      by_cases h : X.degree = Y.degree
      · rw [congrArg (fun d => ω d e e) h]; simp [mul_comm]
      · simp [f.property h]
    triangle := by
      intro X Y
      apply Subtype.ext
      change (ω X.degree e Y.degree : k) * (1 * (↑((ω e e Y.degree)⁻¹) : k)) = (ω X.degree e e : k)*1
      have h := congrArg Additive.ofMul (hω X.degree e e Y.degree)
      have H : ω X.degree e Y.degree / ω e e Y.degree = ω X.degree e e := by
        apply Additive.ofMul.injective
        simp only [hr, hl, ofMul_mul] at h
        simp only [ofMul_div]
        linear_combination (norm := abel) -h
      simpa [div_eq_mul_inv] using congrArg Units.val H }
  exact U.onSums (Line.tensor_biadditive ω hω)

/-- A unit acts by tensoring the lines, even if it was supplied as a matrix
object. Its sole degree is a two-sided identity in the original semigroup. -/
theorem tensorUnit_iff [Nonempty S] :
    Nonempty (Z).UnitData ↔ ∃ e : S, (∀ s, e*s=s) ∧ (∀ s, s*e=s) := by
  constructor
  · rintro ⟨U⟩
    let a := Classical.choice (inferInstance : Nonempty S)
    letI : Unique (U.obj.ι × PUnit) := Classical.choice (uniqueOfIso (U.left (L a)))
    let i := (default : U.obj.ι × PUnit).1
    letI : Unique U.obj.ι :=
      { default := i, uniq := fun j => congrArg Prod.fst (Subsingleton.elim (j,PUnit.unit) default) }
    refine ⟨(U.obj.X i).degree, fun s => ?_, fun s => ?_⟩
    · letI : Unique (L s).ι := inferInstanceAs (Unique PUnit)
      letI : Unique ((Z).tensor U.obj (L s)).ι := inferInstanceAs (Unique (U.obj.ι × PUnit))
      exact Gauge.degree_eq_of_singleton_iso (U.left (L s)) (i,.unit) .unit
    · letI : Unique (L s).ι := inferInstanceAs (Unique PUnit)
      letI : Unique ((Z).tensor (L s) U.obj).ι :=
        { default := (.unit,i), uniq := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
      exact Gauge.degree_eq_of_singleton_iso (U.right (L s)) (.unit,i) .unit
  · rintro ⟨e,hl,hr⟩
    exact ⟨unitFromIdentity ω hω e hl hr⟩

end
end TYSemigroups.BlackGraded.Duality
