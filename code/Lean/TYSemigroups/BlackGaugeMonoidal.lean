import TYSemigroups.BlackGaugeOnSums
import TYSemigroups.BlackMonoidalRecognition

/-! # Monoidal cohomological classification of twisted graded categories
Both directions use the specified tensor and normalized global unit. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.BlackGraded.Gauge
noncomputable section

private def forgetUnit {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} (p : F.CoreMonoidal) :
    (Semigroupal.ofMonoidal C).Comparison (Semigroupal.ofMonoidal D) F where
  «μ» := p.μIso
  natural f g := by
    letI := p.toLaxMonoidal
    exact (Functor.LaxMonoidal.μ_natural F f g).symm
  assoc X Y Z := by simpa only [Semigroupal.ofMonoidal,tensorHom_id,id_tensorHom] using p.associativity X Y Z

variable {S T k : Type*} [Monoid S] [Monoid T] [Field k]
variable {ω : BlackCocycle.Cocycle S kˣ} {η : BlackCocycle.Cocycle T kˣ}
variable (hn : BlackCocycle.Normalized ω.val) (hm : BlackCocycle.Normalized η.val)

theorem gradedMonoidalEquivalence_with_labels_iff (f : S ≃* T) :
    letI := monoidal ω.val ω.property hn
    letI := monoidal η.val η.property hm
    (∃ E : Space S k ≌ Space T k, E.functor.Additive ∧ E.functor.Linear k ∧
      Nonempty E.functor.CoreMonoidal ∧
      ∀ a : S, Nonempty (E.functor.obj (single a) ≅ single (f a))) ↔
      BlackCocycle.classOf S kˣ (BlackCocycle.restrict f.toMulHom η) = BlackCocycle.classOf S kˣ ω := by
  letI := monoidal ω.val ω.property hn
  letI := monoidal η.val η.property hm
  constructor
  · rintro ⟨E,hA,hL,⟨p⟩,h⟩
    exact (gradedEquivalence_with_labels_iff f).mp ⟨⟨E,forgetUnit p⟩,hA,hL,h⟩
  · intro h
    obtain ⟨E,hA,hL,h⟩ := (gradedEquivalence_with_labels_iff f).mpr h
    let J : (Semigroupal.ofMonoidal (Space S k)).Equivalence (Semigroupal.ofMonoidal (Space T k)) := E
    exact ⟨E.underlying,hA,hL,⟨J.coreMonoidal⟩,h⟩

theorem gradedMonoidalEquivalence_iff :
    letI := monoidal ω.val ω.property hn
    letI := monoidal η.val η.property hm
    (∃ E : Space S k ≌ Space T k, E.functor.Additive ∧ E.functor.Linear k ∧
      Nonempty E.functor.CoreMonoidal) ↔
    ∃ f : S ≃* T, BlackCocycle.classOf S kˣ (BlackCocycle.restrict f.toMulHom η) =
      BlackCocycle.classOf S kˣ ω := by
  letI := monoidal ω.val ω.property hn
  letI := monoidal η.val η.property hm
  constructor
  · rintro ⟨E,hA,hL,⟨p⟩⟩
    exact gradedEquivalence_iff.mp ⟨⟨E,forgetUnit p⟩,hA,hL⟩
  · rintro ⟨f,h⟩
    obtain ⟨E,hA,hL,p,_⟩ := (gradedMonoidalEquivalence_with_labels_iff hn hm f).mpr h
    exact ⟨E,hA,hL,p⟩

end
end TYSemigroups.BlackGraded.Gauge
