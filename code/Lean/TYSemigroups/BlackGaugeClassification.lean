import TYSemigroups.BlackGradedLines
import TYSemigroups.BlackGaugeCohomology
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Tactic.FieldSimp

/-! # Relabelling and cohomology for homogeneous lines

Recover a semigroup isomorphism and a cochain from any linear semigroupal
equivalence on homogeneous lines. Conversely, construct the tensor isomorphisms
from a coboundary witnessing equality in degree-three cohomology. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Gauge

variable {S T k : Type*} [Field k]

def isoScalar {U V : Line S k} (i : U ≅ V) : kˣ where
  val := i.hom.val
  inv := i.inv.val
  val_inv := congrArg Subtype.val i.hom_inv_id
  inv_val := congrArg Subtype.val i.inv_hom_id

theorem degree_eq_of_iso {U V : Line S k} (i : U ≅ V) : U.degree = V.degree := by
  by_contra h
  exact (isoScalar i).ne_zero (i.hom.property h)

/-- A linear functor preserves the scalar of any homogeneous map. -/
theorem map_scalar (F : Line S k ⥤ Line T k) [F.Additive] [F.Linear k]
    {U V : Line S k} (u : U ⟶ V) : (F.map u).val = u.val := by
  by_cases h : U = V
  · subst V
    have hu : u = u.val • 𝟙 U := Subtype.ext (mul_one u.val).symm
    conv_lhs => rw [hu, F.map_smul, F.map_id]
    exact mul_one _
  · have hz := u.property (fun he => h (Line.ext he))
    have hu : u = 0 := Subtype.ext hz
    rw [hu, F.map_zero]
    rfl

def relabel (f : S ≃ T) : Line S k ⥤ Line T k where
  obj X := ⟨f X.degree⟩
  map {_ _} u := ⟨u.val, fun h => u.property (fun e => h (congrArg f e))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (f : S ≃ T) : (relabel (k := k) f).Additive where
  map_add := by intros; rfl

instance (f : S ≃ T) : (relabel (k := k) f).Linear k where
  map_smul _ _ := rfl

instance (f : S ≃ T) : (relabel (k := k) f).Faithful where
  map_injective {X Y} _ _ h := Subtype.ext (congrArg (fun z : (relabel f).obj X ⟶ (relabel f).obj Y => z.val) h)

instance (f : S ≃ T) : (relabel (k := k) f).Full where
  map_surjective {_ _} u := ⟨⟨u.val, fun h => u.property (fun he => h (f.injective he))⟩, rfl⟩

instance (f : S ≃ T) : (relabel (k := k) f).EssSurj where
  mem_essImage Y := ⟨⟨f.symm Y.degree⟩, ⟨Line.unitIso (f.apply_symm_apply _) 1⟩⟩

instance (f : S ≃ T) : (relabel (k := k) f).IsEquivalence where

noncomputable def relabelEquiv (f : S ≃ T) : Line S k ≌ Line T k :=
  (relabel f).asEquivalence

variable [Semigroup S] [Semigroup T] {ω : BlackCocycle.Cocycle S kˣ} {η : BlackCocycle.Cocycle T kˣ}
local notation "P" => Line.semigroupal ω.val ω.property
local notation "Q" => Line.semigroupal η.val η.property

def inducedRelabelling (E : Semigroupal.Equivalence P Q) : S ≃* T where
  toFun s := (E.underlying.functor.obj ⟨s⟩).degree
  invFun t := (E.underlying.inverse.obj ⟨t⟩).degree
  left_inv s := (degree_eq_of_iso (E.underlying.unitIso.app ⟨s⟩)).symm
  right_inv t := degree_eq_of_iso (E.underlying.counitIso.app ⟨t⟩)
  map_mul' a b := (degree_eq_of_iso (E.comparison.μ ⟨a⟩ ⟨b⟩)).symm

theorem class_eq_of_equivalence (E : Semigroupal.Equivalence P Q)
    [E.underlying.functor.Additive] [E.underlying.functor.Linear k] :
    BlackCocycle.classOf S kˣ (BlackCocycle.restrict (inducedRelabelling E).toMulHom η) =
      BlackCocycle.classOf S kˣ ω := by
  apply (BlackCocycle.classOf_eq_iff _ _).mpr
  let z (a b : S) := isoScalar (E.comparison.μ ⟨a⟩ ⟨b⟩)
  refine ⟨z, fun a b c => ?_⟩
  let f := inducedRelabelling E
  let F := E.underlying.functor
  have hh := congrArg Subtype.val (E.comparison.assoc ⟨a⟩ ⟨b⟩ ⟨c⟩)
  change ((z a b : k) * 1) * ((z (a*b) c : k) * (F.map _).val) =
    (η.val (f a) (f b) (f c) : k) * ((1 * (z b c : k)) * (z a (b*c) : k)) at hh
  rw [map_scalar F] at hh
  change _ * (_ * (ω.val a b c : k)) = _ at hh
  change ω.val a b c = η.val (f a) (f b) (f c) * _
  apply Units.ext
  simp only [BlackCocycle.coboundary, Units.val_mul, Units.val_div_eq_div_val]
  field_simp
  simpa only [one_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using hh

def gaugeComparison (f : S ≃* T) (z : S → S → kˣ)
    (h : ∀ a b c, ω.val a b c = η.val (f a) (f b) (f c) * BlackCocycle.coboundary z a b c) :
    Semigroupal.Comparison P Q (relabel f.toEquiv) where
  «μ» X Y := Line.unitIso (map_mul f X.degree Y.degree).symm (z X.degree Y.degree)
  natural {X Y X' Y'} p q := by
    apply Subtype.ext
    change (z X.degree Y.degree : k) * (p.val * q.val) =
      (p.val * q.val) * (z X'.degree Y'.degree : k)
    by_cases hx : X.degree = X'.degree
    · by_cases hy : Y.degree = Y'.degree
      · rw [congrArg₂ z hx hy, mul_comm]
      · simp [q.property hy]
    · simp [p.property hx]
  assoc X Y Z := by
    apply Subtype.ext
    change ((z _ _ : k) * 1) * ((z _ _ : k) * (ω.val _ _ _ : k)) =
      (η.val (f _) (f _) (f _) : k) * ((1 * (z _ _ : k)) * (z _ _ : k))
    rw [h]
    simp [BlackCocycle.coboundary, Line.semigroupal, Line.tensor]
    field_simp
    ring

noncomputable def gaugeEquivalence (f : S ≃* T) (he :
    BlackCocycle.classOf S kˣ (BlackCocycle.restrict f.toMulHom η) =
      BlackCocycle.classOf S kˣ ω) : Semigroupal.Equivalence P Q where
  underlying := relabelEquiv f.toEquiv
  comparison := gaugeComparison f (Classical.choose ((BlackCocycle.classOf_eq_iff _ _).mp he))
    (Classical.choose_spec ((BlackCocycle.classOf_eq_iff _ _).mp he))

theorem equivalence_iff :
    (∃ E : Semigroupal.Equivalence P Q,
      E.underlying.functor.Additive ∧ E.underlying.functor.Linear k) ↔
    ∃ f : S ≃* T, BlackCocycle.classOf S kˣ (BlackCocycle.restrict f.toMulHom η) =
      BlackCocycle.classOf S kˣ ω := by
  constructor
  · rintro ⟨E, hA, hL⟩
    exact ⟨inducedRelabelling E, class_eq_of_equivalence E⟩
  · rintro ⟨f, h⟩
    exact ⟨gaugeEquivalence f h, inferInstanceAs (relabel (k := k) f.toEquiv).Additive,
      inferInstanceAs (Functor.Linear k (relabel (k := k) f.toEquiv))⟩

end TYSemigroups.BlackGraded.Gauge
