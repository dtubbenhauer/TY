import TYSemigroups.BlackReducedCoherence
import TYSemigroups.BlackWeightedCategory
import TYSemigroups.BlackGradedMonoidal
import TYSemigroups.BlackGradedComparison
import TYSemigroups.SemigroupalUnit
import TYSemigroups.InduceJuxtaposition
import TYSemigroups.MonoidalBraidings

/-! # The normalized black monoidal presentation (§2D)

The Hom between reduced boundaries is the original weighted diagram Hom on
positive representatives. Its global unit is the empty list. The tensorator
on two representatives uses the same grafted comb as for positive words. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.BlackPresentation.Reduced
open BlackGraded Semigroupal
noncomputable section
variable {S k : Type*} [Monoid S] [Field k] (ω : S → S → S → kˣ)
    (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω)

def representative (u : Boundary S) : Weighted.Object ω hω := ⟨rep u,rfl⟩
abbrev Object := InducedCategory (Weighted.Object ω hω) (representative ω hω)
def evaluation : Object ω hω ⥤ Line S k :=
  inducedFunctor (representative ω hω) ⋙ Weighted.evaluation ω hω

instance : (evaluation ω hω).Faithful := inferInstanceAs
  (inducedFunctor (representative ω hω) ⋙ Weighted.evaluation ω hω).Faithful
instance : (evaluation ω hω).Full := inferInstanceAs
  (inducedFunctor (representative ω hω) ⋙ Weighted.evaluation ω hω).Full
instance : (evaluation ω hω).Additive := inferInstanceAs
  (inducedFunctor (representative ω hω) ⋙ Weighted.evaluation ω hω).Additive
instance : (evaluation ω hω).Linear k := inferInstanceAs
  ((inducedFunctor (representative ω hω) ⋙ Weighted.evaluation ω hω).Linear k)

@[simp] theorem rep_strand (s : S) : rep (strand s) = Word.one s := by
  by_cases h : s = 1 <;> simp [strand,h,rep,Word.one]

instance : (evaluation ω hω).EssSurj where
  mem_essImage X := by
    refine ⟨strand X.degree, ⟨Line.unitIso ?_ 1⟩⟩
    change (rep (strand X.degree)).prod = X.degree
    rw [rep_strand]; rfl
instance : (evaluation ω hω).IsEquivalence where

def concat (u v : Object ω hω) : Object ω hω := @List.append (Letter S) u v
def empty : Object ω hω := ([] : Boundary S)

local notation "F" => evaluation ω hω
local notation "T" => concat ω hω

def tensorator (u v : Object ω hω) :
    Line.tensor ((F).obj u) ((F).obj v) ≅ (F).obj (T u v) :=
  Line.unitIso (rep_concat_prod u v).symm (Weighted.join ω (rep u).prod (rep v))⁻¹

def tensorMap {u u' v v' : Object ω hω} (f : u ⟶ u') (g : v ⟶ v') : T u v ⟶ T u' v' :=
  (F).preimage ((tensorator ω hω u v).inv ≫ Line.tensorMap ((F).map f) ((F).map g) ≫ (tensorator ω hω u' v').hom)

theorem tensorator_natural {u u' v v' : Object ω hω} (f : u ⟶ u') (g : v ⟶ v') :
    (tensorator ω hω u v).hom ≫ (F).map (tensorMap ω hω f g) =
      Line.tensorMap ((F).map f) ((F).map g) ≫ (tensorator ω hω u' v').hom := by
  simp [tensorMap]

def scalar {u v : Object ω hω} (f : u ⟶ v) : k := ((F).map f).val

theorem scalar_injective (u v : Object ω hω) : Function.Injective (scalar ω hω (u:=u) (v:=v)) :=
  fun _ _ h => (F).map_injective (Subtype.ext h)

@[simp] theorem scalar_id (u : Object ω hω) : scalar ω hω (𝟙 u) = 1 := by simp [scalar]
@[simp] theorem scalar_comp {u v w : Object ω hω} (f : u ⟶ v) (g : v ⟶ w) :
    scalar ω hω (f ≫ g) = scalar ω hω f * scalar ω hω g := by simp [scalar]
@[simp] theorem scalar_transport {u v : Object ω hω} (h : u = v) :
    scalar ω hω (eqToHom h) = 1 := by subst v; simp

theorem scalar_diagram (u v : Object ω hω) (p : Walk (rep u) (rep v)) :
    scalar ω hω (u:=u) (v:=v) (Weighted.diagram ω p) = (Weighted.weight ω none p : kˣ).val :=
  Weighted.evaluation_diagram ω hω (representative ω hω u) (representative ω hω v) p

theorem tensorMap_scalar {u u' v v' : Object ω hω} (f : u ⟶ u') (g : v ⟶ v') :
    scalar ω hω (tensorMap ω hω f g) =
    scalar ω hω f * scalar ω hω g * ((↑(Weighted.join ω (rep u).prod (rep v)) : k) /
      (↑(Weighted.join ω (rep u').prod (rep v')) : k)) := by
  simp only [scalar,tensorMap,Functor.map_preimage,Line.scalar_comp,Line.scalar_tensorMap]
  change (↑(((Weighted.join ω (rep u).prod (rep v))⁻¹)⁻¹) : k) * (_ * (↑((Weighted.join ω (rep u').prod (rep v'))⁻¹) : k)) = _
  simp [div_eq_mul_inv]; ring

local notation "LM" => Semigroupal.UnitData.monoidal (Line.unitData ω hω hn)

/-- The source uses concatenation of lists and the actual empty word. -/
def monoidal : MonoidalCategory (Object ω hω) := by
  letI := LM
  exact juxtapositionMonoidalCategory (F) (T) (tensorMap ω hω) (empty ω hω) (Iso.refl _)
    (tensorator ω hω) (tensorator_natural ω hω)

def evaluationMonoidal :
    letI := LM
    letI := monoidal ω hω hn
    (F).Monoidal := by
  letI := LM
  exact juxtapositionFunctorMonoidal (F) (T) (tensorMap ω hω) (empty ω hω) (Iso.refl _)
    (tensorator ω hω) (tensorator_natural ω hω)

def wordEquivalence :
    letI := monoidal ω hω hn
    (ofMonoidal (Object ω hω)).Equivalence (Line.semigroupal ω hω) := by
  letI := LM
  letI := monoidal ω hω hn
  letI := evaluationMonoidal ω hω hn
  letI : (F).asEquivalence.functor.Monoidal := evaluationMonoidal ω hω hn
  exact forgetUnitEquivalence (F).asEquivalence

/-- Both unitors and the associator on the reduced category are boundary
identifications, even for a nontrivial normalized cocycle. -/
theorem strictConstraints (u v w : Object ω hω) :
    letI := monoidal ω hω hn
    (α_ u v w).hom = eqToHom (show T (T u v) w = T u (T v w) from List.append_assoc ..) ∧
    (λ_ u).hom = eqToHom (show T (empty ω hω) u = u from rfl) ∧
    (ρ_ u).hom = eqToHom (show T u (empty ω hω) = u from List.append_nil _) := by
  letI := LM
  letI := monoidal ω hω hn
  letI := evaluationMonoidal ω hω hn
  constructor
  · apply scalar_injective ω hω
    rw [scalar_transport]
    have h := congrArg Subtype.val (Functor.LaxMonoidal.associativity (F) u v w)
    let x := (rep u).prod; let y := (rep v).prod; let z := (rep w).prod
    let j := fun a (b : Object ω hω) => Weighted.join ω a (rep b)
    change ((↑((j x v)⁻¹) : k) * 1) * ((↑((j (rep (T u v)).prod w)⁻¹) : k) * scalar ω hω (α_ u v w).hom) =
      (ω x y z : k) * ((1 * (↑((j y w)⁻¹) : k)) * (↑((j x (T v w))⁻¹) : k)) at h
    have c := congrArg Units.val (concat_coherence ω hn hω x v w)
    change (j x (T v w) : kˣ).val * (j y w : kˣ).val = (ω x y z : k) * (j x v : k) * (j (x*y) w : k) at c
    have hp : (rep (T u v)).prod = x*y := rep_concat_prod u v
    rw [hp] at h
    simp only [Units.val_inv_eq_inv_val,mul_one,one_mul] at h
    field_simp at h
    have nz : (j x (T v w) : k) * (j y w : k) ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    apply (mul_right_cancel₀ nz)
    linear_combination h - c
  · constructor
    · apply scalar_injective ω hω
      rw [scalar_transport]
      have h := congrArg Subtype.val (Functor.LaxMonoidal.left_unitality (F) u)
      change 1 = (1 * 1) * ((↑((Weighted.join ω 1 (rep u))⁻¹) : k) * scalar ω hω (λ_ u).hom) at h
      simpa [one_join ω hn] using h.symm
    · apply scalar_injective ω hω
      rw [scalar_transport]
      have h := congrArg Subtype.val (Functor.LaxMonoidal.right_unitality (F) u)
      change 1 = (1 * 1) * ((↑((Weighted.join ω (rep u).prod (rep []))⁻¹) : k) * scalar ω hω (ρ_ u).hom) at h
      simpa [rep, Word.one, Weighted.join, Weighted.combWeight] using h.symm

end
end TYSemigroups.BlackPresentation.Reduced
