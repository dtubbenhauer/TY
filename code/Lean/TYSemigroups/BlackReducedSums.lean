import TYSemigroups.BlackReducedPresentation
import TYSemigroups.BlackEvaluationJuxtaposition

/-! # Normalized black diagrams on reduced boundaries and their finite sums
All erasures use only vertices incident to the global unit. Horizontal
composition literally juxtaposes the positive representatives between those
erasures. The empty list supplies the unit on the additive completion. -/
open CategoryTheory CategoryTheory.MonoidalCategory
namespace TYSemigroups.BlackPresentation.Reduced
open BlackGraded Semigroupal
noncomputable section

variable {S k : Type*} [Monoid S] [Field k] (ω : S → S → S → kˣ)
    (hω : BlackCocycle.IsCocycle ω) (hn : BlackCocycle.Normalized ω)

theorem Reduction.erase_eq {u v : Word S} (h : Reduction u v) : erase u = erase v := by
  have pre (u : Word S) (s : S) : erase (u.pre s) = strand s ++ erase u := rfl
  have flat (s : S) (l : List S) : eraseList (s::l) = strand s ++ eraseList l := rfl
  induction h with
  | same e => rw [e]
  | left a z => simp [erase,flat,strand]
  | right a z => simp [erase,flat,strand]
  | under a _ ih => simp only [pre, ih]
  | thenDo _ _ ih ih' => exact ih.trans ih'

/-- Erase every globally trivial external strand on a raw diagram, keeping
its full sequence of vertices as the middle part of the walk. -/
def eraseWalk {u v : Word S} (p : Walk u v) : Walk (rep (erase u)) (rep (erase v)) :=
  (eraseVertices u).backward.append (p.append (eraseVertices v).forward)

include hn in
theorem eraseWalk_weight {u v : Word S} (p : Walk u v) (x : Option S) :
    Weighted.weight ω x (eraseWalk p) = Weighted.weight ω x p := by
  simp [eraseWalk,Reduction.forward_weight ω hn,Reduction.backward_weight ω hn]

def eraseObject (u : Word S) : Object ω hω := erase u

include hn in
/-- Global-unit vertices in either orientation become the boundary
identity in the reduced quotient. -/
theorem erase_reduction {u v : Word S} (h : Reduction u v) :
    (Weighted.diagram ω (eraseWalk h.forward) : eraseObject ω hω u ⟶ eraseObject ω hω v) =
      eqToHom (show eraseObject ω hω u = eraseObject ω hω v from h.erase_eq) ∧
    (Weighted.diagram ω (eraseWalk h.backward) : eraseObject ω hω v ⟶ eraseObject ω hω u) =
      eqToHom (show eraseObject ω hω v = eraseObject ω hω u from h.erase_eq.symm) := by
  constructor <;> apply scalar_injective ω hω <;>
    rw [scalar_diagram,scalar_transport,eraseWalk_weight ω hn] <;>
    simp only [Reduction.forward_weight ω hn, Reduction.backward_weight ω hn,Units.val_one]

def graftReduction (u v : Boundary S) : Reduction ((rep u).join (rep v)) (rep (u++v)) :=
  .thenDo (eraseVertices _) (.same (by simp))

/-- Juxtaposition of two walks bounded by the actual unit splitting and
fusion vertices at the incoming and outgoing concatenated words. -/
def graft {u v u' v' : Boundary S} (f : Walk (rep u) (rep u')) (g : Walk (rep v) (rep v')) :
    Walk (rep (u++v)) (rep (u'++v')) :=
  (graftReduction u v).backward.append ((f.juxtapose g).append (graftReduction u' v').forward)

include hn in
theorem tensorMap_diagram {u v u' v' : Object ω hω} (f : Walk (rep u) (rep u')) (g : Walk (rep v) (rep v')) :
    tensorMap ω hω (u:=u) (u':=u') (v:=v) (v':=v') (Weighted.diagram ω f) (Weighted.diagram ω g) =
      Weighted.diagram ω (graft f g) := by
  apply scalar_injective ω hω
  rw [tensorMap_scalar,scalar_diagram,scalar_diagram, scalar_diagram]
  simp [graft,Reduction.forward_weight ω hn,Reduction.backward_weight ω hn,Weighted.juxtapose_weight ω hω]

@[simp] theorem scalar_zero (u v : Object ω hω) : scalar ω hω (0 : u ⟶ v) = 0 := by simp [scalar]
@[simp] theorem scalar_add {u v : Object ω hω} (f g : u ⟶ v) :
    scalar ω hω (f+g) = scalar ω hω f + scalar ω hω g := by simp [scalar]; rfl

local notation "D" => ofMonoidal (Object ω hω)
local notation "F" => evaluation ω hω

def tensorBiadditive :
    letI := monoidal ω hω hn
    (D).Biadditive := by
  letI := monoidal ω hω hn
  constructor <;> intros <;> apply scalar_injective ω hω <;>
    dsimp only [ofMonoidal] <;> 
    simp only [show @MonoidalCategoryStruct.tensorHom _ _ _ = @tensorMap _ _ _ _ ω hω from rfl,
      tensorMap_scalar,scalar_zero,scalar_add,mul_zero,zero_mul,add_mul,mul_add]

def unitData :
    letI := monoidal ω hω hn
    (D).UnitData := by
  letI := monoidal ω hω hn
  exact {
    obj := 𝟙_ _
    left X := λ_ X
    right X := ρ_ X
    left_natural := by intros; simpa only [ofMonoidal,id_tensorHom] using leftUnitor_naturality _
    right_natural := by intros; simpa only [ofMonoidal,tensorHom_id] using rightUnitor_naturality _
    triangle := by intros; simpa only [ofMonoidal,id_tensorHom,tensorHom_id] using triangle _ _ }

def additiveMonoidalCategory : MonoidalCategory (Mat_ (Object ω hω)) := by
  letI := monoidal ω hω hn
  exact ((unitData ω hω hn).onSums (tensorBiadditive ω hω hn)).monoidal

def additiveEquivalence :
    letI := additiveMonoidalCategory ω hω hn
    (ofMonoidal (Mat_ (Object ω hω))).Equivalence (BlackGraded.semigroupal ω hω) := by
  letI := monoidal ω hω hn
  let E := wordEquivalence ω hω hn
  letI : E.underlying.functor.Additive := inferInstanceAs (F).Additive
  exact E.onSums (tensorBiadditive ω hω hn) (Line.tensor_biadditive ω hω)

local notation "E" => Semigroupal.Equivalence.underlying (additiveEquivalence ω hω hn)

instance additiveLinear : (E).functor.Linear k := inferInstanceAs ((entryFunctor (F)).Linear k)

def additiveEvaluationMonoidal :
    letI := additiveMonoidalCategory ω hω hn
    letI := BlackGraded.monoidal ω hω hn
    (E).functor.Monoidal := by
  letI := additiveMonoidalCategory ω hω hn
  letI := BlackGraded.monoidal ω hω hn
  let K : (ofMonoidal (Mat_ (Object ω hω))).Comparison (ofMonoidal (Space S k)) (E).functor :=
    (additiveEquivalence ω hω hn).comparison
  exact (K.withUnit (Iso.refl _)).toMonoidal

/-- Theorem 2D.5 with global-unit erasure in the monoid case. Both directions
of the linear equivalence and its unit and counit are monoidal. -/
theorem monoidalPresentationEquivalence :
    letI := additiveMonoidalCategory ω hω hn
    letI := BlackGraded.monoidal ω hω hn
    letI := additiveEvaluationMonoidal ω hω hn
    letI := (E).inverseMonoidal
    (E).IsMonoidal := by
  letI := additiveMonoidalCategory ω hω hn
  letI := BlackGraded.monoidal ω hω hn
  letI := additiveEvaluationMonoidal ω hω hn
  letI := (E).inverseMonoidal
  infer_instance

end
end TYSemigroups.BlackPresentation.Reduced
