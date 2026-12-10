import TYSemigroups.RegularFaithfulness
import TYSemigroups.WholeGroupIdeal
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! Relabelling diagrams along a homomorphism that respects the embedding
of the same group ideal. The regular action depends only on the projected
labels, so it detects all relations before and after relabelling. -/

namespace TYSemigroups.Diagram

variable {A S T k : Type*} [CommGroup A] [Semigroup S] [Semigroup T] [Field k] [Fintype A]
    {I : GroupIdeal A S} {J : GroupIdeal A T}

/-- A multiplicative change of ambient labels acting identically on the ideal. -/
structure IdealRelabelling (I : GroupIdeal A S) (J : GroupIdeal A T) where
  hom : S →ₙ* T
  incl (a : A) : hom (I.incl a) = J.incl a

namespace IdealRelabelling

set_option maxHeartbeats 1200000

variable (F : IdealRelabelling I J)

omit [Fintype A] in
private theorem retract (s : S) : J.retraction (F.hom s) = I.retraction s := by
  apply J.incl_injective
  rw [J.incl_retraction, ← F.incl, I.incl_retraction, map_mul]
  exact congrArg (F.hom s * ·) (F.incl 1).symm

def lbl (s : Option S) : Option T := s.map F.hom

def word (U : Word S) : Word T := ⟨F.lbl U.head, U.tail.map F.lbl⟩

omit [Fintype A] in
theorem append (U V : Word S) : F.word (U.append V) = (F.word U).append (F.word V) := by
  simp [word, Word.append]

omit [Fintype A] in
private theorem label_path (x : Option S) : localLabel J (F.lbl x) = localLabel I x := by
  cases x <;> simp [localLabel, lbl, retract]

omit [Fintype A] in
private theorem word_path (U : Word S) : localWord J (F.word U) = localWord I U := by
  simp only [word, localWord, List.map_map, F.label_path]
  congr 2
  funext x
  exact F.label_path x

/-- The output channel keeps its group label under the change of ambient semigroup. -/
def output (x y : Option S) (t : outputs I x y) : outputs J (F.lbl x) (F.lbl y) := by
  classical
  refine ⟨F.lbl t.val, ?_⟩
  obtain ⟨t, ht⟩ := t
  cases x <;> cases y <;> simp [outputs, FusionRules.simple] at ht
  · obtain ⟨a,rfl⟩ := ht
    simp [lbl, outputs, FusionRules.simple, F.incl]
  all_goals subst t; simp [lbl, outputs, FusionRules.simple]

variable (χ : TYBicharacter A k) (τ : k)
local notation "D" => globalRelations I χ τ
local notation "D'" => globalRelations J χ τ

private noncomputable def interpretation : Interpretation I k
    (fun U V => Hom D' (F.word U) (F.word V)) where
  identity U := ofRaw D' (.id (F.word U))
  project x y t := ofRaw D' (.proj _ _ (F.output x y t))
  includeVertex x y t := ofRaw D' (.incl _ _ (F.output x y t))
  stack := compQ D'
  juxtapose {U V X Y} := (tensorQ D').compr₂ (castQ (F.append U X).symm (F.append V Y).symm).toLinearMap

open PathTensor

private def linearCast {a b c d : List (Option A)} (ha : a = c) (hb : b = d) :
    PathTensor.Hom k a b →ₗ[k] PathTensor.Hom k c d := by cases ha; cases hb; exact LinearMap.id

private lemma comp_cast {a b c d e f : List (Option A)} (ha : a=d) (hb : b=e) (hc : c=f)
    (u : PathTensor.Hom k a b) (v : PathTensor.Hom k b c) :
    PathTensor.comp (castHom ha hb u) (castHom hb hc v) = castHom ha hc (PathTensor.comp u v) := by
  cases ha; cases hb; cases hc; rfl

omit [Fintype A] in
private lemma tensor_cast {a b c d e f g h : List (Option A)}
    (ha : a=e) (hb : b=f) (hc : c=g) (hd : d=h)
    (u : PathTensor.Hom k a b) (v : PathTensor.Hom k c d) :
    PathTensor.tensor (castHom ha hb u) (castHom hc hd v) =
      castHom (congrArg₂ List.append ha hc) (congrArg₂ List.append hb hd) (PathTensor.tensor u v) := by
  cases ha; cases hb; cases hc; cases hd; rfl

omit [Field k] [Fintype A] in
private lemma cast_compose {a b c d e f : List (Option A)}
    (ha : a=c) (hb : b=d) (hc : c=e) (hd : d=f) (u : PathTensor.Hom k a b) :
    castHom hc hd (castHom ha hb u) = castHom (ha.trans hc) (hb.trans hd) u := by
  cases ha; cases hb; cases hc; cases hd; rfl

variable (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "E" => regularEvaluation I χ τ hτ
local notation "E'" => regularEvaluation J χ τ hτ
local notation "P" => pathInterpretation I χ τ
local notation "Q" => F.interpretation χ τ

private theorem eval_cast {U V X Y : Word T} (hu : U=X) (hv : V=Y) (f : Hom D' U V) :
    E' _ _ (castQ hu hv f) =
      castHom (congrArg (localWord J) hu) (congrArg (localWord J) hv) (E' _ _ f) := by
  cases hu; cases hv; rfl

private theorem eval_comp {U V W : Word T} (f : Hom D' U V) (g : Hom D' V W) :
    E' _ _ (compQ D' f g) = PathTensor.comp (E' _ _ f) (E' _ _ g) :=
  Interpretation.descend_comp _ _ _ _

private theorem eval_tensor {U V X Y : Word T} (f : Hom D' U V) (g : Hom D' X Y) :
    E' _ _ (tensorQ D' f g) = castHom (localWord_append J _ _).symm (localWord_append J _ _).symm
      (PathTensor.tensor (E' _ _ f) (E' _ _ g)) := by
  unfold regularEvaluation
  rw [Interpretation.descend_tensor]
  exact Diagram.castLinear_apply _ _ _

omit [Fintype A] in
private lemma id_transport {a b : List (Option A)} (h : a=b) :
    PathTensor.identity k b = castHom h h (PathTensor.identity k a) := by cases h; rfl

omit [Fintype A] in
private lemma project_transport {a b t x y z : Option A} (ha : a=x) (hb : b=y) (ht : t=z) :
    PathTensor.project χ τ x y z = castHom (congrArg₂ (fun u v => [u,v]) ha hb)
      (congrArg (fun r => [r]) ht) (PathTensor.project χ τ a b t) := by cases ha; cases hb; cases ht; rfl

omit [Fintype A] in
private lemma incl_transport {a b t x y z : Option A} (ha : a=x) (hb : b=y) (ht : t=z) :
    PathTensor.includeChannel χ τ x y z = castHom (congrArg (fun r => [r]) ht)
      (congrArg₂ (fun u v => [u,v]) ha hb) (PathTensor.includeChannel χ τ a b t) := by cases ha; cases hb; cases ht; rfl

private theorem raw_path {U V : Word S} (f : Raw I U V) :
    E' _ _ ((Q).onRaw f) = castHom (F.word_path U).symm (F.word_path V).symm ((P).onRaw f) := by
  induction f with
  | id U =>
    change E' _ _ (ofRaw D' (.id _)) = castHom _ _ (PathTensor.identity k _)
    rw [regularEvaluation, Interpretation.descend_ofRaw]
    change PathTensor.identity k _ = _
    exact id_transport (F.word_path U).symm
  | proj x y t =>
    change E' _ _ (ofRaw D' (.proj _ _ _)) = castHom _ _ (PathTensor.project χ τ _ _ _)
    rw [regularEvaluation, Interpretation.descend_ofRaw]
    change PathTensor.project χ τ (localLabel J (F.lbl x)) (localLabel J (F.lbl y)) (localLabel J (F.lbl t.val)) = _
    exact project_transport χ τ (F.label_path x).symm (F.label_path y).symm (F.label_path t.val).symm
  | incl x y t =>
    change E' _ _ (ofRaw D' (.incl _ _ _)) = castHom _ _ (PathTensor.includeChannel χ τ _ _ _)
    rw [regularEvaluation, Interpretation.descend_ofRaw]
    change PathTensor.includeChannel χ τ (localLabel J (F.lbl x)) (localLabel J (F.lbl y)) (localLabel J (F.lbl t.val)) = _
    exact incl_transport χ τ (F.label_path x).symm (F.label_path y).symm (F.label_path t.val).symm
  | comp f g hf hg =>
    change E' _ _ (compQ D' _ _) = castHom _ _ (PathTensor.comp _ _)
    rw [eval_comp, hf, hg, comp_cast]
  | tensor f g hf hg =>
    change E' _ _ (castQ _ _ (tensorQ D' _ _)) = _
    rw [eval_cast, eval_tensor, hf, hg, tensor_cast, cast_compose, cast_compose, path_onRaw_tensor,
      cast_compose]

private theorem linear_path {U V : Word S} (f : Linear (I := I) k U V) :
    E' _ _ ((Q).onLinear f) =
      linearCast (F.word_path U).symm (F.word_path V).symm ((P).onLinear f) := by
  have eq : (E' _ _).comp (Q).onLinear =
      (linearCast (F.word_path U).symm (F.word_path V).symm).comp (P).onLinear := by
    apply Finsupp.lhom_ext'
    intro a
    apply LinearMap.ext_ring
    change E' _ _ ((Q).onLinear (atom k a)) = linearCast _ _ ((P).onLinear (atom k a))
    rw [Interpretation.onLinear_atom, Interpretation.onLinear_atom]
    exact (F.raw_path χ τ hτ a).trans (by
      have transport {a b c d : List (Option A)} (ha : a=c) (hb : b=d) (f : PathTensor.Hom k a b) :
          castHom ha hb f = linearCast ha hb f := by cases ha; cases hb; rfl
      apply transport)
  exact DFunLike.congr_fun eq f

variable [Fintype T]

include hτ in
private theorem respects : (Q).Respects D := by
  intro U V f g h
  apply regularEvaluation_injective J χ τ hτ
  rw [F.linear_path, F.linear_path, path_respects I χ τ hτ h]

/-- Relabel every generating vertex and pass to the presented Hom spaces. -/
noncomputable def mapHom (U V : Word S) : Hom D U V →ₗ[k] Hom D' (F.word U) (F.word V) :=
  (Q).descend (F.respects χ τ hτ) U V

/-- A fusion vertex is carried to the fusion vertex on the relabelled strands. -/
theorem map_project (x y : Option S) (t : outputs I x y) :
    F.mapHom χ τ hτ _ _ (ofRaw D (.proj x y t)) = ofRaw D' (.proj _ _ (F.output x y t)) :=
  (Q).descend_ofRaw _ _

/-- A splitting vertex is carried to the corresponding splitting vertex. -/
theorem map_include (x y : Option S) (t : outputs I x y) :
    F.mapHom χ τ hτ _ _ (ofRaw D (.incl x y t)) = ofRaw D' (.incl _ _ (F.output x y t)) :=
  (Q).descend_ofRaw _ _

/-- The regular path action of a relabelled diagram is preserved. -/
theorem map_path {U V : Word S} (f : Hom D U V) :
    E' _ _ (F.mapHom χ τ hτ U V f) = castHom (F.word_path U).symm (F.word_path V).symm (E _ _ f) := by
  refine Submodule.Quotient.induction_on _ f fun a => ?_
  have h := F.linear_path χ τ hτ a
  have transport {a b c d : List (Option A)} (ha : a=c) (hb : b=d) (f : PathTensor.Hom k a b) :
      linearCast ha hb f = castHom ha hb f := by cases ha; cases hb; rfl
  exact h.trans (transport _ _ _)

/-- Relabelling takes a juxtaposition to the juxtaposition of its images. -/
theorem map_tensor {U V X Y : Word S} (f : Hom D U V) (g : Hom D X Y) :
    F.mapHom χ τ hτ _ _ (tensorQ D f g) =
      castQ (F.append U X).symm (F.append V Y).symm
        (tensorQ D' (F.mapHom χ τ hτ _ _ f) (F.mapHom χ τ hτ _ _ g)) :=
  Interpretation.descend_tensor _ _ _ _

open CategoryTheory

/-- Linear functor obtained by changing ambient labels, preserving the fusion vertices. -/
noncomputable def functor : Object D ⥤ Object D' where
  obj X := ⟨F.word X.word⟩
  map f := F.mapHom χ τ hτ _ _ f
  map_id _ := (Q).descend_ofRaw _ _
  map_comp f g := (Q).descend_comp _ f g

instance functor_additive : (F.functor χ τ hτ).Additive where
  map_add {U V} f g := (F.mapHom χ τ hτ U.word V.word).map_add f g

instance functor_linear : (F.functor χ τ hτ).Linear k where
  map_smul {U V} f r := (F.mapHom χ τ hτ U.word V.word).map_smul r f

instance functor_faithful [Fintype S] : (F.functor χ τ hτ).Faithful where
  map_injective {U V} {f g} h := by
    apply regularEvaluation_injective I χ τ hτ
    have he := congrArg (E' (F.word U.word) (F.word V.word)) h
    change E' _ _ (F.mapHom χ τ hτ _ _ f) = E' _ _ (F.mapHom χ τ hτ _ _ g) at he
    rw [F.map_path, F.map_path] at he
    have inj {a b c d : List (Option A)} (ha : a=c) (hb : b=d) :
        Function.Injective (fun f : PathTensor.Hom k a b => castHom ha hb f) := by
      cases ha; cases hb; exact fun _ _ h => h
    exact inj _ _ he

/-- Include the positive-word ideal calculus into the ambient calculus. -/
def includeIdeal (I : GroupIdeal A S) : IdealRelabelling (GroupIdeal.whole A) I where
  hom := I.incl
  incl _ := rfl

/-- Project the ambient calculus back to its group labels. -/
noncomputable def retractIdeal (I : GroupIdeal A S) : IdealRelabelling I (GroupIdeal.whole A) where
  hom := I.retraction
  incl := I.retraction_incl

omit [Fintype A] in
private theorem retract_word (I : GroupIdeal A S) (U : Word A) :
    (retractIdeal I).word ((includeIdeal I).word U) = U := by
  have l (a : Option A) : (retractIdeal I).lbl ((includeIdeal I).lbl a) = a := by
    cases a <;> simp [lbl, retractIdeal, includeIdeal, I.retraction_incl]
  obtain ⟨a,as⟩ := U
  simp only [word, List.map_map, l]
  rw [show (retractIdeal I).lbl ∘ (includeIdeal I).lbl = id from funext l, List.map_id_fun]
  rfl

/-- Every diagram between words on local labels comes from a local diagram.
The inverse relabels by the retraction, even when a representative passes
through an interior word carrying other ambient labels. -/
instance includeIdeal_full (I : GroupIdeal A S) [Fintype S] :
    ((includeIdeal I).functor χ τ hτ).Full where
  map_surjective {U V} f := by
    let F := includeIdeal I
    let G := retractIdeal I
    let g := G.mapHom χ τ hτ _ _ f
    refine ⟨castQ (retract_word I U.word) (retract_word I V.word) g, ?_⟩
    apply regularEvaluation_injective I χ τ hτ
    change regularEvaluation I χ τ hτ _ _ (F.mapHom χ τ hτ _ _ (castQ _ _ g)) = _
    rw [F.map_path, eval_cast, show g = G.mapHom χ τ hτ _ _ f from rfl, G.map_path,
      cast_compose, cast_compose]
    rfl

end IdealRelabelling
end TYSemigroups.Diagram
