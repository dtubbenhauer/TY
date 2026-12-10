import TYSemigroups.FusionRules
import Mathlib.Data.Fintype.Sets
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Typed diagrams and the vertex quotient

This is the nonempty-word convention of Definition 5B.6. A trivalent vertex
exists exactly for a summand allowed by (3C.6). We impose the strict planar
composition and tensor laws and the two vertex decompositions (4A.3).
The quotient accepts further parallel linear relations as a parameter; the
specific recouplings (5B.2)–(5B.5) are a separate part of the presentation.
-/

namespace TYSemigroups.Diagram

universe u v w

/-- A nonempty ordered word. The red label is `none`. -/
structure Word (S : Type u) where
  head : Option S
  tail : List (Option S)

namespace Word

variable {S : Type u}

def one (x : Option S) : Word S := ⟨x, []⟩

def append (U V : Word S) : Word S := ⟨U.head, U.tail ++ V.head :: V.tail⟩

theorem append_assoc (U V W : Word S) :
    (U.append V).append W = U.append (V.append W) := by simp [append, List.append_assoc]

end Word

variable {A : Type v} {S : Type u} [Group A] [Semigroup S] [Fintype A] (I : GroupIdeal A S)

/-- The allowed outputs of a binary vertex. -/
noncomputable def outputs (x y : Option S) : Finset (Option S) := by
  classical
  exact (FusionRules.simple I x y).toFinset

/-- Typed syntax before imposing equations. `comp f g` takes `f` first. -/
inductive Raw : Word S → Word S → Type u where
  | id (U : Word S) : Raw U U
  | proj (x y : Option S) (t : outputs I x y) :
      Raw ((Word.one x).append (Word.one y)) (Word.one t.val)
  | incl (x y : Option S) (t : outputs I x y) :
      Raw (Word.one t.val) ((Word.one x).append (Word.one y))
  | comp {U V W : Word S} (f : Raw U V) (g : Raw V W) : Raw U W
  | tensor {U V U' V' : Word S} (f : Raw U V) (g : Raw U' V') :
      Raw (U.append U') (V.append V')

variable {I}

def Raw.cast {U V U' V' : Word S} (hU : U = U') (hV : V = V') (f : Raw I U V) :
    Raw I U' V' := hU ▸ hV ▸ f

variable (k : Type w) [Field k]

/-- Finite formal linear combinations of parallel diagrams. -/
abbrev Linear (U V : Word S) := Raw I U V →₀ k

noncomputable def atom {U V : Word S} (f : Raw I U V) : Linear (I := I) k U V :=
  Finsupp.single f 1

private noncomputable def bilinear {X Y Z : Type*} (f : X → Y → Z) :
    (X →₀ k) →ₗ[k] (Y →₀ k) →ₗ[k] (Z →₀ k) :=
  Finsupp.linearCombination k (fun x =>
    Finsupp.linearCombination k (fun y => Finsupp.single (f x y) 1))

noncomputable def comp {U V W : Word S} :
    Linear (I := I) k U V →ₗ[k] Linear (I := I) k V W →ₗ[k] Linear (I := I) k U W :=
  bilinear k Raw.comp

noncomputable def tensor {U V U' V' : Word S} :
    Linear (I := I) k U V →ₗ[k] Linear (I := I) k U' V' →ₗ[k] Linear (I := I) k (U.append U') (V.append V') :=
  bilinear k Raw.tensor

@[simp] theorem comp_atom {U V W : Word S} (f : Raw I U V) (g : Raw I V W) :
    comp k (atom k f) (atom k g) = atom k (f.comp g) := by simp [comp, bilinear, atom]

@[simp] theorem tensor_atom {U V U' V' : Word S} (f : Raw I U V) (g : Raw I U' V') :
    tensor k (atom k f) (atom k g) = atom k (f.tensor g) := by simp [tensor, bilinear, atom]

variable (I)

/-- Any further local relations, between linear combinations of parallel diagrams. -/
abbrev Relations := ∀ U V : Word S, Linear (I := I) k U V → Linear (I := I) k U V → Prop

variable {I k}

/-- Equations generating the partial presentation. Category and tensor laws
are stated on individual diagrams and extended by bilinearity. -/
inductive Law (R : Relations I k) :
    {U V : Word S} → Linear (I := I) k U V → Linear (I := I) k U V → Prop where
  | extra {U V} {f g} (h : R U V f g) : Law R f g
  | id_comp {U V} (f : Raw I U V) : Law R (atom k ((Raw.id U).comp f)) (atom k f)
  | comp_id {U V} (f : Raw I U V) : Law R (atom k (f.comp (Raw.id V))) (atom k f)
  | comp_assoc {U V W X} (f : Raw I U V) (g : Raw I V W) (h : Raw I W X) :
      Law R (atom k ((f.comp g).comp h)) (atom k (f.comp (g.comp h)))
  | tensor_id (U V : Word S) :
      Law R (atom k ((Raw.id U).tensor (Raw.id V))) (atom k (Raw.id (U.append V)))
  | interchange {U V W U' V' W'} (f : Raw I U V) (g : Raw I V W)
      (f' : Raw I U' V') (g' : Raw I V' W') :
      Law R (atom k ((f.comp g).tensor (f'.comp g'))) (atom k ((f.tensor f').comp (g.tensor g')))
  | tensor_assoc {U V W X Y Z} (f : Raw I U V) (g : Raw I W X) (h : Raw I Y Z) :
      Law R (atom k (((f.tensor g).tensor h).cast (Word.append_assoc _ _ _) (Word.append_assoc _ _ _)))
        (atom k (f.tensor (g.tensor h)))
  | cancel (x y : Option S) (t : outputs I x y) :
      Law R (atom k ((Raw.incl x y t).comp (Raw.proj x y t))) (atom k (Raw.id (Word.one t.val)))
  | orthogonal (x y : Option S) (t u : outputs I x y) (htu : t ≠ u) :
      Law R (atom k ((Raw.incl x y t).comp (Raw.proj x y u))) 0
  | complete (x y : Option S) :
      Law R (∑ t : outputs I x y, atom k ((Raw.proj x y t).comp (Raw.incl x y t)))
        (atom k (Raw.id ((Word.one x).append (Word.one y))))

/-- The generated subspace of relations, closed under all planar contexts. -/
inductive Killed (R : Relations I k) :
    {U V : Word S} → Linear (I := I) k U V → Prop where
  | law {U V} {f g : Linear (I := I) k U V} (h : Law R f g) : Killed R (f - g)
  | zero {U V} : Killed R (0 : Linear (I := I) k U V)
  | add {U V} {f g : Linear (I := I) k U V} (hf : Killed R f) (hg : Killed R g) :
      Killed R (f + g)
  | smul {U V} (a : k) {f : Linear (I := I) k U V} (hf : Killed R f) : Killed R (a • f)
  | post {U V W} {f : Linear (I := I) k U V} (hf : Killed R f) (g : Linear (I := I) k V W) :
      Killed R (comp k f g)
  | pre {U V W} (f : Linear (I := I) k U V) {g : Linear (I := I) k V W} (hg : Killed R g) :
      Killed R (comp k f g)
  | tensorLeft {U V W X} {f : Linear (I := I) k U V} (hf : Killed R f) (g : Linear (I := I) k W X) :
      Killed R (tensor k f g)
  | tensorRight {U V W X} (f : Linear (I := I) k U V) {g : Linear (I := I) k W X} (hg : Killed R g) :
      Killed R (tensor k f g)

variable (R : Relations I k)

def relationSpace (U V : Word S) : Submodule k (Linear (I := I) k U V) where
  carrier := {f | Killed R f}
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' := .smul

/-- Take `R := fun _ _ _ _ => False` for the vertex quotient alone. -/
abbrev Hom (U V : Word S) := Linear (I := I) k U V ⧸ relationSpace R U V

/-- Every defining relation holds after passage to the quotient. -/
theorem law_eq {U V : Word S} {f g : Linear (I := I) k U V} (h : Law R f g) :
    (Submodule.Quotient.mk f : Hom R U V) = Submodule.Quotient.mk g :=
  (Submodule.Quotient.eq _).mpr (Killed.law h)

private noncomputable def descend {X Y Z : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (P : Submodule k X) (Q : Submodule k Y) (T : Submodule k Z) (f : X →ₗ[k] Y →ₗ[k] Z)
    (hx : ∀ x ∈ P, ∀ y, f x y ∈ T) (hy : ∀ x y, y ∈ Q → f x y ∈ T) :
    (X ⧸ P) →ₗ[k] (Y ⧸ Q) →ₗ[k] (Z ⧸ T) := by
  let g (x : X) : (Y ⧸ Q) →ₗ[k] (Z ⧸ T) :=
    Q.liftQ (T.mkQ.comp (f x)) (fun y h => (Submodule.Quotient.mk_eq_zero _).mpr (hy x y h))
  let g' : X →ₗ[k] (Y ⧸ Q) →ₗ[k] (Z ⧸ T) :=
    { toFun := g
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro z
        refine Submodule.Quotient.induction_on Q z (fun y => ?_)
        change T.mkQ (f (a + b) y) = T.mkQ (f a y) + T.mkQ (f b y)
        simp
      map_smul' := by
        intro a b
        apply LinearMap.ext
        intro z
        refine Submodule.Quotient.induction_on Q z (fun y => ?_)
        change T.mkQ (f (a • b) y) = a • T.mkQ (f b y)
        simp }
  apply P.liftQ g'
  intro x h
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on Q z (fun y => ?_)
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hx x h y)

/-- Composition on quotient classes, linear in both variables. -/
noncomputable def compQ {U V W : Word S} :
    Hom R U V →ₗ[k] Hom R V W →ₗ[k] Hom R U W :=
  descend _ _ _ (comp k)
    (fun _ h g => Killed.post h g) (fun f _ h => Killed.pre f h)

/-- Juxtaposition on quotient classes, linear in both variables. -/
noncomputable def tensorQ {U V U' V' : Word S} :
    Hom R U V →ₗ[k] Hom R U' V' →ₗ[k] Hom R (U.append U') (V.append V') :=
  descend _ _ _ (tensor k)
    (fun _ h g => Killed.tensorLeft h g) (fun f _ h => Killed.tensorRight f h)

@[simp] theorem compQ_mk {U V W : Word S} (f : Linear (I := I) k U V)
    (g : Linear (I := I) k V W) :
    compQ R (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (comp k f g) := rfl

@[simp] theorem tensorQ_mk {U V U' V' : Word S} (f : Linear (I := I) k U V)
    (g : Linear (I := I) k U' V') :
    tensorQ R (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (tensor k f g) := rfl

/-- The class of an individual diagram. -/
noncomputable def ofRaw {U V : Word S} (f : Raw I U V) : Hom R U V :=
  (relationSpace R U V).mkQ (atom k f)

@[simp] theorem compQ_ofRaw {U V W : Word S} (f : Raw I U V) (g : Raw I V W) :
    compQ R (ofRaw R f) (ofRaw R g) = ofRaw R (f.comp g) := by
  simp [ofRaw, Submodule.mkQ_apply]

@[simp] theorem tensorQ_ofRaw {U V U' V' : Word S} (f : Raw I U V) (g : Raw I U' V') :
    tensorQ R (ofRaw R f) (ofRaw R g) = ofRaw R (f.tensor g) := by
  simp [ofRaw, Submodule.mkQ_apply]

theorem vertex_cancel (x y : Option S) (t : outputs I x y) :
    compQ R (ofRaw R (Raw.incl x y t)) (ofRaw R (Raw.proj x y t)) =
      ofRaw R (Raw.id (Word.one t.val)) := by
  rw [compQ_ofRaw]
  exact law_eq R (.cancel x y t)

theorem vertex_orthogonal (x y : Option S) (t u : outputs I x y) (htu : t ≠ u) :
    compQ R (ofRaw R (Raw.incl x y t)) (ofRaw R (Raw.proj x y u)) = 0 := by
  rw [compQ_ofRaw]
  exact law_eq R (.orthogonal x y t u htu)

theorem vertex_complete (x y : Option S) :
    (∑ t : outputs I x y, compQ R (ofRaw R (Raw.proj x y t)) (ofRaw R (Raw.incl x y t))) =
      ofRaw R (Raw.id ((Word.one x).append (Word.one y))) := by
  simp only [compQ_ofRaw]
  simp only [ofRaw, ← map_sum]
  exact law_eq R (.complete x y)

end TYSemigroups.Diagram
