import TYSemigroups.BlackCocycle
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.CategoryTheory.Linear.Basic

/-! # Nonempty black words and the contextual merge/split groupoid

Objects are words without an empty boundary. A generating merge may be
placed after any prefix. Independent merges commute and adjacent merges
satisfy the three-letter overlap, in arbitrary right and left contexts.
The quotient below uses coordinates rescaled along the left comb. -/
namespace TYSemigroups.BlackPresentation
universe u
variable {S : Type u} [Semigroup S]

/-- A nonempty word. The first element is retained separately. -/
structure Word (S : Type u) where
  head : S
  tail : List S
  deriving DecidableEq

def Word.pre (a : S) (w : Word S) : Word S := ⟨a,w.head::w.tail⟩
def Word.one (a : S) : Word S := ⟨a,[]⟩
def Word.prod (w : Word S) : S := w.tail.foldl (· * ·) w.head
def Word.join (u v : Word S) : Word S := ⟨u.head,u.tail ++ v.head::v.tail⟩

/-- A multiplication at any site. The right context is already arbitrary. -/
inductive Merge : Word S → Word S → Type u where
  | first (a b : S) (z : List S) : Merge ⟨a,b::z⟩ ⟨a*b,z⟩
  | under {U V : Word S} (a : S) (h : Merge U V) : Merge (U.pre a) (V.pre a)

inductive Edge : Word S → Word S → Type u where
  | down {U V} (h : Merge U V) : Edge U V
  | up {U V} (h : Merge U V) : Edge V U

inductive Walk : Word S → Word S → Type u where
  | nil (U) : Walk U U
  | cons {U V W} (e : Edge U V) (p : Walk V W) : Walk U W

namespace Walk
def atom {U V : Word S} (e : Edge U V) : Walk U V := cons e (nil _)
def append {U V W : Word S} (p : Walk U V) (q : Walk V W) : Walk U W :=
  match p with
  | nil _ => q
  | cons e t => cons e (t.append q)
@[simp] theorem append_nil {U V : Word S} (p : Walk U V) : p.append (.nil _) = p := by
  induction p with | nil => rfl | cons _ _ ih => simp [append,ih]
@[simp] theorem append_assoc {U V W X : Word S} (p : Walk U V) (q : Walk V W) (r : Walk W X) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with | nil => rfl | cons _ _ ih => simp [append,ih]
def prefixEdge {U V : Word S} (a : S) : Edge U V → Edge (U.pre a) (V.pre a)
  | .up h => .up (.under a h)
  | .down h => .down (.under a h)
def pre {U V : Word S} (a : S) : Walk U V → Walk (U.pre a) (V.pre a)
  | nil _ => nil _
  | cons e p => cons (prefixEdge a e) (p.pre a)
def transport {U V : Word S} (h : U = V) : Walk U V := h ▸ nil U
end Walk

def leftAssoc (a b c : S) (z : List S) : (⟨(a*b)*c,z⟩ : Word S) = ⟨a*(b*c),z⟩ := by rw [mul_assoc]

def merge {U V : Word S} (m : Merge U V) : Walk U V := Walk.atom (.down m)
def split {U V : Word S} (m : Merge U V) : Walk V U := Walk.atom (.up m)

inductive Local : {U V : Word S} → Walk U V → Walk U V → Prop where
  | cancel {U V : Word S} (m : Merge U V) : Local ((merge m).append (split m)) (.nil _)
  | cancel' {U V : Word S} (m : Merge U V) : Local ((split m).append (merge m)) (.nil _)
  | overlap (a b c : S) (z : List S) : Local
      (((merge (.first a b (c::z))).append (merge (.first (a*b) c z))).append (Walk.transport (leftAssoc a b c z)))
      ((merge (.under a (.first b c z))).append (merge (.first a (b*c) z)))
  | disjoint {U V : Word S} (a b : S) (m : Merge U V) : Local
      ((merge (.first a b (U.head::U.tail))).append (merge (.under (a*b) m)))
      ((merge (.under a (.under b m))).append (merge (.first a b (V.head::V.tail))))
  | pre {U V : Word S} {p q : Walk U V} (a : S) (h : Local p q) : Local (p.pre a) (q.pre a)

inductive Related : {U V : Word S} → Walk U V → Walk U V → Prop where
  | localMove {U V : Word S} {p q : Walk U V} (h : Local p q) : Related p q
  | refl {U V : Word S} (p : Walk U V) : Related p p
  | symm {U V : Word S} {p q : Walk U V} (h : Related p q) : Related q p
  | trans {U V : Word S} {p q r : Walk U V} (h : Related p q) (j : Related q r) : Related p r
  | comp {U V W : Word S} {p p' : Walk U V} {q q' : Walk V W} (h : Related p p') (j : Related q q') :
      Related (p.append q) (p'.append q')

def setoid (U V : Word S) : Setoid (Walk U V) := ⟨Related, ⟨.refl,.symm,.trans⟩⟩
def Route (U V : Word S) := Quotient (setoid U V)

namespace Route
def ofWalk {U V : Word S} (p : Walk U V) : Route U V := Quotient.mk _ p
def comp {U V W : Word S} (p : Route U V) (q : Route V W) : Route U W :=
  Quotient.liftOn₂ p q (fun x y => ofWalk (x.append y)) (fun _ _ _ _ h j => Quotient.sound (.comp h j : Related _ _))
end Route

open CategoryTheory
instance : Category (Word S) where
  Hom := Route
  id U := Route.ofWalk (.nil U)
  comp := Route.comp
  id_comp p := Quotient.inductionOn p (fun _ => rfl)
  comp_id p := Quotient.inductionOn p (fun p => congrArg Route.ofWalk (Walk.append_nil p))
  assoc p q r := Quotient.inductionOn₃ p q r (fun x y z => congrArg Route.ofWalk (Walk.append_assoc x y z))

theorem ofWalk_append {U V W : Word S} (p : Walk U V) (q : Walk V W) :
    Route.ofWalk (p.append q) = @CategoryStruct.comp (Word S) _ U V W (Route.ofWalk p) (Route.ofWalk q) := rfl

theorem ofWalk_transport {U V : Word S} (h : U = V) : Route.ofWalk (Walk.transport h) = eqToHom h := by
  subst V; rfl

def Merge.iso {U V : Word S} (m : Merge U V) : U ≅ V where
  hom := Route.ofWalk (merge m)
  inv := Route.ofWalk (split m)
  hom_inv_id := Quotient.sound (.localMove (.cancel m) : Related _ _)
  inv_hom_id := Quotient.sound (.localMove (.cancel' m) : Related _ _)

end TYSemigroups.BlackPresentation
