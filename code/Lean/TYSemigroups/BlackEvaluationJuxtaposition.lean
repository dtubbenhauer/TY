import TYSemigroups.BlackEvaluationJoin

/-! # Juxtaposition of raw black diagrams
First perform the left-hand walk with the other boundary fixed. Then perform
the right-hand walk beneath the entire output prefix. Its accumulated weight
accounts for the inverse tensorator at the source and the tensorator at the target. -/
namespace TYSemigroups.BlackPresentation
variable {S : Type*} [Semigroup S]

def Merge.onLeft (w : Word S) : {u v : Word S} → Merge u v → Merge (u.join w) (v.join w)
  | _, _, .first a b t => .first a b (t ++ w.head :: w.tail)
  | _, _, .under a m => .under a (onLeft w m)

def Edge.onLeft (w : Word S) {u v : Word S} : Edge u v → Edge (u.join w) (v.join w)
  | .down m => .down (m.onLeft w)
  | .up m => .up (m.onLeft w)

def Walk.onLeft (w : Word S) : {u v : Word S} → Walk u v → Walk (u.join w) (v.join w)
  | _, _, .nil _ => .nil _
  | _, _, .cons e f => .cons (e.onLeft w) (onLeft w f)

def prepend : List S → Word S → Word S
  | [], v => v
  | a::xs, v => (prepend xs v).pre a

def Walk.prependList {u v : Word S} (f : Walk u v) : (ls : List S) → Walk (prepend ls u) (prepend ls v)
  | [] => f
  | a::xs => (prependList f xs).pre a

omit [Semigroup S] in
theorem prepend_tail (xs : List S) (v : Word S) :
    (prepend xs v).head :: (prepend xs v).tail = xs ++ v.head :: v.tail := by
  induction xs with
  | nil => rfl
  | cons a l ih => change a :: _ = a :: _; exact congrArg (List.cons a) ih

omit [Semigroup S] in
theorem prepend_letters (u v : Word S) : prepend (u.head :: u.tail) v = u.join v := by
  change (⟨u.head,_⟩ : Word S) = ⟨u.head,_⟩
  rw [prepend_tail]

def Walk.castBoundary {a b c d : Word S} (h : a=c) (j : b=d) (f : Walk a b) : Walk c d :=
  h ▸ j ▸ f

def Walk.onRight (w : Word S) {u v : Word S} (f : Walk u v) : Walk (w.join u) (w.join v) :=
  (f.prependList (w.head::w.tail)).castBoundary (prepend_letters w u) (prepend_letters w v)

/-- Literal horizontal juxtaposition in its left-then-right stacking order. -/
def Walk.juxtapose {u v a b : Word S} (f : Walk u v) (g : Walk a b) : Walk (u.join a) (v.join b) :=
  (f.onLeft a).append (g.onRight v)

namespace Weighted
variable {H : Type*} [CommGroup H] (ω : S → S → S → H)

private theorem onLeft_merge (x : Option S) (w : Word S) {u v : Word S} (m : Merge u v) :
    mergeWeight ω (m.onLeft w) x = mergeWeight ω m x := by
  induction m generalizing x with
  | first => rfl
  | under a m ih => exact ih _

theorem onLeft_weight (x : Option S) (w : Word S) {u v : Word S} (f : Walk u v) :
    weight ω x (f.onLeft w) = weight ω x f := by
  induction f with
  | nil => rfl
  | cons e f ih => cases e <;> simp [Walk.onLeft,Edge.onLeft,weight,edgeWeight,onLeft_merge,ih]

private theorem cast_weight (x : Option S) {a b c d : Word S} (h : a=c) (j : b=d) (f : Walk a b) :
    weight ω x (f.castBoundary h j) = weight ω x f := by subst c; subst d; rfl

private theorem prepend_weight (x : S) (ls : List S) {u v : Word S} (f : Walk u v) :
    weight ω (some x) (f.prependList ls) = weight ω (some (ls.foldl (·*·) x)) f := by
  induction ls generalizing x with
  | nil => rfl
  | cons a l ih => simp [Walk.prependList,pre_weight,advance,ih]

theorem onRight_weight (w : Word S) {u v : Word S} (f : Walk u v) :
    weight ω none (f.onRight w) = weight ω (some w.prod) f := by
  simp [Walk.onRight,cast_weight,Walk.prependList,pre_weight,advance,prepend_weight,Word.prod]

theorem juxtapose_weight (hω : BlackCocycle.IsCocycle ω) {u v a b : Word S} (f : Walk u v) (g : Walk a b) :
    weight ω none (f.juxtapose g) =
      (weight ω none f * weight ω none g) * (join ω u.prod a / join ω v.prod b) := by
  rw [Walk.juxtapose,append_weight,onLeft_weight,onRight_weight,f.prod_eq]
  have h := walk_change ω hω g (some v.prod)
  change weight ω (some v.prod) g * join ω v.prod b = weight ω none g * join ω v.prod a at h
  apply Additive.ofMul.injective
  have h' := congrArg Additive.ofMul h
  simp only [ofMul_mul,ofMul_div] at h' ⊢
  linear_combination (norm := abel) h'
end Weighted
end TYSemigroups.BlackPresentation
