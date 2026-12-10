import TYSemigroups.PentagonComponents
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Right-comb paths with a spectator

An edge with colour `a` from `o` to `x` records that `o` occurs in `a*x`.
Cutting a path between two consecutive subwords remembers their shared
vertex. Juxtaposition acts independently on the two pieces at that vertex.
-/

namespace TYSemigroups.PathTensor

open VertexGauge.RawCoefficients

universe u
variable {A : Type u} [Group A]

/-- A path reading a boundary word from the outside towards its right spectator. -/
def Path : List (Option A) → Option A → Option A → Type u
  | [], o, q => ULift.{u} (PLift (o = q))
  | a :: w, o, q => Σ x : Option A, PLift (admissible a x o) × Path w x q

noncomputable instance pathFintype [Fintype A] :
    (w : List (Option A)) → (o q : Option A) → Fintype (Path w o q)
  | [], o, q => by classical exact inferInstanceAs (Fintype (ULift.{u} (PLift (o = q))))
  | a :: w, o, q => by
    classical
    letI (x : Option A) := pathFintype w x q
    exact inferInstanceAs (Fintype (Σ x : Option A, PLift (admissible a x o) × Path w x q))

def join : {u v : List (Option A)} → {o b q : Option A} →
    Path u o b → Path v b q → Path (u ++ v) o q
  | [], _, _, _, _, ⟨⟨rfl⟩⟩, y => y
  | _ :: _, _, _, _, _, ⟨x, e, p⟩, y => ⟨x, e, join p y⟩

def split (u v : List (Option A)) (o q : Option A) :
    Path (u ++ v) o q → Σ b : Option A, Path u o b × Path v b q :=
  match u with
  | [] => fun p => ⟨o, ⟨⟨rfl⟩⟩, p⟩
  | _ :: u => fun ⟨x, e, z⟩ =>
    let ⟨b, p, r⟩ := split u v x q z
    ⟨b, ⟨x, e, p⟩, r⟩

@[simp] theorem split_join {u v : List (Option A)} {o b q : Option A}
    (p : Path u o b) (r : Path v b q) :
    split u v o q (join p r) = ⟨b, p, r⟩ := by
  induction u generalizing o with
  | nil => obtain ⟨⟨rfl⟩⟩ := p; rfl
  | cons a u ih =>
    obtain ⟨x, e, p⟩ := p
    dsimp only [split, join]
    exact congrArg (fun y : Σ d, Path u x d × Path v d q =>
      (⟨y.1, ⟨x, e, y.2.1⟩, y.2.2⟩ : Σ d, Path (a :: u) o d × Path v d q)) (ih p)

@[simp] theorem join_split {u v : List (Option A)} {o q : Option A} (p : Path (u ++ v) o q) :
    join (split u v o q p).2.1 (split u v o q p).2.2 = p := by
  induction u generalizing o with
  | nil => rfl
  | cons a u ih =>
    obtain ⟨x, e, p⟩ := p
    simp [join, split, ih]

/-- Separate the two subword paths, keeping the common boundary label. -/
def cut (u v : List (Option A)) (o q : Option A) :
    Path (u ++ v) o q ≃ Σ b : Option A, Path u o b × Path v b q where
  toFun := split u v o q
  invFun z := join z.2.1 z.2.2
  left_inv := join_split
  right_inv z := split_join z.2.1 z.2.2

/-- Target paths are rows, source paths are columns. Both endpoints are fixed. -/
abbrev Hom (k : Type*) (u v : List (Option A)) :=
  ∀ o q : Option A, Matrix (Path v o q) (Path u o q) k

variable {k : Type*} [Field k] [Fintype A]
variable {u v w u' v' w' : List (Option A)}

noncomputable def identity (k : Type*) [Field k] (u : List (Option A)) : Hom k u u := by
  classical exact fun _ _ => 1

noncomputable def comp (f : Hom k u v) (g : Hom k v w) : Hom k u w :=
  fun o q => g o q * f o q

private noncomputable def splitEntry (f : Hom k u v) (g : Hom k u' v') (o q : Option A)
    (t : Σ b, Path v o b × Path v' b q) (s : Σ b, Path u o b × Path u' b q) : k := by
  classical
  exact if h : t.1 = s.1 then f o s.1 (h ▸ t.2.1) s.2.1 * g s.1 q (h ▸ t.2.2) s.2.2 else 0

noncomputable def tensor (f : Hom k u v) (g : Hom k u' v') : Hom k (u ++ u') (v ++ v') :=
  fun o q t s => splitEntry f g o q (split v v' o q t) (split u u' o q s)

omit [Fintype A] in
@[simp] theorem tensor_join (f : Hom k u v) (g : Hom k u' v') {o b q : Option A}
    (p : Path v o b) (r : Path v' b q) (p' : Path u o b) (r' : Path u' b q) :
    tensor f g o q (join p r) (join p' r') = f o b p p' * g b q r r' := by
  simp only [tensor, split_join]
  simp [splitEntry]

omit [Fintype A] in
@[simp] theorem tensor_join_ne (f : Hom k u v) (g : Hom k u' v') {o b c q : Option A}
    (h : b ≠ c) (p : Path v o b) (r : Path v' b q) (p' : Path u o c) (r' : Path u' c q) :
    tensor f g o q (join p r) (join p' r') = 0 := by
  simp only [tensor, split_join]
  simp [splitEntry, h]

@[simp] theorem comp_id (f : Hom k u v) : comp f (identity k v) = f := by
  funext o q
  classical exact Matrix.one_mul _

@[simp] theorem id_comp (f : Hom k u v) : comp (identity k u) f = f := by
  funext o q
  classical exact Matrix.mul_one _

theorem comp_assoc {x : List (Option A)} (f : Hom k u v) (g : Hom k v w) (h : Hom k w x) :
    comp (comp f g) h = comp f (comp g h) := by
  funext o q
  exact (Matrix.mul_assoc _ _ _).symm

omit [Fintype A] in
private theorem join_eq_iff {u v : List (Option A)} {o b q : Option A}
    (p p' : Path u o b) (r r' : Path v b q) :
    join p r = join p' r' ↔ p = p' ∧ r = r' := by
  constructor
  · intro h
    have hh := congrArg (split u v o q) h
    simpa only [split_join, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq] using hh
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype A] in
private theorem join_ne {u v : List (Option A)} {o b c q : Option A} (h : b ≠ c)
    (p : Path u o b) (p' : Path u o c) (r : Path v b q) (r' : Path v c q) :
    join p r ≠ join p' r' := fun e => h (by simpa using congrArg (fun z => (split u v o q z).1) e)

omit [Fintype A] in
@[simp] theorem tensor_id (k : Type*) [Field k] (u v : List (Option A)) :
    tensor (identity k u) (identity k v) = identity k (u ++ v) := by
  classical
  funext o q t s
  obtain ⟨⟨b, p, r⟩, rfl⟩ := (cut u v o q).symm.surjective t
  obtain ⟨⟨c, p', r'⟩, rfl⟩ := (cut u v o q).symm.surjective s
  change tensor _ _ o q (join p r) (join p' r') = _
  by_cases h : b = c
  · subst c
    rw [tensor_join]
    change (if p = p' then (1 : k) else 0) * (if r = r' then 1 else 0) =
      if join p r = join p' r' then 1 else 0
    rw [join_eq_iff]
    by_cases hp : p = p' <;> by_cases hr : r = r' <;> simp [hp, hr]
  · rw [tensor_join_ne _ _ h]
    change 0 = if join p r = join p' r' then 1 else 0
    simp [join_ne h]

private theorem sum_paths {l r : List (Option A)} {o q : Option A}
    (F : Path (l ++ r) o q → k) :
    ∑ z, F z = ∑ b, ∑ p : Path l o b, ∑ r' : Path r b q, F (join p r') := by
  classical
  rw [← (cut l r o q).symm.sum_comp F, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]
  rfl

theorem interchange (f : Hom k u v) (g : Hom k v w) (f' : Hom k u' v') (g' : Hom k v' w') :
    tensor (comp f g) (comp f' g') = comp (tensor f f') (tensor g g') := by
  classical
  funext o q t s
  obtain ⟨⟨b, p, r⟩, rfl⟩ := (cut w w' o q).symm.surjective t
  obtain ⟨⟨c, p', r'⟩, rfl⟩ := (cut u u' o q).symm.surjective s
  change tensor _ _ o q (join p r) (join p' r') =
    (tensor g g' o q * tensor f f' o q) (join p r) (join p' r')
  rw [Matrix.mul_apply, sum_paths]
  by_cases h : b = c
  · subst c
    rw [tensor_join, Finset.sum_eq_single b]
    · simp only [tensor_join, comp, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ac_rfl
    · intro d _ hd
      simp [tensor_join_ne _ _ hd.symm]
    · simp
  · rw [tensor_join_ne _ _ h]
    symm
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : b = d
    · subst d
      simp [tensor_join_ne _ _ h]
    · simp [tensor_join_ne _ _ hd]

/-- Bilinear vertical composition of path matrices. -/
noncomputable def stack : Hom k u v →ₗ[k] Hom k v w →ₗ[k] Hom k u w :=
  LinearMap.mk₂ k comp
    (fun f g h => by funext o q; exact Matrix.mul_add _ _ _)
    (fun a f h => by funext o q; exact Matrix.mul_smul (h o q) a (f o q))
    (fun f g h => by funext o q; exact Matrix.add_mul _ _ _)
    (fun a f h => by funext o q; exact Matrix.smul_mul a (h o q) (f o q))

omit [Fintype A] [Field k] in
private theorem tensor_ext {f g : Hom k (u ++ u') (v ++ v')}
    (h : ∀ (o q b c : Option A) (p : Path v o b) (r : Path v' b q)
      (p' : Path u o c) (r' : Path u' c q),
      f o q (join p r) (join p' r') = g o q (join p r) (join p' r')) : f = g := by
  funext o q t s
  obtain ⟨⟨b, p, r⟩, rfl⟩ := (cut v v' o q).symm.surjective t
  obtain ⟨⟨c, p', r'⟩, rfl⟩ := (cut u u' o q).symm.surjective s
  exact h _ _ _ _ _ _ _ _

/-- Bilinear juxtaposition on concatenated boundary words. -/
noncomputable def juxtapose : Hom k u v →ₗ[k] Hom k u' v' →ₗ[k] Hom k (u ++ u') (v ++ v') := by
  apply LinearMap.mk₂ k tensor
  all_goals
    intros
    apply tensor_ext
    intro o q b c p r p' r'
    by_cases h : b = c
    · subst c
      simp [tensor_join, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        add_mul, mul_add, mul_left_comm, mul_assoc]
    · simp [tensor_join_ne _ _ h, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply]

def castPath {l r : List (Option A)} (e : l = r) {o q : Option A} (p : Path l o q) : Path r o q :=
  e ▸ p

def castHom {u₁ u₂ v₁ v₂ : List (Option A)} (es : u₁ = u₂) (et : v₁ = v₂)
    (f : Hom k u₁ v₁) : Hom k u₂ v₂ := es ▸ et ▸ f

omit [Fintype A] [Field k] in
theorem castHom_apply {u₁ u₂ v₁ v₂ : List (Option A)} (es : u₁ = u₂) (et : v₁ = v₂)
    (f : Hom k u₁ v₁) (o q) (t : Path v₁ o q) (s : Path u₁ o q) :
    castHom es et f o q (castPath et t) (castPath es s) = f o q t s := by cases es; cases et; rfl

omit [Fintype A] in
private theorem castPath_cons {a : Option A} {l r : List (Option A)} (e : l = r)
    {o q b : Option A} (h : PLift (admissible a b o)) (p : Path l b q) :
    castPath (congrArg (List.cons a) e) (⟨b, h, p⟩ : Path (a :: l) o q) =
      (⟨b, h, castPath e p⟩ : Path (a :: r) o q) := by cases e; rfl

omit [Fintype A] in
theorem join_assoc {l m n : List (Option A)} {o b c q : Option A}
    (p : Path l o b) (r : Path m b c) (s : Path n c q) :
    castPath (List.append_assoc l m n) (join (join p r) s) = join p (join r s) := by
  induction l generalizing o with
  | nil => obtain ⟨⟨rfl⟩⟩ := p; rfl
  | cons a l ih =>
    obtain ⟨d,h,p⟩ := p
    exact (castPath_cons (List.append_assoc l m n) h (join (join p r) s)).trans
      (congrArg (fun z : Path (l ++ (m ++ n)) d q => (⟨d,h,z⟩ : Path (a :: (l ++ (m ++ n))) o q)) (ih p))

omit [Fintype A] in
theorem tensor_assoc {l m : List (Option A)} (f : Hom k u v) (g : Hom k u' v') (h : Hom k l m) :
    castHom (List.append_assoc u u' l) (List.append_assoc v v' m) (tensor (tensor f g) h) =
      tensor f (tensor g h) := by
  apply tensor_ext
  intro o q b c p rr p' ss
  obtain ⟨⟨d,r,t⟩,rfl⟩ := (cut v' m b q).symm.surjective rr
  obtain ⟨⟨e,s,t'⟩,rfl⟩ := (cut u' l c q).symm.surjective ss
  change castHom _ _ _ o q (join p (join r t)) (join p' (join s t')) =
    tensor f (tensor g h) o q (join p (join r t)) (join p' (join s t'))
  conv_lhs => rw [← join_assoc, ← join_assoc, castHom_apply]
  by_cases h₁ : b = c <;> by_cases h₂ : d = e
  · subst c; subst e; simp [mul_assoc]
  · subst c; simp [tensor_join_ne _ _ h₂]
  · subst e; simp [tensor_join_ne _ _ h₁]
  · simp [tensor_join_ne _ _ h₁, tensor_join_ne _ _ h₂]

end TYSemigroups.PathTensor
