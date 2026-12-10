import TYSemigroups.UnitPaths

/-! # Naturality of the unit contractions in the diagram quotient -/

namespace TYSemigroups.Diagram.ErasedWord

open CategoryTheory PathTensor
variable {A M k : Type*} [CommGroup A] [Monoid M] [Fintype A] [Field k]
    (I : GroupIdeal A M) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ^2 = 1)
local notation "D" => globalRelations I χ τ
local notation "E" => regularEvaluation I χ τ hτ

private theorem eval_id (U : Word M) :
    E U U (ofRaw D (Raw.id U)) = identity k (localWord I U) := by
  unfold regularEvaluation
  rw [Interpretation.descend_ofRaw]
  rfl

private theorem eval_comp {U V W : Word M} (f : Diagram.Hom D U V) (g : Diagram.Hom D V W) :
    E U W (compQ D f g) = PathTensor.comp (E U V f) (E V W g) :=
  Interpretation.descend_comp _ _ _ _

private theorem eval_tensor {U V X Y : Word M} (f : Diagram.Hom D U V) (g : Diagram.Hom D X Y) :
    E _ _ (tensorQ D f g) =
      castHom (localWord_append I U X).symm (localWord_append I V Y).symm
        (PathTensor.tensor (E U V f) (E X Y g)) := by
  unfold regularEvaluation
  rw [Interpretation.descend_tensor]
  exact Diagram.castLinear_apply _ _ _

omit [Fintype A] in
private theorem projected_unit : localLabel I (some 1) = some 1 := by
  simp [localLabel, I.retraction_one]

private theorem eval_left_single (x : Option M) :
    E _ _ (leftVertex D x).hom =
      castHom (congrArg (fun a => [a, localLabel I x]) (projected_unit I).symm) rfl
        (reindex fun o q => (addUnitEdge [localLabel I x] o q).symm) := by
  change E _ _ (ofRaw D (Raw.proj (some 1) x _)) = _
  unfold regularEvaluation
  rw [Interpretation.descend_ofRaw]
  change PathTensor.project χ τ (localLabel I (some 1)) (localLabel I x) (localLabel I x) = _
  have transport (a : Option A) (ha : a = some 1) :
      PathTensor.project χ τ a (localLabel I x) (localLabel I x) =
      castHom (congrArg (fun c => [c, localLabel I x]) ha.symm) rfl
        (reindex fun o q => (addUnitEdge [localLabel I x] o q).symm) := by
    subst a
    exact project_global_left χ τ _
  exact transport _ (projected_unit I)

private noncomputable def removeLeft {a : Option A} (h : a = some 1) (w : List (Option A)) :
    PathTensor.Hom k (a :: w) w :=
  castHom (congrArg (· :: w) h.symm) rfl (reindex fun o q => (addUnitEdge w o q).symm)

omit [Fintype A] in
private theorem removeLeft_append {a : Option A} (h : a = some 1) (v w : List (Option A)) :
    PathTensor.tensor (removeLeft (k := k) h v) (identity k w) = removeLeft h (v ++ w) := by
  subst a
  exact removeLeft_tensor v w

private theorem removeLeft_square {a : Option A} (h : a = some 1) {u v : List (Option A)}
    (f : PathTensor.Hom k u v) :
    PathTensor.comp (PathTensor.tensor (identity k [a]) f) (removeLeft h v) =
      PathTensor.comp (removeLeft h u) f := by
  subst a
  exact removeLeft_natural f

private theorem eval_leftContract (U : Word M) :
    E _ _ (leftContract D U).hom = removeLeft (projected_unit I) (localWord I U) := by
  cases U with
  | mk x xs =>
    cases xs with
    | nil => exact eval_left_single I χ hτ x
    | cons y ys =>
      change E _ _ (tensorQ D (leftVertex D x).hom (ofRaw D (Raw.id ⟨y,ys⟩))) = _
      rw [eval_tensor I χ hτ, eval_left_single I χ hτ, eval_id I χ hτ]
      exact removeLeft_append (projected_unit I) [localLabel I x] (localWord I ⟨y,ys⟩)

variable [Fintype M]

include hτ in
/-- Naturality of the trivalent contraction of a global unit for every
presented morphism, including arbitrary linear combinations of diagrams. -/
theorem leftContract_natural {U V : Word M} (f : Diagram.Hom D U V) :
    compQ D (tensorQ D (ofRaw D (Raw.id (.one (some 1)))) f) (leftContract D V).hom =
      compQ D (leftContract D U).hom f := by
  apply regularEvaluation_injective I χ τ hτ
  rw [eval_comp I χ hτ, eval_comp I χ hτ, eval_tensor I χ hτ, eval_id I χ hτ,
    eval_leftContract I χ hτ, eval_leftContract I χ hτ]
  exact removeLeft_square (projected_unit I) _

include hτ in
/-- Juxtaposing with the empty identity on the left is exactly the given
morphism in the normalized category. -/
theorem empty_tensor {U V : ErasedWord M} (f : Hom D U V) :
    tensorHom D (U := []) (V := []) (X := U) (Y := V) (ofRaw D (Raw.id (rep []))) f = f := by
  unfold tensorHom
  change (leftContract D _).inv ≫ _ ≫ (leftContract D _).hom = _
  have hn := leftContract_natural I χ hτ f
  change _ ≫ _ = (leftContract D _).hom ≫ _ at hn
  exact (congrArg (fun v => (leftContract D _).inv ≫ v) hn).trans (by simp)

private noncomputable def removeRight {a : Option A} (ha : a = some 1) (w : List (Option A)) :
    PathTensor.Hom k (w ++ [a]) w :=
  castHom (congrArg (fun c => w ++ [c]) ha.symm) rfl (reindex fun o q => (addRightUnit w o q).symm)

omit [Fintype M] [Fintype A] in
private theorem right_cons {a : Option A} (ha : a = some 1) (x : Option A) (w : List (Option A)) :
    PathTensor.tensor (identity k [x]) (removeRight ha w) = removeRight ha (x :: w) := by
  subst a
  exact removeRight_cons x w

omit [Fintype M] in
private theorem right_square {a : Option A} (ha : a = some 1) {u v : List (Option A)}
    (f : PathTensor.Hom k u v) :
    PathTensor.comp (PathTensor.tensor f (identity k [a])) (removeRight ha v) =
      PathTensor.comp (removeRight ha u) f := by
  subst a
  exact removeRight_natural f

private theorem cast_comp {a b c d : List (Option A)} (h : a = b)
    (f : PathTensor.Hom k a d) (g : PathTensor.Hom k d c) :
    PathTensor.comp (castHom h rfl f) g = castHom h rfl (PathTensor.comp f g) := by cases h; rfl

private theorem cast_comp₃ {a b c a' b' c' : List (Option A)} (ha : a = a') (hb : b = b') (hc : c = c')
    (f : PathTensor.Hom k a b) (g : PathTensor.Hom k b c) :
    PathTensor.comp (castHom ha hb f) (castHom hb hc g) =
      castHom ha hc (PathTensor.comp f g) := by cases ha; cases hb; cases hc; rfl

omit [Fintype A] [Field k] in
private theorem cast_trans {a b c d e f : List (Option A)} (h : a=b) (j:c=d) (h' : b=e) (j':d=f)
    (v : PathTensor.Hom k a c) : castHom h' j' (castHom h j v) = castHom (h.trans h') (j.trans j') v := by
  cases h; cases j; cases h'; cases j'; rfl

omit [Fintype A] in
private theorem tensor_cast {a b c d c' d' : List (Option A)} (hc:c=c') (hd:d=d')
    (f : PathTensor.Hom k a b) (g : PathTensor.Hom k c d) :
    PathTensor.tensor f (castHom hc hd g) = castHom (congrArg (a ++ ·) hc) (congrArg (b ++ ·) hd)
      (PathTensor.tensor f g) := by cases hc; cases hd; rfl

omit [Fintype M] in
private theorem eval_right_single (x : Option M) :
    E _ _ (rightVertex D x).hom =
      removeRight (projected_unit I) [localLabel I x] := by
  change E _ _ (ofRaw D (Raw.proj x (some 1) _)) = _
  unfold regularEvaluation
  rw [Interpretation.descend_ofRaw]
  change PathTensor.project χ τ (localLabel I x) (localLabel I (some 1)) (localLabel I x) = _
  have transport (a : Option A) (ha : a = some 1) :
      PathTensor.project χ τ (localLabel I x) a (localLabel I x) = removeRight ha [localLabel I x] := by
    subst a
    exact project_global_right χ τ _
  exact transport _ (projected_unit I)

omit [Fintype M] in
private theorem eval_rightContract (U : Word M) :
    E _ _ (rightContract D U).hom =
      castHom (localWord_append I U (.one (some 1))).symm rfl
        (removeRight (projected_unit I) (localWord I U)) := by
  rcases U with ⟨x,xs⟩
  induction xs generalizing x with
  | nil => rw [rightContract]; exact eval_right_single I χ hτ x
  | cons y ys ih =>
    rw [rightContract]
    change E _ _ (tensorQ D (ofRaw D (Raw.id (.one x))) (rightContract D ⟨y,ys⟩).hom) = _
    rw [eval_tensor I χ hτ, eval_id I χ hτ, ih, tensor_cast, cast_trans]
    exact congrArg (castHom (localWord_append I (⟨x,y::ys⟩ : Word M) (.one (some 1))).symm rfl)
      (right_cons (k := k) (projected_unit I) (localLabel I x) (localWord I ⟨y,ys⟩))

include hτ in
/-- Naturality of right endpoint contraction for all positive words. -/
theorem rightContract_natural {U V : Word M} (f : Diagram.Hom D U V) :
    compQ D (tensorQ D f (ofRaw D (Raw.id (.one (some 1))))) (rightContract D V).hom =
      compQ D (rightContract D U).hom f := by
  apply regularEvaluation_injective I χ τ hτ
  rw [eval_comp I χ hτ, eval_comp I χ hτ, eval_tensor I χ hτ, eval_id I χ hτ,
    eval_rightContract I χ hτ, eval_rightContract I χ hτ, cast_comp₃, cast_comp]
  exact congrArg (castHom (localWord_append I U (.one (some 1))).symm rfl) (right_square (projected_unit I) _)

omit [Fintype M] in
private theorem eval_cast {U U' V V' : Word M} (hu : U = U') (hv : V = V') (f : Diagram.Hom D U V) :
    E _ _ (castQ hu hv f) = castHom (congrArg (localWord I) hu) (congrArg (localWord I) hv) (E _ _ f) := by
  cases hu; cases hv; rfl

omit [Fintype A] in
private theorem tensor_castL {a b c d a' b' : List (Option A)} (ha:a=a') (hb:b=b')
    (f : PathTensor.Hom k a b) (g : PathTensor.Hom k c d) :
    PathTensor.tensor (castHom ha hb f) g = castHom (congrArg (· ++ c) ha) (congrArg (· ++ d) hb)
      (PathTensor.tensor f g) := by cases ha; cases hb; rfl

omit [Fintype A] in
private theorem middle_square {a : Option A} (ha : a = some 1) (u v : List (Option A)) :
    castHom (List.append_assoc u [a] v) rfl
      (PathTensor.tensor (removeRight (k := k) ha u) (identity k v)) =
      PathTensor.tensor (identity k u) (removeLeft ha v) := by
  subst a; exact remove_middle u v

include hτ in
/-- The triangle identifies the two ways of fusing away an interior unit in
arbitrary positive words. Both sides are morphisms of the presented quotient. -/
theorem contract_triangle (U V : Word M) :
    castQ (Word.append_assoc U (.one (some 1)) V) rfl
      (tensorQ D (rightContract D U).hom (ofRaw D (Raw.id V))) =
      tensorQ D (ofRaw D (Raw.id U)) (leftContract D V).hom := by
  apply regularEvaluation_injective I χ τ hτ
  rw [eval_cast I χ hτ, eval_tensor I χ hτ, eval_tensor I χ hτ, eval_id I χ hτ, eval_id I χ hτ,
    eval_leftContract I χ hτ, eval_rightContract I χ hτ, tensor_castL, cast_trans, cast_trans]
  have h := middle_square (k := k) (projected_unit I) (localWord I U) (localWord I V)
  have H := congrArg (castHom (localWord_append I U ((Word.one (some 1)).append V)).symm
    (localWord_append I U V).symm) h
  rw [cast_trans] at H
  exact H

end TYSemigroups.Diagram.ErasedWord
