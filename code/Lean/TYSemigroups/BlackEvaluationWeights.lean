import TYSemigroups.BlackPresentation
/-! # Evaluating black multiplication vertices in left-comb coordinates
The running product is optional so that a placement at the first site does
not require a unit in the semigroup. With a nonempty prefix of product x,
merging a,b has coefficient ω(x,a,b). -/
namespace TYSemigroups.BlackPresentation.Weighted
variable {S H : Type*} [Semigroup S] [CommGroup H]
variable (ω : S → S → S → H)
def advance : Option S → S → S
  | none, a => a
  | some p, a => p*a
def atSite : Option S → S → S → H
  | none, _, _ => 1
  | some p, a, b => ω p a b

theorem site_assoc (h : BlackCocycle.IsCocycle ω) (x : Option S) (a b c : S) :
    ω a b c * atSite ω x (a*b) c * atSite ω x a b =
      atSite ω (some (advance x a)) b c * atSite ω x a (b*c) := by
  cases x with
  | none => simp [advance, atSite]
  | some p => exact h p a b c

def mergeWeight : {U V : Word S} → Merge U V → Option S → H
  | _, _, .first a b _, x => atSite ω x a b
  | _, _, .under a m, x => mergeWeight m (some (advance x a))

def edgeWeight {U V : Word S} (x : Option S) : Edge U V → H
  | .down m => mergeWeight ω m x
  | .up m => (mergeWeight ω m x)⁻¹

def weight (x : Option S) : {U V : Word S} → Walk U V → H
  | _, _, .nil _ => 1
  | _, _, .cons e p => edgeWeight ω x e * weight x p

@[simp] theorem append_weight (x : Option S) {U V W : Word S} (f : Walk U V) (g : Walk V W) :
    weight ω x (f.append g) = weight ω x f * weight ω x g := by
  induction f with | nil => simp [Walk.append, weight] | cons e p ih => simp [Walk.append,weight,ih,mul_assoc]

@[simp] theorem transport_weight (x : Option S) {U V : Word S} (h : U = V) :
    weight ω x (Walk.transport h) = 1 := by subst V; rfl

@[simp] theorem merge_weight (x : Option S) {U V : Word S} (m : Merge U V) :
    weight ω x (merge m) = mergeWeight ω m x := by simp [merge,Walk.atom,weight,edgeWeight]
@[simp] theorem split_weight (x : Option S) {U V : Word S} (m : Merge U V) :
    weight ω x (split m) = (mergeWeight ω m x)⁻¹ := by simp [split,Walk.atom,weight,edgeWeight]

@[simp] theorem pre_weight (x : Option S) (a : S) {U V : Word S} (f : Walk U V) :
    weight ω x (f.pre a) = weight ω (some (advance x a)) f := by
  induction f with
  | nil => rfl
  | cons e p ih => cases e <;> simp [Walk.pre,Walk.prefixEdge,weight,edgeWeight,mergeWeight,ih]

/-- The local relations on raw diagrams in the fusion convention of (2C.3).
A witness with coefficient z means the left walk equals z times the right. -/
inductive Law : {U V : Word S} → Walk U V → Walk U V → H → Prop where
  | cancel {U V : Word S} (m : Merge U V) : Law ((merge m).append (split m)) (.nil _) 1
  | cancel' {U V : Word S} (m : Merge U V) : Law ((split m).append (merge m)) (.nil _) 1
  | overlap (a b c : S) (z : List S) : Law
      (((merge (.first a b (c::z))).append (merge (.first (a*b) c z))).append (Walk.transport (leftAssoc a b c z)))
      ((merge (.under a (.first b c z))).append (merge (.first a (b*c) z))) (ω a b c)⁻¹
  | disjoint {U V : Word S} (a b : S) (m : Merge U V) : Law
      ((merge (.first a b (U.head::U.tail))).append (merge (.under (a*b) m)))
      ((merge (.under a (.under b m))).append (merge (.first a b (V.head::V.tail)))) 1
  | pre {U V : Word S} {p q : Walk U V} {z} (a : S) (h : Law p q z) : Law (p.pre a) (q.pre a) z

theorem advance_mul (x : Option S) (a b : S) : advance x (a*b) = advance (some (advance x a)) b := by
  cases x <;> simp [advance,mul_assoc]

theorem Law.sound (hω : BlackCocycle.IsCocycle ω) {U V : Word S} {p q : Walk U V} {z : H}
    (h : Law ω p q z) (x : Option S) : weight ω x p = z * weight ω x q := by
  induction h generalizing x with
  | cancel => simp [weight]
  | cancel' => simp [weight]
  | overlap a b c t =>
    have eq := site_assoc ω hω x a b c
    simp only [append_weight, merge_weight, transport_weight, mergeWeight, mul_one]
    apply (eq_inv_mul_iff_mul_eq).mpr
    simpa only [mul_comm, mul_left_comm, mul_assoc] using eq
  | disjoint a b m => simp [mergeWeight, advance_mul, mul_comm]
  | pre a h ih => simpa only [pre_weight] using ih (some (advance x a))

/-- Equational closure under stacking, symmetry and transitivity. -/
inductive Move : {U V : Word S} → Walk U V → Walk U V → H → Prop where
  | law {U V} {p q : Walk U V} {z} : Law ω p q z → Move p q z
  | refl {U V} (p : Walk U V) : Move p p 1
  | symm {U V} {p q : Walk U V} {z} : Move p q z → Move q p z⁻¹
  | trans {U V} {p q r : Walk U V} {z z'} : Move p q z → Move q r z' → Move p r (z*z')
  | comp {U V W} {p p' : Walk U V} {q q' : Walk V W} {z z'} :
      Move p p' z → Move q q' z' → Move (p.append q) (p'.append q') (z*z')

variable {ω}
theorem Move.sound (hω : BlackCocycle.IsCocycle ω) {U V : Word S} {p q : Walk U V} {z : H}
    (h : Move ω p q z) (x : Option S) : weight ω x p = z * weight ω x q := by
  induction h with
  | law h => exact Law.sound _ hω h x
  | refl => simp
  | symm h ih => rw [ih]; simp
  | trans h₁ h₂ ih₁ ih₂ => rw [ih₁, ih₂, mul_assoc]
  | comp h₁ h₂ ih₁ ih₂ => rw [append_weight, append_weight, ih₁, ih₂]; ac_rfl

theorem Law.forget {U V : Word S} {p q : Walk U V} {z : H} (h : Law ω p q z) : Local p q := by
  induction h with
  | cancel m => exact .cancel m
  | cancel' m => exact .cancel' m
  | overlap a b c z => exact .overlap a b c z
  | disjoint a b m => exact .disjoint a b m
  | pre a h ih => exact .pre a ih

theorem Move.forget {U V : Word S} {p q : Walk U V} {z : H} (h : Move ω p q z) : Related p q := by
  induction h with
  | law h => exact .localMove h.forget
  | refl p => exact .refl p
  | symm _ ih => exact .symm ih
  | trans _ _ ih ij => exact .trans ih ij
  | comp _ _ ih ij => exact .comp ih ij

variable (ω)
theorem decorateLocal {U V : Word S} {p q : Walk U V} (h : Local p q) : ∃ z, Law ω p q z := by
  induction h with
  | cancel m => exact ⟨_,.cancel m⟩
  | cancel' m => exact ⟨_,.cancel' m⟩
  | overlap a b c t => exact ⟨_,.overlap a b c t⟩
  | disjoint a b m => exact ⟨_,.disjoint a b m⟩
  | pre a _ ih => obtain ⟨z, hz⟩ := ih; exact ⟨z,.pre a hz⟩

theorem decorate {U V : Word S} {p q : Walk U V} (h : Related p q) : ∃ z, Move ω p q z := by
  induction h with
  | localMove h => obtain ⟨z, hz⟩ := decorateLocal ω h; exact ⟨z,.law hz⟩
  | refl p => exact ⟨_,.refl p⟩
  | symm _ ih => obtain ⟨z,h⟩ := ih; exact ⟨_,.symm h⟩
  | trans _ _ ih ij => obtain ⟨z,h⟩ := ih; obtain ⟨y,g⟩ := ij; exact ⟨_,.trans h g⟩
  | comp _ _ ih ij => obtain ⟨z,h⟩ := ih; obtain ⟨y,g⟩ := ij; exact ⟨_,.comp h g⟩

/-- The weights are forced uniquely by the local relations. -/
theorem move_iff (hω : BlackCocycle.IsCocycle ω) {U V : Word S} {p q : Walk U V} {z : H} :
    Move ω p q z ↔ Related p q ∧ weight ω none p = z * weight ω none q := by
  constructor
  · intro h; exact ⟨h.forget,h.sound hω none⟩
  · rintro ⟨h,he⟩
    obtain ⟨u,hu⟩ := decorate ω h
    exact (mul_right_cancel ((hu.sound hω none).symm.trans he) : u = z) ▸ hu

end TYSemigroups.BlackPresentation.Weighted
