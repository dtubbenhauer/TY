import TYSemigroups.UnitErasure
import TYSemigroups.RegularFaithfulness

/-! # Global-unit contraction in the regular path model

An edge of the unit colour fixes its endpoint. Inserting this edge gives
a canonical bijection of path bases at every pair of exterior labels.
-/

namespace TYSemigroups.PathTensor
open VertexGauge.RawCoefficients
variable {A k : Type*} [CommGroup A] [Field k]
private theorem unit_cond (x y : Option A) : admissible (some 1) x y ↔ x = y := by
  cases x <;> simp [admissible, eq_comm]

def addUnitEdge (w : List (Option A)) (o q : Option A) :
    Path w o q ≃ Path (some 1 :: w) o q where
  toFun p := ⟨o, ⟨(unit_cond o o).mpr rfl⟩, p⟩
  invFun p := (unit_cond _ _ |>.mp p.2.1.down) ▸ p.2.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨b,⟨h⟩,p⟩
    obtain rfl := (unit_cond _ _).mp h
    rfl

@[simp] theorem addUnitEdge_join {v w : List (Option A)} {o m q : Option A}
    (p : Path v o m) (r : Path w m q) :
    addUnitEdge (v ++ w) o q (join p r) = join (addUnitEdge v o m p) r := rfl

/-- A change of path indices as a matrix with one nonzero entry in each row and column. -/
noncomputable def reindex {u v : List (Option A)} (e : ∀ o q, Path u o q ≃ Path v o q) :
    Hom k u v := by
  classical exact fun o q p s => if p = e o q s then 1 else 0

variable [Fintype A]

theorem reindex_comp {u v w : List (Option A)} (e : ∀ o q, Path u o q ≃ Path v o q)
    (f : Hom k v w) (o q) (p : Path w o q) (s : Path u o q) :
    comp (reindex e) f o q p s = f o q p (e o q s) := by
  classical
  change (∑ i, f o q p i * (if i = e o q s then 1 else 0)) = _
  simp

theorem comp_reindex {u v w : List (Option A)} (f : Hom k u v) (e : ∀ o q, Path v o q ≃ Path w o q)
    (o q) (p : Path v o q) (s : Path u o q) :
    comp f (reindex e) o q (e o q p) s = f o q p s := by
  classical
  change (∑ i, (if e o q p = e o q i then 1 else 0) * f o q i s) = _
  simp

/-- The naturality square for removing the first global-unit path edge. -/
theorem removeLeft_natural {u v : List (Option A)} (f : Hom k u v) :
    comp (tensor (identity k [some 1]) f) (reindex fun o q => (addUnitEdge v o q).symm) =
    comp (reindex fun o q => (addUnitEdge u o q).symm) f := by
  funext o q p s
  obtain ⟨s,rfl⟩ := (addUnitEdge u o q).surjective s
  rw [reindex_comp]
  have h := comp_reindex (tensor (identity k [some 1]) f)
    (fun a b => (addUnitEdge v a b).symm) o q (addUnitEdge v o q p) (addUnitEdge u o q s)
  change comp (tensor (identity k [some 1]) f) (reindex fun a b => (addUnitEdge v a b).symm) o q p
    (addUnitEdge u o q s) = tensor (identity k [some 1]) f o q (addUnitEdge v o q p) (addUnitEdge u o q s) at h
  refine h.trans ?_
  change tensor _ f o q (join (edge ((unit_cond o o).mpr rfl)) p)
    (join (edge ((unit_cond o o).mpr rfl)) s) = _
  rw [tensor_join]; simp [identity]

omit [Fintype A] in
private theorem backward_unit (χ : TYBicharacter A k) (τ : k)
    (x q o : Option A) (h : admissible x q o) :
    ChannelKernels.backward χ τ (some 1) x q o x o = 1 := by
  classical
  have h₁ := (unit_cond x x).mpr rfl
  have h₂ := (unit_cond o o).mpr rfl
  simp only [ChannelKernels.backward, entry, h₁, h₂, h, and_self, if_true]
  cases x <;> cases q <;> cases o <;>
    simp_all [scalar, normalized, admissible]

omit [Fintype A] in
/-- The trivalent left-unit projection is precisely deletion of the forced edge. -/
theorem project_global_left (χ : TYBicharacter A k) (τ : k) (x : Option A) :
    project χ τ (some 1) x x =
      reindex (fun o q => (addUnitEdge [x] o q).symm) := by
  classical
  funext o q p s
  obtain ⟨s,rfl⟩ := (addUnitEdge [x] o q).surjective s
  have he : p = s := Subsingleton.elim ..
  subst s
  change ChannelKernels.backward χ τ (some 1) x q o x o = _
  rw [backward_unit χ τ x q o (edgeCondition p)]
  simp [reindex]

/-- Tensor two simultaneous reindexings by cutting at the shared endpoint. -/
def appendEquiv {u v x y : List (Option A)}
    (e : ∀ o q, Path u o q ≃ Path v o q) (d : ∀ o q, Path x o q ≃ Path y o q) (o q) :
    Path (u ++ x) o q ≃ Path (v ++ y) o q :=
  (cut u x o q).trans ((Equiv.sigmaCongrRight fun b => (e o b).prodCongr (d b q)).trans
    (cut v y o q).symm)

omit [Fintype A] in
@[simp] theorem appendEquiv_join {u v x y : List (Option A)}
    (e : ∀ o q, Path u o q ≃ Path v o q) (d : ∀ o q, Path x o q ≃ Path y o q)
    {o b q} (p : Path u o b) (r : Path x b q) :
    appendEquiv e d o q (join p r) = join (e o b p) (d b q r) := by
  simp [appendEquiv, cut]

omit [Fintype A] in
theorem tensor_reindex {u v x y : List (Option A)}
    (e : ∀ o q, Path u o q ≃ Path v o q) (d : ∀ o q, Path x o q ≃ Path y o q) :
    tensor (reindex (k := k) e) (reindex d) = reindex (appendEquiv e d) := by
  classical
  funext o q t s
  obtain ⟨⟨b,p,r⟩,rfl⟩ := (cut v y o q).symm.surjective t
  obtain ⟨⟨c,a,z⟩,rfl⟩ := (cut u x o q).symm.surjective s
  change tensor _ _ o q (join p r) (join a z) =
    if join p r = appendEquiv e d o q (join a z) then 1 else 0
  rw [appendEquiv_join]
  by_cases h : b = c
  · subst c
    rw [tensor_join]
    have eq : join p r = join (e o b a) (d b q z) ↔ p = e o b a ∧ r = d b q z := by
      constructor
      · intro hh
        simpa only [split_join, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq] using congrArg (split v y o q) hh
      · rintro ⟨h₁,h₂⟩; rw [h₁,h₂]
    rw [eq]
    by_cases h₁ : p = e o b a <;> by_cases h₂ : r = d b q z <;> simp [eq, reindex, h₁, h₂]
  · rw [tensor_join_ne _ _ h]
    apply (if_neg _).symm
    intro he
    exact h (by simpa using congrArg (fun w => (split v y o q w).1) he)

omit [Fintype A] in
theorem reindex_refl (u : List (Option A)) :
    reindex (fun o q => Equiv.refl (Path u o q)) = identity k u := by
  classical
  funext o q p s
  simp [reindex, identity, Matrix.one_apply]

omit [Fintype A] in
theorem removeLeft_tensor (x y : List (Option A)) :
    tensor (reindex (k := k) fun o q => (addUnitEdge x o q).symm) (identity k y) =
      reindex (fun o q => (addUnitEdge (x ++ y) o q).symm) := by
  rw [← reindex_refl (k := k) y, tensor_reindex]
  apply congrArg (reindex (k := k))
  funext o q
  apply Equiv.ext
  intro s
  obtain ⟨s,rfl⟩ := (addUnitEdge (x ++ y) o q).surjective s
  obtain ⟨⟨b,p,r⟩,rfl⟩ := (cut x y o q).symm.surjective s
  change appendEquiv (fun a b => (addUnitEdge x a b).symm) (fun a b => Equiv.refl (Path y a b)) o q
    (join (addUnitEdge x o b p) r) = join p r
  rw [appendEquiv_join]
  rfl

/-- Insert a forced unit edge at the right spectator. -/
def addRightUnit : (w : List (Option A)) → ∀ o q, Path w o q ≃ Path (w ++ [some 1]) o q
  | [], o, q =>
    { toFun := fun ⟨⟨h⟩⟩ => edge ((unit_cond _ _).mpr h.symm)
      invFun := fun p => ⟨⟨((unit_cond _ _).mp (edgeCondition p)).symm⟩⟩
      left_inv := by rintro ⟨⟨rfl⟩⟩; rfl
      right_inv := fun p => (Subsingleton.elim _ _ : (edge _ : Path [some (1 : A)] o q) = p) }
  | a::w, o, q => Equiv.sigmaCongrRight fun b => (Equiv.refl (PLift (admissible a b o))).prodCongr (addRightUnit w b q)

omit [Fintype A] in
theorem addRightUnit_end {u : List (Option A)} {o q : Option A} (p : Path u o q) :
    addRightUnit u o q p = join p (edge ((unit_cond q q).mpr rfl)) := by
  induction u generalizing o with
  | nil => obtain ⟨⟨rfl⟩⟩ := p; rfl
  | cons a u ih =>
    obtain ⟨x,e,p⟩ := p
    exact congrArg (fun z => (⟨x,e,z⟩ : Path (a::(u++[some 1])) o q)) (ih p)

theorem removeRight_natural {u v : List (Option A)} (f : Hom k u v) :
    comp (tensor f (identity k [some 1])) (reindex fun o q => (addRightUnit v o q).symm) =
    comp (reindex fun o q => (addRightUnit u o q).symm) f := by
  funext o q p s
  obtain ⟨s,rfl⟩ := (addRightUnit u o q).surjective s
  rw [reindex_comp]
  have h := comp_reindex (tensor f (identity k [some 1]))
    (fun a b => (addRightUnit v a b).symm) o q (addRightUnit v o q p) (addRightUnit u o q s)
  have hp := (addRightUnit v o q).symm_apply_apply p
  have hs := (addRightUnit u o q).symm_apply_apply s
  change comp (tensor f (identity k [some 1])) _ o q ((addRightUnit v o q).symm (addRightUnit v o q p)) _ = _ at h
  rw [hp] at h
  rw [hs, h, addRightUnit_end, addRightUnit_end, tensor_join]
  simp [identity]

omit [Fintype A] in
private theorem backward_unit_middle (χ : TYBicharacter A k) (τ : k)
    (x q o : Option A) (h : admissible x q o) :
    ChannelKernels.backward χ τ x (some 1) q o x q = 1 := by
  classical
  have hx : admissible x (some 1) x := by cases x <;> simp [admissible]
  simp only [ChannelKernels.backward, entry, hx, (unit_cond q q).mpr rfl, h, and_self, if_true]
  cases x <;> cases q <;> cases o <;> simp_all [scalar, normalized, admissible]

omit [Fintype A] in
theorem project_global_right (χ : TYBicharacter A k) (τ : k) (x : Option A) :
    project χ τ x (some 1) x = reindex (fun o q => (addRightUnit [x] o q).symm) := by
  classical
  funext o q p s
  obtain ⟨s,rfl⟩ := (addRightUnit [x] o q).surjective s
  obtain rfl : p = s := Subsingleton.elim ..
  obtain ⟨b,⟨h⟩,⟨⟨rfl⟩⟩⟩ := p
  change ChannelKernels.backward χ τ x (some 1) b o x b = _
  rw [backward_unit_middle χ τ _ _ _ h]
  simp [reindex]

omit [Fintype A] in
/-- Removing the last unit of the tail commutes with prefixing one more edge. -/
theorem removeRight_cons (x : Option A) (y : List (Option A)) :
    tensor (identity k [x]) (reindex fun o q => (addRightUnit y o q).symm) =
    reindex (fun o q => (addRightUnit (x::y) o q).symm) := by
  rw [← reindex_refl (k := k) [x], tensor_reindex]
  apply congrArg (reindex (k := k))
  funext o q
  apply Equiv.ext
  intro p
  obtain ⟨s,rfl⟩ := (addRightUnit (x::y) o q).surjective p
  obtain ⟨b,e,r⟩ := s
  change appendEquiv (fun o q => Equiv.refl (Path [x] o q))
    (fun o q => (addRightUnit y o q).symm) o q (join (edge e.down) (addRightUnit y b q r)) = _
  rw [appendEquiv_join]
  change join (edge e.down) ((addRightUnit y b q).symm (addRightUnit y b q r)) = _
  rw [Equiv.symm_apply_apply]
  exact ((addRightUnit (x::y) o q).symm_apply_apply ⟨b,e,r⟩).symm

omit [Fintype A] in
/-- The two endpoint contractions at a shared tensor boundary coincide.
This is the triangle in regular path matrices, including its strict
rebracketing transport on the source word. -/
theorem remove_middle (u v : List (Option A)) :
    castHom (List.append_assoc u [some 1] v) rfl
      (tensor (reindex (k := k) fun o q => (addRightUnit u o q).symm) (identity k v)) =
    tensor (identity k u) (reindex (fun o q => (addUnitEdge v o q).symm)) := by
  classical
  rw [← reindex_refl (k := k) u, ← reindex_refl (k := k) v, tensor_reindex, tensor_reindex]
  have transport {a b c : List (Option A)} (h : a=b) (e : ∀ o q, Path a o q ≃ Path c o q) :
      castHom h rfl (reindex (k := k) e) = reindex (fun o q =>
      (Equiv.cast (congrArg (fun w => Path w o q) h.symm)).trans (e o q)) := by
    subst b; rfl
  rw [transport]
  apply congrArg (reindex (k := k))
  funext o q
  apply (Equiv.symm_bijective.injective)
  apply Equiv.ext
  intro p
  obtain ⟨⟨b,p,r⟩,rfl⟩ := (cut u v o q).symm.surjective p
  have eq_append_cons {l : List (Option A)} {o b : Option A}
      (p : Path l o b) (r : Path v b q) :
      castPath (List.append_assoc l [some 1] v)
          (join (addRightUnit l o b p) r) = join p (addUnitEdge v b q r) := by
    induction l generalizing o with
    | nil => obtain ⟨⟨rfl⟩⟩ := p; rfl
    | cons a l ih =>
      obtain ⟨c,e,p⟩ := p
      have castC {s t : List (Option A)} (h : s = t) (z : Path s c q) :
          castPath (congrArg (a :: ·) h) (⟨c,e,z⟩ : Path (a::s) o q) =
            (⟨c,e,castPath h z⟩ : Path (a::t) o q) := by cases h; rfl
      exact (castC (List.append_assoc l [some 1] v) _).trans
        (congrArg (fun z => (⟨c,e,z⟩ : Path (a :: (l ++ (some 1 :: v))) o q)) (ih p))
  have ea : ∀ {a b c d : List (Option A)} (e : ∀ o q, Path a o q ≃ Path b o q)
      (f : ∀ o q, Path c o q ≃ Path d o q) {o m q} (p : Path b o m) (r : Path d m q),
      (appendEquiv e f o q).symm (join p r) = join ((e o m).symm p) ((f m q).symm r) := by
    intro a b c d e f o m q p r
    apply (appendEquiv e f o q).injective
    rw [Equiv.apply_symm_apply, appendEquiv_join, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [Equiv.symm_trans_apply]
  change (Equiv.cast _).symm ((appendEquiv _ _ o q).symm (join p r)) =
    (appendEquiv _ _ o q).symm (join p r)
  rw [ea,ea]
  have castE {l w : List (Option A)} (h : l = w) (s : Path l o q) :
      (Equiv.cast (congrArg (fun z => Path z o q) h.symm)).symm s = castPath h s := by
    cases h; rfl
  exact (castE (List.append_assoc u [some 1] v) _).trans (eq_append_cons p r)

end TYSemigroups.PathTensor
