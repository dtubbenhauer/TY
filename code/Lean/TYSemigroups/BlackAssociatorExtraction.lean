import TYSemigroups.Semigroupal
import TYSemigroups.BlackCocycle
import Mathlib.CategoryTheory.Preadditive.Schur

/-! # Extracting the cocycle of a black associator (§2G)
The only chosen maps are binary multiplication isomorphisms. Schur's lemma
gives the entry on a triple. Composing the actual pentagon with a four-leaf
fusion proves the cocycle equation. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.BlackAssociator
variable {S k C : Type*} [Semigroup S] [Field k] [Category C] [Preadditive C] [Linear k C]
variable (P : Semigroupal C) (X : S → C)
variable (v : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b))

def scaledVertices (z : S → S → kˣ) (a b : S) : P.tensor (X a) (X b) ≅ X (a*b) where
  hom := (z a b : k) • (v a b).hom
  inv := (↑((z a b)⁻¹) : k) • (v a b).inv
  hom_inv_id := by simp [smul_smul]
  inv_hom_id := by simp [smul_smul]

structure TensorScalars (P : Semigroupal C) (k : Type*) [Field k] [Linear k C] : Prop where
  left : ∀ {X Y Z W : C} (d : k) (f : X ⟶ Y) (g : Z ⟶ W),
    P.tensorMap (d • f) g = d • P.tensorMap f g
  right : ∀ {X Y Z W : C} (d : k) (f : X ⟶ Y) (g : Z ⟶ W),
    P.tensorMap f (d • g) = d • P.tensorMap f g

private def tensorIso {X Y Z W : C} (f : X ≅ Y) (g : Z ≅ W) :
    P.tensor X Z ≅ P.tensor Y W where
  hom := P.tensorMap f.hom g.hom
  inv := P.tensorMap f.inv g.inv
  hom_inv_id := by rw [← P.tensor_comp]; simp [P.tensor_id]
  inv_hom_id := by rw [← P.tensor_comp]; simp [P.tensor_id]

def vertex {a b c : S} (h : a*b = c) : P.tensor (X a) (X b) ≅ X c :=
  v a b ≪≫ eqToIso (congrArg X h)

private def leftTree (a b c : S) :
    P.tensor (P.tensor (X a) (X b)) (X c) ≅ X (a*(b*c)) :=
  tensorIso P (v a b) (Iso.refl _) ≪≫ vertex P X v (mul_assoc a b c)

private def rightTree (a b c : S) :
    P.tensor (P.tensor (X a) (X b)) (X c) ≅ X (a*(b*c)) :=
  P.assocIso _ _ _ ≪≫ tensorIso P (Iso.refl _) (v b c) ≪≫ v a (b*c)

variable [IsAlgClosed k] [HasKernels C] [∀ a, Simple (X a)]
variable [∀ a, FiniteDimensional k (X a ⟶ X a)]
include k in
private theorem exists_coefficient (a b c : S) : ∃ d : kˣ,
    (rightTree P X v a b c).hom = (d : k) • (leftTree P X v a b c).hom := by
  let L := leftTree P X v a b c
  let R := rightTree P X v a b c
  obtain ⟨d, hd⟩ := endomorphism_simple_eq_smul_id k (L.inv ≫ R.hom)
  have hn : d ≠ 0 := by
    intro h
    have hz : L.inv ≫ R.hom = 0 := by simpa [h] using hd.symm
    have hi := (isIso_iff_nonzero (f := L.inv ≫ R.hom)).mp (by infer_instance)
    exact hi hz
  refine ⟨Units.mk0 d hn, ?_⟩
  change R.hom = d • L.hom
  simpa using (congrArg (fun f => L.hom ≫ f) hd).symm

noncomputable def coefficient (a b c : S) : kˣ :=
  Classical.choose (exists_coefficient P X v a b c (k := k))

theorem fusion_change {a b c ab bc u : S} (hab : a*b = ab) (hbc : b*c = bc)
    (hl : ab*c = u) (hr : a*bc = u) :
    (P.assocIso (X a) (X b) (X c)).hom ≫
        P.tensorMap (𝟙 _) (vertex P X v hbc).hom ≫ (vertex P X v hr).hom =
      (coefficient (k := k) P X v a b c : k) •
        (P.tensorMap (vertex P X v hab).hom (𝟙 _) ≫ (vertex P X v hl).hom) := by
  subst ab; subst bc; subst hr
  simpa [rightTree, leftTree, tensorIso, vertex] using
    Classical.choose_spec (exists_coefficient P X v a b c (k := k))

omit [Preadditive C] [HasKernels C] in
private theorem wl_comp {A B D E : C} (f : B ⟶ D) (g : D ⟶ E) :
    P.tensorMap (𝟙 A) (f ≫ g) = P.tensorMap (𝟙 A) f ≫ P.tensorMap (𝟙 A) g := by
  simpa using P.tensor_comp (𝟙 A) f (𝟙 A) g

omit [Preadditive C] [HasKernels C] in
private theorem wr_comp {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) :
    P.tensorMap (f ≫ g) (𝟙 E) = P.tensorMap f (𝟙 E) ≫ P.tensorMap g (𝟙 E) := by
  simpa using P.tensor_comp f (𝟙 E) g (𝟙 E)

omit [IsAlgClosed k] [HasKernels C] in
theorem contract_pentagon (lin : TensorScalars P k)
    {a b c d ab bc cd abc bcd out : C}
    (p : P.tensor a b ⟶ ab) (q : P.tensor b c ⟶ bc) (r : P.tensor c d ⟶ cd)
    (l : P.tensor ab c ⟶ abc) (l' : P.tensor a bc ⟶ abc)
    (m : P.tensor bc d ⟶ bcd) (m' : P.tensor b cd ⟶ bcd)
    (x : P.tensor abc d ⟶ out) (y : P.tensor a bcd ⟶ out) (z : P.tensor ab cd ⟶ out)
    (s₁ s₂ s₃ s₄ s₅ : k)
    (h₁ : (P.assocIso a b c).hom ≫ P.tensorMap (𝟙 _) q ≫ l' =
      s₁ • (P.tensorMap p (𝟙 _) ≫ l))
    (h₂ : (P.assocIso a bc d).hom ≫ P.tensorMap (𝟙 _) m ≫ y =
      s₂ • (P.tensorMap l' (𝟙 _) ≫ x))
    (h₃ : (P.assocIso b c d).hom ≫ P.tensorMap (𝟙 _) r ≫ m' =
      s₃ • (P.tensorMap q (𝟙 _) ≫ m))
    (h₄ : (P.assocIso ab c d).hom ≫ P.tensorMap (𝟙 _) r ≫ z =
      s₄ • (P.tensorMap l (𝟙 _) ≫ x))
    (h₅ : (P.assocIso a b cd).hom ≫ P.tensorMap (𝟙 _) m' ≫ y =
      s₅ • (P.tensorMap p (𝟙 _) ≫ z)) :
    (s₃ * s₂ * s₁) • (P.tensorMap (P.tensorMap p (𝟙 _) ≫ l) (𝟙 _) ≫ x) =
      (s₅ * s₄) • (P.tensorMap (P.tensorMap p (𝟙 _) ≫ l) (𝟙 _) ≫ x) := by
  let t₀ := P.tensorMap (P.tensorMap p (𝟙 _) ≫ l) (𝟙 _) ≫ x
  let t₁ := P.tensorMap (P.tensorMap (𝟙 _) q ≫ l') (𝟙 _) ≫ x
  let t₂ := P.tensorMap (𝟙 _) (P.tensorMap q (𝟙 _) ≫ m) ≫ y
  let t₃ := P.tensorMap (𝟙 _) (P.tensorMap (𝟙 _) r ≫ m') ≫ y
  let t₄ := P.tensorMap p r ≫ z
  have e₁ : P.tensorMap (P.assocIso a b c).hom (𝟙 d) ≫ t₁ = s₁ • t₀ := by
    dsimp only [t₀,t₁]
    rw [← Category.assoc, ← wr_comp, h₁, lin.left, Linear.smul_comp]
  have e₂ : (P.assocIso a (P.tensor b c) d).hom ≫ t₂ = s₂ • t₁ := by
    dsimp only [t₁,t₂]
    rw [wl_comp, wr_comp, Category.assoc, Category.assoc]
    rw [← Category.assoc, ← P.assoc_natural (𝟙 a) q (𝟙 d), Category.assoc, h₂, Linear.comp_smul]
  have e₃ : P.tensorMap (𝟙 a) (P.assocIso b c d).hom ≫ t₃ = s₃ • t₂ := by
    dsimp only [t₂,t₃]
    rw [← Category.assoc, ← wl_comp, h₃, lin.right, Linear.smul_comp]
  have e₄ : (P.assocIso (P.tensor a b) c d).hom ≫ t₄ = s₄ • t₀ := by
    dsimp only [t₀,t₄]
    have split : P.tensorMap p r =
        P.tensorMap p (P.tensorMap (𝟙 c) (𝟙 d)) ≫ P.tensorMap (𝟙 ab) r := by
      rw [P.tensor_id, ← P.tensor_comp]; simp
    rw [split, wr_comp, Category.assoc, Category.assoc, ← Category.assoc,
      ← P.assoc_natural p (𝟙 c) (𝟙 d), Category.assoc, h₄, Linear.comp_smul]
  have e₅ : (P.assocIso a b (P.tensor c d)).hom ≫ t₃ = s₅ • t₄ := by
    dsimp only [t₃,t₄]
    have split : P.tensorMap p r =
        P.tensorMap (P.tensorMap (𝟙 a) (𝟙 b)) r ≫ P.tensorMap p (𝟙 cd) := by
      rw [P.tensor_id, ← P.tensor_comp]; simp
    rw [wl_comp, split, Category.assoc, Category.assoc, ← Category.assoc,
      ← P.assoc_natural (𝟙 a) (𝟙 b) r, Category.assoc, h₅, Linear.comp_smul]
  have pent := congrArg (fun f => f ≫ t₃) (P.pentagon a b c d)
  dsimp only at pent
  simp only [Category.assoc, e₁, e₂, e₃, e₄, e₅, Linear.comp_smul, smul_smul] at pent
  simpa only [t₀, mul_assoc] using pent

/-- The ordinary categorical pentagon forces the semigroup 3-cocycle law. -/
theorem coefficient_isCocycle (lin : TensorScalars P k) :
    BlackCocycle.IsCocycle (coefficient (k := k) P X v) := by
  intro a b c d
  let w := coefficient (k := k) P X v
  let V := fun {s t u : S} (h : s*t=u) => vertex P X v h
  let p := V (show a*b=a*b from rfl)
  let q := V (show b*c=b*c from rfl)
  let r := V (show c*d=c*d from rfl)
  let l := V (mul_assoc a b c)
  let l' := V (show a*(b*c)=a*(b*c) from rfl)
  let m := V (mul_assoc b c d)
  let m' := V (show b*(c*d)=b*(c*d) from rfl)
  let x := V (show (a*(b*c))*d = a*(b*(c*d)) by simp [mul_assoc])
  let y := V (show a*(b*(c*d)) = a*(b*(c*d)) from rfl)
  let z := V (mul_assoc a b (c*d))
  have h := contract_pentagon P lin p.hom q.hom r.hom l.hom l'.hom m.hom m'.hom
    x.hom y.hom z.hom (w a b c) (w a (b*c) d) (w b c d) (w (a*b) c d) (w a b (c*d))
    (fusion_change P X v _ _ _ _) (fusion_change P X v _ _ _ _)
    (fusion_change P X v _ _ _ _) (fusion_change P X v _ _ _ _) (fusion_change P X v _ _ _ _)
  let tree := tensorIso P (tensorIso P p (Iso.refl _) ≪≫ l) (Iso.refl _) ≪≫ x
  have nz : tree.hom ≠ 0 := by
    intro hz
    exact id_nonzero _ (by simpa [hz] using tree.inv_hom_id.symm)
  apply Units.ext
  simp only [Units.val_mul]
  rw [mul_comm ((w ((a*b)) c d : kˣ) : k) ((w a b (c*d) : kˣ) : k)] at *
  exact smul_left_injective k nz h

theorem coefficient_change (lin : TensorScalars P k)
    (v' : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b))
    (z : S → S → kˣ) (hz : ∀ a b, (v' a b).hom = (z a b : k) • (v a b).hom)
    (a b c : S) :
    coefficient (k := k) P X v' a b c =
      coefficient (k := k) P X v a b c * BlackCocycle.coboundary z a b c := by
  let L := (leftTree P X v a b c).hom
  have hn : L ≠ 0 := by
    intro h
    change (leftTree P X v a b c).hom = 0 at h
    exact id_nonzero _ (by simpa only [h, Limits.comp_zero] using (leftTree P X v a b c).inv_hom_id.symm)
  have old := fusion_change (k := k) P X v (a := a) (b := b) (c := c)
    rfl rfl (mul_assoc a b c) rfl
  have new := fusion_change (k := k) P X v' (a := a) (b := b) (c := c)
    rfl rfl (mul_assoc a b c) rfl
  simp only [vertex, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id] at old new
  simp only [hz, lin.right, lin.left, Linear.comp_smul, Linear.smul_comp, Category.assoc,
    ← mul_smul] at new
  rw [old] at new
  simp only [Linear.comp_smul, Linear.smul_comp, ← mul_smul] at new
  have eq := smul_left_injective k hn new
  apply Units.ext
  simp only [BlackCocycle.coboundary, Units.val_mul, Units.val_div_eq_div_val]
  field_simp
  linear_combination -eq

theorem exists_change (lin : TensorScalars P k)
    (v' : ∀ a b, P.tensor (X a) (X b) ≅ X (a*b)) :
    ∃ z : S → S → kˣ, (∀ a b, (v' a b).hom = (z a b : k) • (v a b).hom) ∧
      ∀ a b c, coefficient (k := k) P X v' a b c =
        coefficient (k := k) P X v a b c * BlackCocycle.coboundary z a b c := by
  have h (a b : S) : ∃ u : kˣ, (v' a b).hom = (u : k) • (v a b).hom := by
    obtain ⟨f, hf⟩ := endomorphism_simple_eq_smul_id k ((v a b).inv ≫ (v' a b).hom)
    have hn : f ≠ 0 := by
      intro h
      exact ((isIso_iff_nonzero ((v a b).inv ≫ (v' a b).hom)).mp (by infer_instance))
        (by simpa [h] using hf.symm)
    refine ⟨Units.mk0 f hn, ?_⟩
    simpa using (congrArg (fun g => (v a b).hom ≫ g) hf).symm
  choose z hz using h
  exact ⟨z, hz, coefficient_change P X v lin v' z hz⟩

end TYSemigroups.BlackAssociator
