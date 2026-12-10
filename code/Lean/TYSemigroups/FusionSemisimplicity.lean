import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Adjunction.Limits

/-! # The red-square splitting in Proposition 4E.14

An epimorphism onto a simple with a recursively filtered kernel describes
composition factors without choosing a splitting. For a multiplicity-free
filtration, injections of all the factors give a genuine categorical
coproduct. Tensoring a single black subobject of the red square supplies all
those injections. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.FusionSemisimplicity
noncomputable section
variable {C A : Type*} [Category C] [Abelian C] (B : A → C)

/-- Composition factors, with multiplicities and without an order on the factors. -/
inductive Factors : C → Multiset A → Prop where
  | zero {X : C} (h : IsZero X) : Factors X 0
  | step {X : C} {a : A} {s : Multiset A} (q : X ⟶ B a) (ep : Epi q)
      (rest : Factors (kernel q) s) : Factors X (a ::ₘ s)

variable {B} [∀ a, Simple (B a)]
private theorem disjoint_hom (distinct : ∀ {a b}, (B a ≅ B b) → a = b)
    {a b : A} (h : a ≠ b) (f : B a ⟶ B b) : f = 0 := by
  by_contra hn
  letI := isIso_of_hom_simple hn
  exact h (distinct (asIso f))

namespace Factors

theorem hom_zero_of_absent (distinct : ∀ {a b}, (B a ≅ B b) → a = b)
    {Y : C} {s : Multiset A} (F : Factors B Y s) {a : A}
    (h : a ∉ s) (i : B a ⟶ Y) : i = 0 := by
  induction F with
  | zero hY => exact hY.eq_of_tgt _ _
  | @step Y b t p _ _ ih =>
    have hb : a ≠ b := fun e => h (by simp [e])
    have ht : a ∉ t := fun hm => h (Multiset.mem_cons_of_mem hm)
    let l := kernel.lift p i (disjoint_hom distinct hb (i ≫ p))
    have hz := ih ht l
    have eq : l ≫ kernel.ι p = i := kernel.lift_ι _ _ _
    rw [← eq, hz, zero_comp]

omit [∀ a, Simple (B a)] in
theorem isZero_of_empty {Y : C} (F : Factors B Y 0) : IsZero Y := by
  generalize h : (0 : Multiset A) = s at F
  cases F with
  | zero hz => exact hz
  | step => exact (Multiset.cons_ne_zero h.symm).elim

omit [∀ a, Simple (B a)] in
theorem single_iso {Y : C} {a : A} (F : Factors B Y {a}) : Nonempty (Y ≅ B a) := by
  generalize h : ({a} : Multiset A) = s at F
  cases F with
  | zero _ => simp at h
  | @step Y b t q ep rest =>
    obtain ⟨rfl,rfl⟩ := (Multiset.singleton_eq_cons_iff _).mp h
    haveI : Mono q := Preadditive.mono_of_kernel_zero (rest.isZero_of_empty.eq_of_src _ _)
    letI := isIso_of_mono_of_epi q
    exact ⟨asIso q⟩

omit [∀ a, Simple (B a)] in
/-- A nonempty composition series supplies at least one simple subobject. -/
theorem exists_mono {Y : C} {s : Multiset A} (F : Factors B Y s) (hs : s ≠ 0) :
    ∃ a ∈ s, ∃ i : B a ⟶ Y, Mono i := by
  induction F with
  | zero _ => contradiction
  | @step Y b t p ep rest ih =>
    by_cases ht : t = 0
    · subst t
      have hz : IsZero (kernel p) := rest.isZero_of_empty
      have hm : Mono p := Preadditive.mono_of_kernel_zero (hz.eq_of_src (kernel.ι p) 0)
      letI := isIso_of_mono_of_epi p
      exact ⟨b, by simp, inv p, inferInstance⟩
    · obtain ⟨a, ha, i, hi⟩ := ih ht
      exact ⟨a, Multiset.mem_cons_of_mem ha, i ≫ kernel.ι p, inferInstance⟩

/-- The universal property of the sum of all factors, proved by splitting
one simple quotient at a time. The input only gives nonzero maps into Y. -/
theorem desc_unique (distinct : ∀ {a b}, (B a ≅ B b) → a = b)
    {Y : C} {s : Multiset A} (F : Factors B Y s) (hn : s.Nodup)
    (i : ∀ a, a ∈ s → (B a ⟶ Y)) (hi : ∀ a h, i a h ≠ 0)
    (Z : C) (g : ∀ a, a ∈ s → (B a ⟶ Z)) :
    ∃! f : Y ⟶ Z, ∀ a h, i a h ≫ f = g a h := by
  induction F with
  | zero hY =>
    exact ⟨0, fun a h => (Multiset.not_mem_zero a h).elim, fun f _ => hY.eq_of_src _ _⟩
  | @step Y b t p ep rest ih =>
    classical
    let j := kernel.ι p
    have hd := Multiset.nodup_cons.mp hn
    let bIn := i b (by simp)
    have nz : bIn ≫ p ≠ 0 := by
      intro h
      let l := kernel.lift p bIn h
      have hz := rest.hom_zero_of_absent distinct hd.1 l
      have eq : l ≫ j = bIn := kernel.lift_ι .. 
      exact (show bIn ≠ 0 from hi b _) (by rw [← eq, hz, zero_comp])
    letI := isIso_of_hom_simple nz
    let p' := p ≫ inv (bIn ≫ p)
    have bp : bIn ≫ p' = 𝟙 _ := by simp [p', ← Category.assoc]
    have pj : (𝟙 Y - p' ≫ bIn) ≫ p = 0 := by simp [Preadditive.sub_comp, p']
    let ret := kernel.lift p _ pj
    have rj : ret ≫ j = 𝟙 Y - p' ≫ bIn := kernel.lift_ι .. 
    have jp : j ≫ p' = 0 := by simp [j, p']
    have jr : j ≫ ret = 𝟙 _ := by
      apply (cancel_mono j).mp
      simp [Category.assoc, rj, Preadditive.comp_sub, ← Category.assoc j p', jp]
    have br : bIn ≫ ret = 0 := by
      apply (cancel_mono j).mp
      simp [Category.assoc, rj, Preadditive.comp_sub, ← Category.assoc bIn p', bp]
    let it (a : A) (h : a ∈ t) := i a (Multiset.mem_cons_of_mem h)
    have az (a : A) (h : a ∈ t) : it a h ≫ p = 0 :=
      disjoint_hom (a := a) (b := b) distinct (fun e => hd.1 (e ▸ h)) _
    let ik (a : A) (h : a ∈ t) := kernel.lift p (it a h) (az a h)
    have ikj (a : A) (h : a ∈ t) : ik a h ≫ j = it a h := kernel.lift_ι .. 
    have nzk (a : A) (h : a ∈ t) : ik a h ≠ 0 := by
      intro z
      exact hi a _ (by change it a h = 0; rw [← ikj a h, z, zero_comp])
    obtain ⟨fk, hfk, uniq⟩ := ih hd.2 ik nzk (fun a h => g a (Multiset.mem_cons_of_mem h))
    let gb := g b (by simp)
    let f : Y ⟶ Z := ret ≫ fk + p' ≫ gb
    have jf : j ≫ f = fk := by simp [f, Preadditive.comp_add, ← Category.assoc, jr, jp]
    have bf : bIn ≫ f = gb := by simp [f, Preadditive.comp_add, ← Category.assoc, br, bp]
    have comp (a : A) (h : a ∈ b ::ₘ t) : i a h ≫ f = g a h := by
      rcases Multiset.mem_cons.mp h with e | ht
      · subst a; exact bf
      · change it a ht ≫ f = _
        rw [← ikj a ht, Category.assoc, jf, hfk a ht]
    refine ⟨f, comp, fun f' hf => ?_⟩
    have jf' : j ≫ f' = fk := uniq (j ≫ f') (fun a ht => by rw [← Category.assoc, ikj a ht]; exact hf a (Multiset.mem_cons_of_mem ht))
    have bf' : bIn ≫ f' = gb := hf _ _
    have total : ret ≫ j + p' ≫ bIn = 𝟙 Y := by rw [rj, sub_add_cancel]
    calc f' = (ret ≫ j + p' ≫ bIn) ≫ f' := by rw [total, Category.id_comp]
         _ = f := by simp [Preadditive.add_comp, Category.assoc, jf', bf', f]

/-- Multiplicity one and the existence of all simple subobjects imply the
actual biproduct decomposition in the abelian category. -/
theorem coproduct [Fintype A] [HasBiproduct B]
    (distinct : ∀ {a b}, (B a ≅ B b) → a = b) {Y : C}
    (F : Factors B Y Finset.univ.val) (inj : ∀ a, ∃ i : B a ⟶ Y, i ≠ 0) :
    Nonempty (Y ≅ ⨁ B) := by
  choose i hi using inj
  let univ (a : A) : a ∈ (Finset.univ : Finset A).val := Finset.mem_univ _
  have universal := F.desc_unique distinct Finset.univ.nodup (fun a _ => i a) (fun a _ => hi a)
  obtain ⟨f, hf, _⟩ := universal (⨁ B) (fun a _ => biproduct.ι B a)
  let d := biproduct.desc i
  refine ⟨⟨f, d, ?_, ?_⟩⟩
  · obtain ⟨y, _, hu⟩ := universal Y (fun a _ => i a)
    trans y
    · apply hu; intro a _; rw [← Category.assoc, hf a (univ a)]; exact biproduct.ι_desc ..
    · symm; apply hu; intros; simp
  · apply biproduct.hom_ext'
    intro a
    rw [← Category.assoc, biproduct.ι_desc, hf a (univ a), Category.comp_id]

end Factors

variable [Group A] [Fintype A] [HasBiproduct B] [MonoidalCategory C] [RightRigidCategory C]

/-- Tensor translation carries a simple black subobject across the entire
red square. Neither rigidity of a subcategory generated by the simples nor
a decomposition of the red square is assumed. -/
theorem redSquare_splits (m : C)
    (distinct : ∀ {a b}, (B a ≅ B b) → a = b)
    (black : ∀ g h : A, Nonempty (B g ⊗ B h ≅ B (g*h)))
    (mixed : ∀ g : A, Nonempty (B g ⊗ m ≅ m))
    (red : Factors B (m ⊗ m) Finset.univ.val) :
    Nonempty (m ⊗ m ≅ ⨁ B) := by
  have ne : (Finset.univ : Finset A).val ≠ 0 :=
    fun z => by have := Finset.mem_univ (1 : A); change (1:A) ∈ Finset.univ.val at this; simp [z] at this
  obtain ⟨a, _, f, hf⟩ := red.exists_mono ne
  apply red.coproduct distinct
  intro b
  let g := b * a⁻¹
  have prod : g*a = b := by simp [g, mul_assoc]
  let src := (black g a).some ≪≫ eqToIso (congrArg B prod)
  let target := (α_ (B g) m m).symm ≪≫ ((mixed g).some ⊗ Iso.refl m)
  letI : (tensorLeft (B g)).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (tensorLeftAdjunction (B g) (B g)ᘁ)
  let i := src.inv ≫ (tensorLeft (B g)).map f ≫ target.hom
  haveI : Mono i := inferInstanceAs (Mono (src.inv ≫ (tensorLeft (B g)).map f ≫ target.hom))
  refine ⟨i, fun hz => id_nonzero (B b) ?_⟩
  apply (cancel_mono i).mp
  simp [hz]

end
end TYSemigroups.FusionSemisimplicity
