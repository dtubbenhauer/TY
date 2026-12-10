import TYSemigroups.TYAdditiveRealization
import TYSemigroups.PivotalResolution

/-! # Extending TY tensor comparisons from strands to all objects

A resolution of the identity gives a natural isomorphism in one tensor variable
at a time. Schur's lemma supplies naturality on the strands in each variable.
This construction does not use the associator. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d c' d' u v
variable {A : Type u} {k : Type v} [Group A] [Fintype A] [Field k]
  (M : Realization.{c,d} A k)

/-- A resolution of each identity through simple strands, including the empty sum. -/
def strandResolution (X : M.C) : Pivotal.Resolution.{0} M.strand X := by
  classical
  let n := (M.decomposes X).choose
  let t : Fin n → Option A := (M.decomposes X).choose_spec.choose
  let i : X ≅ ⨁ fun j => M.strand (t j) := (M.decomposes X).choose_spec.choose_spec.some
  exact {
    Index := Fin n
    root := t
    proj := fun j => i.hom ≫ biproduct.π (fun l => M.strand (t l)) j
    incl := fun j => biproduct.ι (fun l => M.strand (t l)) j ≫ i.inv
    complete := by
      simp_rw [Category.assoc, ← Category.assoc (biproduct.π (fun l => M.strand (t l)) _)]
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp, i.hom_inv_id] }

variable [IsAlgClosed k]
section Unary
variable {D : Type*} [Category D] [Preadditive D] [Linear k D]
  {P Q : M.C ⥤ D} [P.Additive] [Q.Additive] [P.Linear k] [Q.Linear k]

/-- Naturality on the simple representatives follows from linearity alone. -/
theorem simpleIso_natural (m : ∀ a, P.obj (M.strand a) ≅ Q.obj (M.strand a))
    (a b : Option A) (f : M.strand a ⟶ M.strand b) :
    P.map f ≫ (m b).hom = (m a).hom ≫ Q.map f := by
  by_cases h : a = b
  · subst b
    obtain ⟨u, hu⟩ := endomorphism_simple_eq_smul_id k f
    rw [← hu]
    simp [Linear.smul_comp, Linear.comp_smul]
  · have hf : f = 0 := by
      by_contra hn
      haveI := isIso_of_hom_simple hn
      exact h (M.labels (asIso f))
    simp [hf]

/-- The unique extension, computed using a finite resolution of each identity. -/
def strandExtension (m : ∀ a, P.obj (M.strand a) ≅ Q.obj (M.strand a)) : P ≅ Q :=
  Pivotal.Resolution.extendIso M.strandResolution m (simpleIso_natural M m)

@[simp] theorem strandExtension_strand (m : ∀ a, P.obj (M.strand a) ≅ Q.obj (M.strand a))
    (a : Option A) : (strandExtension M m).app (M.strand a) = m a :=
  Pivotal.Resolution.extendIso_simple ..

end Unary
variable (N : Realization.{c',d'} A k)
private abbrev pairFunctor := (M.additiveEquivalence N).functor
variable (u : ∀ a b : Option A, (pairFunctor M N).obj (M.strand a) ⊗ (pairFunctor M N).obj (M.strand b) ≅
  (pairFunctor M N).obj (M.strand a ⊗ M.strand b))

private def extendSecond (a : Option A) :
    (pairFunctor M N) ⋙ tensorLeft ((pairFunctor M N).obj (M.strand a)) ≅ tensorLeft (M.strand a) ⋙ (pairFunctor M N) :=
  strandExtension M (P := (pairFunctor M N) ⋙ tensorLeft _) (Q := tensorLeft _ ⋙ (pairFunctor M N)) (u a)

private def extendFirst (Y : M.C) :
    (pairFunctor M N) ⋙ tensorRight ((pairFunctor M N).obj Y) ≅ tensorRight Y ⋙ (pairFunctor M N) :=
  strandExtension M (P := (pairFunctor M N) ⋙ tensorRight _) (Q := tensorRight _ ⋙ (pairFunctor M N))
    (fun a => (extendSecond M N u a).app Y)

/-- Tensor comparison isomorphism on arbitrary finite sums, extending the given
isomorphisms on the four types of strand pairs. -/
def extendBinary (X Y : M.C) : (pairFunctor M N).obj X ⊗ (pairFunctor M N).obj Y ≅ (pairFunctor M N).obj (X ⊗ Y) :=
  (extendFirst M N u Y).app X

private theorem extendBinary_left (a : Option A) (Y : M.C) :
    extendBinary M N u (M.strand a) Y = (extendSecond M N u a).app Y :=
  strandExtension_strand ..

@[simp] theorem extendBinary_strand (a b : Option A) :
    extendBinary M N u (M.strand a) (M.strand b) = u a b := by
  rw [extendBinary_left]
  exact strandExtension_strand ..

private theorem extendBinary_natural_left {X X' : M.C} (f : X ⟶ X') (Y : M.C) :
    (pairFunctor M N).map f ▷ (pairFunctor M N).obj Y ≫ (extendBinary M N u X' Y).hom =
      (extendBinary M N u X Y).hom ≫ (pairFunctor M N).map (f ▷ Y) :=
  (extendFirst M N u Y).hom.naturality f

private theorem extendBinary_natural_right_simple (a : Option A) {Y Y' : M.C} (g : Y ⟶ Y') :
    (pairFunctor M N).obj (M.strand a) ◁ (pairFunctor M N).map g ≫ (extendBinary M N u (M.strand a) Y').hom =
      (extendBinary M N u (M.strand a) Y).hom ≫ (pairFunctor M N).map (M.strand a ◁ g) := by
  rw [extendBinary_left, extendBinary_left]
  exact (extendSecond M N u a).hom.naturality g

private theorem extendBinary_natural_right (X : M.C) {Y Y' : M.C} (g : Y ⟶ Y') :
    (pairFunctor M N).obj X ◁ (pairFunctor M N).map g ≫ (extendBinary M N u X Y').hom =
      (extendBinary M N u X Y).hom ≫ (pairFunctor M N).map (X ◁ g) := by
  apply Pivotal.Resolution.ext_map (F := (pairFunctor M N) ⋙ tensorRight ((pairFunctor M N).obj Y)) M.strandResolution
  intro i
  let f := (M.strandResolution X).incl i
  change (pairFunctor M N).map f ▷ _ ≫ _ ◁ (pairFunctor M N).map g ≫ _ = (pairFunctor M N).map f ▷ _ ≫ _ ≫ _
  rw [← Category.assoc, ← tensorHom_def, tensorHom_def', Category.assoc,
    extendBinary_natural_left, ← Category.assoc,
    extendBinary_natural_right_simple, Category.assoc, ← (pairFunctor M N).map_comp, ← tensorHom_def',
    ← Category.assoc, extendBinary_natural_left, Category.assoc, ← (pairFunctor M N).map_comp, ← tensorHom_def]

/-- Naturality in both inputs for every pair of morphisms. -/
theorem extendBinary_natural {X Y X' Y' : M.C} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((pairFunctor M N).map f ⊗ (pairFunctor M N).map g) ≫ (extendBinary M N u X' Y').hom =
      (extendBinary M N u X Y).hom ≫ (pairFunctor M N).map (f ⊗ g) := by
  rw [tensorHom_def, Category.assoc, extendBinary_natural_right, ← Category.assoc,
    extendBinary_natural_left, Category.assoc, ← (pairFunctor M N).map_comp, ← tensorHom_def]

/-- Agreement on simple pairs determines a natural tensor comparison uniquely. -/
theorem extendBinary_unique (w : ∀ X Y : M.C, (pairFunctor M N).obj X ⊗ (pairFunctor M N).obj Y ≅ (pairFunctor M N).obj (X ⊗ Y))
    (nat : ∀ {X Y X' Y' : M.C} (f : X ⟶ X') (g : Y ⟶ Y'),
      ((pairFunctor M N).map f ⊗ (pairFunctor M N).map g) ≫ (w X' Y').hom = (w X Y).hom ≫ (pairFunctor M N).map (f ⊗ g))
    (hs : ∀ a b, w (M.strand a) (M.strand b) = u a b) (X Y : M.C) :
    w X Y = extendBinary M N u X Y := by
  apply Iso.ext
  apply Pivotal.Resolution.ext_map (F := (pairFunctor M N) ⋙ tensorRight ((pairFunctor M N).obj Y)) M.strandResolution
  intro i
  apply Pivotal.Resolution.ext_map
    (F := (pairFunctor M N) ⋙ tensorLeft ((pairFunctor M N).obj (M.strand ((M.strandResolution X).root i)))) M.strandResolution
  intro j
  let f := (M.strandResolution X).incl i
  let g := (M.strandResolution Y).incl j
  change _ ◁ (pairFunctor M N).map g ≫ (pairFunctor M N).map f ▷ _ ≫ _ = _ ◁ (pairFunctor M N).map g ≫ (pairFunctor M N).map f ▷ _ ≫ _
  rw [← Category.assoc, ← tensorHom_def', nat, ← Category.assoc, ← tensorHom_def',
    extendBinary_natural, hs, extendBinary_strand]

end
end TYSemigroups.TYChannels.Realization
