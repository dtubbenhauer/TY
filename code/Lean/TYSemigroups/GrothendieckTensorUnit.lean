import TYSemigroups.FusionSemisimplicityGrothendieck

/-! # Identifying the tensor unit in Proposition 4E.14

A simple tensor unit appears among the composition factors in the labelled
finite-length condition. Its product with the group identity label detects
which label it must be, even in a nonsemisimple ambient category. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.FusionSemisimplicity.Grothendieck
noncomputable section
variable {G C : Type*} [Group G] [Category C] [Abelian C] [MonoidalCategory C] [Simple (𝟙_ C)]
  (X : Option G → C) [∀ a, Simple (X a)]

theorem unit_of_grothendieck
    (labels : ∀ {a b}, (X a ≅ X b) → a = b)
    (length : ∀ Y : C, ∃ s, Factors X Y s)
    (bb : ∀ a b, classOf (X (some a) ⊗ X (some b)) = classOf (X (some (a*b))))
    (mb : ∀ a, classOf (X none ⊗ X (some a)) = classOf (X none)) :
    Nonempty (X (some 1) ≅ 𝟙_ C) := by
  have iso {Y : C} {a : Option G} (h : classOf Y = classOf (X a)) : Nonempty (Y ≅ X a) :=
    (factors_of_class X labels length (s := {a}) (by simpa [classSum] using h)).single_iso
  obtain ⟨s,hs⟩ := length (𝟙_ C)
  have hn : s ≠ 0 := by
    rintro rfl
    exact id_nonzero (𝟙_ C) (hs.isZero_of_empty.eq_of_tgt _ _)
  obtain ⟨j,_,f,hf⟩ := hs.exists_mono hn
  have nz : f ≠ 0 := by
    intro hz
    apply id_nonzero (X j)
    apply (cancel_mono f).mp
    simp [hz]
  letI := isIso_of_hom_simple nz
  let e : X j ≅ 𝟙_ C := asIso f
  let t : X j ⊗ X (some 1) ≅ X (some 1) := (e ⊗ Iso.refl _) ≪≫ λ_ _
  cases j with
  | none =>
    have h := labels ((iso (mb 1)).some.symm ≪≫ t)
    cases h
  | some a =>
    have h := Option.some.inj (labels ((iso (bb a 1)).some.symm ≪≫ t))
    have ha : a = 1 := by simpa only [mul_one] using h
    subst a
    exact ⟨e⟩
end
end TYSemigroups.FusionSemisimplicity.Grothendieck
