import TYSemigroups.PivotalChannelTest

/-! Transport the cap-sliding test through a strong monoidal functor.
We allow isomorphic representatives at the new boundary, including the
comparison at the tensor unit. -/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
namespace TYSemigroups.Pivotal
noncomputable section
variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal]

/-- The given comparison isomorphisms identify these two caps. -/
def CapOver {X X' : C} {Y Y' : D} (p : ExactPairing X X') (q : ExactPairing Y Y')
    (a : F.obj X ≅ Y) (b : F.obj X' ≅ Y') : Prop :=
  (b.hom ⊗ a.hom) ≫ q.evaluation' = μ F _ _ ≫ F.map p.evaluation' ≫ η F

/-- The comparison isomorphism on a compound boundary. -/
def overTensor {X Y : C} {X' Y' : D} (a : F.obj X ≅ X') (b : F.obj Y ≅ Y') :
    F.obj (X ⊗ Y) ≅ X' ⊗ Y' :=
  (Functor.Monoidal.μIso F X Y).symm ≪≫ tensorIso a b

variable {F}

/-- A commuting square across the functor on represented boundaries. -/
def Over {X Y : C} {X' Y' : D} (a : F.obj X ≅ X') (b : F.obj Y ≅ Y')
    (f : X ⟶ Y) (g : X' ⟶ Y') : Prop := F.map f ≫ b.hom = a.hom ≫ g

namespace Over
variable {X Y Z V W : C} {X' Y' Z' V' W' : D} {a : F.obj X ≅ X'} {b : F.obj Y ≅ Y'}
    {c : F.obj Z ≅ Z'} {v : F.obj V ≅ V'} {w : F.obj W ≅ W'}
    {f : X ⟶ Y} {f' : X' ⟶ Y'}

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
protected theorem id (a : F.obj X ≅ X') : Over a a (𝟙 X) (𝟙 X') := by simp [Over]

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
theorem comp {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (h : Over a b f f') (j : Over b c g g') :
    Over a c (f ≫ g) (f' ≫ g') := by
  simp only [Over, Functor.map_comp, Category.assoc] at *
  rw [j, ← Category.assoc, h, Category.assoc]

theorem tensor {g : V ⟶ W} {g' : V' ⟶ W'} (h : Over a b f f') (j : Over v w g g') :
    Over (overTensor F a v) (overTensor F b w) (f ⊗ g) (f' ⊗ g') := by
  dsimp only [Over, overTensor, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom] at *
  rw [Functor.Monoidal.map_tensor, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    ← tensor_comp, h, j, tensor_comp, Category.assoc]

theorem assoc (a : F.obj X ≅ X') (b : F.obj Y ≅ Y') (c : F.obj Z ≅ Z') :
    Over (overTensor F (overTensor F a b) c) (overTensor F a (overTensor F b c))
      (α_ X Y Z).hom (α_ X' Y' Z').hom := by
  simp only [Over, overTensor, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, Functor.Monoidal.map_associator, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  have h : (a.hom ⊗ (δ F Y Z ≫ (b.hom ⊗ c.hom))) =
      F.obj X ◁ δ F Y Z ≫ (a.hom ⊗ (b.hom ⊗ c.hom)) := by
    rw [← id_tensorHom, ← tensor_comp, Category.id_comp]
  have h' : ((δ F X Y ≫ (a.hom ⊗ b.hom)) ⊗ c.hom) =
      δ F X Y ▷ F.obj Z ≫ ((a.hom ⊗ b.hom) ⊗ c.hom) := by
    rw [← tensorHom_id, ← tensor_comp, Category.id_comp]
  simp only [h, h', Category.assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc,
    associator_naturality]

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
theorem inv {i : X ≅ Y} {j : X' ≅ Y'} (h : Over a b i.hom j.hom) :
    Over b a i.inv j.inv := by
  apply (cancel_epi (F.map i.hom)).mp
  simp only [Over] at h ⊢
  rw [← Category.assoc, Iso.map_hom_inv_id, Category.id_comp, ← Category.assoc,
    h, Category.assoc, j.hom_inv_id, Category.comp_id]

theorem leftUnitor (a : F.obj X ≅ X') :
    Over (overTensor F (Functor.Monoidal.εIso F).symm a) a (λ_ X).hom (λ_ X').hom := by
  simp only [Over, overTensor, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.εIso_inv, tensorIso_hom, Functor.Monoidal.map_leftUnitor, Category.assoc]
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality]

end Over

theorem capOver_iff {X X' : C} {Y Y' : D} (p : ExactPairing X X') (q : ExactPairing Y Y')
    (a : F.obj X ≅ Y) (b : F.obj X' ≅ Y') :
    CapOver F p q a b ↔ Over (overTensor F b a) (Functor.Monoidal.εIso F).symm p.evaluation' q.evaluation' := by
  simp only [CapOver, Over, overTensor, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.εIso_inv, tensorIso_hom, Category.assoc]
  constructor
  · intro h
    rw [h, Functor.Monoidal.δ_μ_assoc]
  · intro h
    rw [h, Functor.Monoidal.μ_δ_assoc]

private theorem nested_cap {E : Type*} [Category E] [MonoidalCategory E]
    {X X' Y Y' : E} (p : ExactPairing X X') (q : ExactPairing Y Y') :
    (nested p q).evaluation' = (α_ Y' X' (X ⊗ Y)).hom ≫
      (𝟙 Y' ⊗ (α_ X' X Y).inv) ≫ (𝟙 Y' ⊗ (p.evaluation' ⊗ 𝟙 Y)) ≫
      (𝟙 Y' ⊗ (λ_ Y).hom) ≫ q.evaluation' := by
  dsimp only [nested, tensorExactPairing, ExactPairing.evaluation]
  monoidal

theorem CapOver.tensor {X X' V V' : C} {Y Y' W W' : D}
    {p : ExactPairing X X'} {q : ExactPairing Y Y'} {r : ExactPairing V V'} {s : ExactPairing W W'}
    {a : F.obj X ≅ Y} {b : F.obj X' ≅ Y'} {c : F.obj V ≅ W} {d : F.obj V' ≅ W'}
    (h : CapOver F p q a b) (j : CapOver F r s c d) :
    CapOver F (nested p r) (nested q s) (overTensor F a c) (overTensor F d b) := by
  rw [capOver_iff] at h j ⊢
  rw [nested_cap, nested_cap]
  exact (Over.assoc d b (overTensor F a c)).comp (((Over.id d).tensor (Over.assoc b a c).inv).comp
    (((Over.id d).tensor (h.tensor (Over.id c))).comp (((Over.id d).tensor (Over.leftUnitor c)).comp j)))

namespace Over

variable {X X' Y Y' : C} {V V' W W' : D} {a : F.obj X ≅ V} {b : F.obj X' ≅ V'}
    {c : F.obj Y ≅ W} {d : F.obj Y' ≅ W'}

/-- An arrow on the new boundary corresponding to an old arrow. -/
def image (a : F.obj X ≅ V) (c : F.obj Y ≅ W) (f : X ⟶ Y) : V ⟶ W :=
  a.inv ≫ F.map f ≫ c.hom

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
theorem image_over (a : F.obj X ≅ V) (c : F.obj Y ≅ W) (f : X ⟶ Y) :
    Over a c f (image a c f) := by simp [image, Over]

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
theorem eq_target {f : X ⟶ Y} {g g' : V ⟶ W} (h : Over a c f g) (j : Over a c f g') : g = g' :=
    (cancel_epi a.hom).mp (h.symm.trans j)

omit [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] in
theorem eq_source [F.Faithful] {f f' : X ⟶ Y} {g : V ⟶ W}
    (h : Over a c f g) (j : Over a c f' g) : f = f' :=
    F.map_injective ((cancel_mono c.hom).mp (h.trans j.symm))

theorem mate {p : ExactPairing X X'} {q : ExactPairing V V'}
    {r : ExactPairing Y Y'} {s : ExactPairing W W'}
    (hp : CapOver F p q a b) (hr : CapOver F r s c d)
    {f : X ⟶ Y} {g : V ⟶ W} (h : Over a c f g) :
    Over d b (Pivotal.mate p r f) (Pivotal.mate q s g) := by
  let u := image d b (Pivotal.mate p r f)
  have hu : Over d b (Pivotal.mate p r f) u := image_over _ _ _
  have left := (hu.tensor (Over.id a)).comp ((capOver_iff _ _ _ _).mp hp)
  have right := ((Over.id d).tensor h).comp ((capOver_iff _ _ _ _).mp hr)
  simp only [tensorHom_id, id_tensorHom] at left right
  have slide : Slides q s g u := by
    rw [show Pivotal.mate p r f ▷ X ≫ p.evaluation' = Y' ◁ f ≫ r.evaluation' from Slides.mate p r f] at left
    exact left.eq_target right
  rw [← slide.unique (Slides.mate q s g)]
  exact hu

end Over

namespace Mutual
variable {T P Q : Mutual C} {T' P' Q' : Mutual D}

/-- A strong monoidal functor which identifies the two simple caps in both
orientations identifies the double bend of a splitting vertex. A faithful
functor also reflects equality with that vertex. -/
theorem fixed_over_iff [F.Faithful]
    {t : F.obj T.X ≅ T'.X} {t' : F.obj T.Y ≅ T'.Y}
    {a : F.obj P.X ≅ P'.X} {a' : F.obj P.Y ≅ P'.Y}
    {b : F.obj Q.X ≅ Q'.X} {b' : F.obj Q.Y ≅ Q'.Y}
    (ht : CapOver F T.p T'.p t t') (ht' : CapOver F T.q T'.q t' t)
    (ha : CapOver F P.p P'.p a a') (ha' : CapOver F P.q P'.q a' a)
    (hb : CapOver F Q.p Q'.p b b') (hb' : CapOver F Q.q Q'.q b' b)
    {f : T.X ⟶ P.X ⊗ Q.X} {g : T'.X ⟶ P'.X ⊗ Q'.X} (h : Over t (overTensor F a b) f g) :
    PairedTriple.map T.triple (P.triple.tensor Q.triple) f = f ↔
      PairedTriple.map T'.triple (P'.triple.tensor Q'.triple) g = g := by
  have hm := Over.mate (hb'.tensor ha') ht' (Over.mate ht (ha.tensor hb) h)
  change Over t (overTensor F a b) (PairedTriple.map T.triple (P.triple.tensor Q.triple) f)
    (PairedTriple.map T'.triple (P'.triple.tensor Q'.triple) g) at hm
  constructor
  · intro hf
    rw [hf] at hm
    exact hm.eq_target h
  · intro hg
    rw [hg] at hm
    exact hm.eq_source h

end Mutual

end
end TYSemigroups.Pivotal
