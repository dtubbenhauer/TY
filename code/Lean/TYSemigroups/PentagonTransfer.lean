import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.EssentialImage

/-! A pentagon can be checked through an essentially surjective strong tensor
functor. This form works for categories with a binary tensor and no unit. -/

open CategoryTheory
namespace TYSemigroups.PentagonTransfer

variable {C D : Type*} [Category C] [Category D]

/-- Operations used to compare two associative tensors before deriving the
pentagon of the target. -/
structure Data (C D : Type*) [Category C] [Category D] where
  source : (C × C) ⥤ C
  target : (D × D) ⥤ D
  eval : C ⥤ D
  α (x y z : C) : source.obj (source.obj (x,y), z) ≅ source.obj (x, source.obj (y,z))
  β (x y z : D) : target.obj (target.obj (x,y), z) ≅ target.obj (x, target.obj (y,z))
  μ (x y : C) : target.obj (eval.obj x, eval.obj y) ≅ eval.obj (source.obj (x,y))
  natural {a b c a' b' c' : D} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    target.map (target.map (f,g),h) ≫ (β a' b' c').hom =
      (β a b c).hom ≫ target.map (f,target.map (g,h))
  tensor_natural {x y x' y' : C} (f : x ⟶ x') (g : y ⟶ y') :
    target.map (eval.map f, eval.map g) ≫ (μ x' y').hom =
      (μ x y).hom ≫ eval.map (source.map (f,g))
  coherent (x y z : C) :
    target.map ((μ x y).hom, 𝟙 (eval.obj z)) ≫ (μ (source.obj (x,y)) z).hom ≫ eval.map (α x y z).hom =
      (β (eval.obj x) (eval.obj y) (eval.obj z)).hom ≫ target.map (𝟙 (eval.obj x), (μ y z).hom) ≫
        (μ x (source.obj (y,z))).hom

variable (P : Data C D)

private structure Matched where
  src : C
  dst : D
  iso : dst ≅ P.eval.obj src

private def join (x y : Matched P) : Matched P where
  src := P.source.obj (x.src,y.src)
  dst := P.target.obj (x.dst,y.dst)
  iso := P.target.mapIso (Iso.prod x.iso y.iso) ≪≫ P.μ x.src y.src

private def Square {x y : Matched P} (f : x.src ⟶ y.src) (g : x.dst ⟶ y.dst) : Prop :=
  g ≫ y.iso.hom = x.iso.hom ≫ P.eval.map f

private theorem Square.id (x : Matched P) : Square P (x := x) (y := x) (𝟙 _) (𝟙 _) := by
  simp [Square]

private theorem Square.comp {x y z : Matched P} {f : x.src ⟶ y.src} {g : x.dst ⟶ y.dst}
    {f' : y.src ⟶ z.src} {g' : y.dst ⟶ z.dst} (h : Square P f g) (h' : Square P f' g') :
    Square P (x := x) (y := z) (f ≫ f') (g ≫ g') := by
  change _ ≫ z.iso.hom = _
  rw [Category.assoc, show g' ≫ z.iso.hom = _ from h', ← Category.assoc,
    show g ≫ y.iso.hom = _ from h, Category.assoc, P.eval.map_comp]

private abbrev pairMap {B : Type*} [Category B] (T : (B × B) ⥤ B)
    {a b c d : B} (f : a ⟶ b) (g : c ⟶ d) :=
  T.map (X := (a,c)) (Y := (b,d)) (f,g)

private theorem both_comp {B : Type*} [Category B] (T : (B × B) ⥤ B)
    {x y z x' y' z' : B} (f : x ⟶ y) (g : x' ⟶ y') (h : y ⟶ z) (i : y' ⟶ z') :
    pairMap T f g ≫ pairMap T h i = pairMap T (f ≫ h) (g ≫ i) :=
  (T.map_comp (X := (x,x')) (Y := (y,y')) (Z := (z,z')) (f,g) (h,i)).symm

private theorem Square.tensor {x y x' y' : Matched P} {f : x.src ⟶ y.src} {g : x.dst ⟶ y.dst}
    {f' : x'.src ⟶ y'.src} {g' : x'.dst ⟶ y'.dst} (h : Square P f g) (h' : Square P f' g') :
    Square P (x := join P x x') (y := join P y y') (P.source.map (f,f')) (P.target.map (g,g')) := by
  change pairMap P.target g g' ≫ pairMap P.target y.iso.hom y'.iso.hom ≫ (P.μ y.src y'.src).hom =
    (pairMap P.target x.iso.hom x'.iso.hom ≫ (P.μ x.src x'.src).hom) ≫ P.eval.map _
  rw [← Category.assoc, both_comp, show g ≫ y.iso.hom = _ from h,
    show g' ≫ y'.iso.hom = _ from h', ← both_comp, Category.assoc, P.tensor_natural, Category.assoc]

private theorem Square.assoc (x y z : Matched P) :
    Square P (x := join P (join P x y) z) (y := join P x (join P y z))
      (P.α x.src y.src z.src).hom (P.β x.dst y.dst z.dst).hom := by
  let F := P.eval
  let T := P.target
  let mXY := (P.μ x.src y.src).hom
  let mYZ := (P.μ y.src z.src).hom
  have l : pairMap T (pairMap T x.iso.hom y.iso.hom ≫ mXY) z.iso.hom =
      pairMap T (pairMap T x.iso.hom y.iso.hom) z.iso.hom ≫ pairMap T mXY (𝟙 _) := by
    rw [both_comp, Category.comp_id]
  have r : pairMap T x.iso.hom (pairMap T y.iso.hom z.iso.hom ≫ mYZ) =
      pairMap T x.iso.hom (pairMap T y.iso.hom z.iso.hom) ≫ pairMap T (𝟙 _) mYZ := by
    rw [both_comp, Category.comp_id]
  change (P.β x.dst y.dst z.dst).hom ≫ pairMap T x.iso.hom (pairMap T y.iso.hom z.iso.hom ≫ mYZ) ≫ _ =
    (pairMap T (pairMap T x.iso.hom y.iso.hom ≫ mXY) z.iso.hom ≫ _) ≫ _
  rw [l, r]
  simp only [Category.assoc]
  have coh := P.coherent x.src y.src z.src
  have nat := P.natural x.iso.hom y.iso.hom z.iso.hom
  dsimp only [join, T, mXY, mYZ, pairMap] at *
  rw [coh, ← Category.assoc, ← nat, Category.assoc]

/-- The target pentagon follows from the source pentagon and the two
comparison laws. Object preimages are used only at the four external leaves. -/
theorem pentagon [P.eval.EssSurj] (sourcePentagon : ∀ w x y z,
      P.source.map ((P.α w x y).hom, 𝟙 z) ≫ (P.α w (P.source.obj (x,y)) z).hom ≫
        P.source.map (𝟙 w, (P.α x y z).hom) =
      (P.α (P.source.obj (w,x)) y z).hom ≫ (P.α w x (P.source.obj (y,z))).hom)
    (w x y z : D) :
    P.target.map ((P.β w x y).hom, 𝟙 z) ≫ (P.β w (P.target.obj (x,y)) z).hom ≫
        P.target.map (𝟙 w, (P.β x y z).hom) =
      (P.β (P.target.obj (w,x)) y z).hom ≫ (P.β w x (P.target.obj (y,z))).hom := by
  let leaf (a : D) : Matched P := ⟨P.eval.objPreimage a,a,(P.eval.objObjPreimageIso a).symm⟩
  let a := leaf w
  let b := leaf x
  let c := leaf y
  let d := leaf z
  let mid := join P b c
  have l := Square.comp P (Square.tensor P (Square.assoc P a b c) (Square.id P d))
    (Square.comp P (Square.assoc P a mid d) (Square.tensor P (Square.id P a) (Square.assoc P b c d)))
  have r := Square.comp P (Square.assoc P (join P a b) c d) (Square.assoc P a b (join P c d))
  unfold Square at l r
  have eq : _ = _ := congrArg
    (fun h => (join P (join P (join P a b) c) d).iso.hom ≫ P.eval.map h)
    (sourcePentagon a.src b.src c.src d.src)
  exact (cancel_mono (join P a (join P b (join P c d))).iso.hom).mp (l.trans (eq.trans r.symm))

end TYSemigroups.PentagonTransfer
