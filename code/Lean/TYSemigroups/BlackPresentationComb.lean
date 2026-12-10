import TYSemigroups.BlackPresentation

/-! # Confluence of multiplication paths

For each elementary merge we move its vertex past the left comb. The
induction has exactly the adjacent and disjoint cases of the presentation.
A split follows from the inverse property. -/
namespace TYSemigroups.BlackPresentation
open CategoryTheory
universe u
variable {S : Type u} [Semigroup S]

theorem Word.prod_pre (a : S) (w : Word S) : (w.pre a).prod = a * w.prod := by
  rcases w with ⟨b,z⟩
  change z.foldl (· * ·) (a*b) = a * z.foldl (· * ·) b
  induction z generalizing b with
  | nil => rfl
  | cons c l ih => simpa only [List.foldl_cons, mul_assoc] using ih (b*c)

theorem Merge.prod_eq {U V : Word S} (m : Merge U V) : U.prod = V.prod := by
  induction m with
  | first => rfl
  | under a h ih => simp only [Word.prod_pre, ih]

theorem Edge.prod_eq {U V : Word S} (m : Edge U V) : U.prod = V.prod := by
  cases m with | down h => exact h.prod_eq | up h => exact h.prod_eq.symm

theorem Walk.prod_eq {U V : Word S} (p : Walk U V) : U.prod = V.prod := by
  induction p with | nil => rfl | cons e t ih => exact e.prod_eq.trans ih

def comb : (a : S) → (z : List S) → (⟨a,z⟩ : Word S) ≅ Word.one (Word.prod ⟨a,z⟩)
  | _,[] => Iso.refl _
  | a,b::z => (Merge.first a b z).iso ≪≫ comb (a*b) z

def combTo (w : Word S) (t : S) (h : w.prod = t) : w ≅ Word.one t :=
  comb w.head w.tail ≪≫ eqToIso (congrArg Word.one h)

theorem comb_step (a b : S) (z : List S) (t : S) (h : (⟨a,b::z⟩ : Word S).prod = t) :
    (combTo ⟨a,b::z⟩ t h).hom = (Merge.first a b z).iso.hom ≫ (combTo ⟨a*b,z⟩ t h).hom := by
  simp [combTo,comb]

private theorem transport_comb {U V : Word S} (h : U = V) (t : S) (p : U.prod = t) (q : V.prod = t) :
    eqToHom h ≫ (combTo V t q).hom = (combTo U t p).hom := by subst V; simp

theorem overlap_hom (a b c : S) (z : List S) :
    (Merge.first a b (c::z)).iso.hom ≫ (Merge.first (a*b) c z).iso.hom ≫ eqToHom (leftAssoc a b c z) =
      (Merge.under a (.first b c z)).iso.hom ≫ (Merge.first a (b*c) z).iso.hom := by
  have h := @Quotient.sound _ (setoid _ _) _ _ (.localMove (.overlap a b c z) : Related _ _)
  change Route.ofWalk _ = Route.ofWalk _ at h
  simpa only [ofWalk_append, ofWalk_transport, Category.assoc] using h

theorem disjoint_hom {U V : Word S} (a b : S) (m : Merge U V) :
    (Merge.first a b (U.head::U.tail)).iso.hom ≫ (m.under (a*b)).iso.hom =
    ((m.under b).under a).iso.hom ≫ (Merge.first a b (V.head::V.tail)).iso.hom :=
  Quotient.sound (.localMove (.disjoint a b m) : Related _ _)

private theorem pre_comb {U V : Word S} (m : Merge U V) (a : S) (t : S)
    (p : (U.pre a).prod = t) (q : (V.pre a).prod = t) :
    (m.under a).iso.hom ≫ (combTo (V.pre a) t q).hom = (combTo (U.pre a) t p).hom := by
  induction m generalizing a with
  | first b c z =>
    change _ ≫ (combTo ⟨a,(b*c)::z⟩ t q).hom = (combTo ⟨a,b::c::z⟩ t p).hom
    rw [comb_step, comb_step, comb_step (a*b), ← Category.assoc, ← overlap_hom]
    simp only [Category.assoc]
    exact congrArg ((Merge.first a b (c::z)).iso.hom ≫ ·) (congrArg ((Merge.first (a*b) c z).iso.hom ≫ ·)
      (transport_comb (leftAssoc a b c z) t p q))
  | @under U V b m ih =>
    change _ ≫ (combTo ⟨a,b::V.head::V.tail⟩ t q).hom =
      (combTo ⟨a,b::U.head::U.tail⟩ t p).hom
    rw [comb_step a b (V.head::V.tail), comb_step a b (U.head::U.tail), ← Category.assoc, ← disjoint_hom, Category.assoc]
    exact congrArg ((Merge.first a b (U.head::U.tail)).iso.hom ≫ ·) (ih (a*b) p q)

theorem merge_comb {U V : Word S} (m : Merge U V) (t : S) (p : U.prod = t) (q : V.prod = t) :
    m.iso.hom ≫ (combTo V t q).hom = (combTo U t p).hom := by
  cases m with
  | first => exact (comb_step ..).symm
  | under a m => exact pre_comb m a t p q

theorem walk_comb {U V : Word S} (m : Walk U V) (t : S) (p : U.prod = t) (q : V.prod = t) :
    (Route.ofWalk m : U ⟶ V) ≫ (combTo V t q).hom = (combTo U t p).hom := by
  induction m with
  | nil => exact Category.id_comp _
  | @cons U V W e r ih =>
    have hg : V.prod = t := r.prod_eq.trans q
    change (@CategoryStruct.comp (Word S) _ U V W (Route.ofWalk (Walk.atom e)) (Route.ofWalk r)) ≫ _ = _
    rw [Category.assoc, ih hg q]
    cases e with
    | down m => exact merge_comb m t p hg
    | up m => exact (m.iso.inv_comp_eq).mpr (merge_comb m t hg p).symm

instance allRoutesEqual (U V : Word S) : Subsingleton (Route U V) where
  allEq a b := Quotient.inductionOn₂ a b (fun p q => (cancel_mono (combTo V V.prod rfl).hom).mp
    ((walk_comb p _ p.prod_eq rfl).trans (walk_comb q _ q.prod_eq rfl).symm))

theorem nonempty_route_iff (U V : Word S) : Nonempty (Route U V) ↔ U.prod = V.prod := by
  constructor
  · rintro ⟨p⟩; exact Quotient.inductionOn p Walk.prod_eq
  · intro h; exact ⟨(combTo U V.prod h).hom ≫ (combTo V V.prod rfl).inv⟩

end TYSemigroups.BlackPresentation
