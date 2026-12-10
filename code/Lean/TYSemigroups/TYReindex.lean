import TYSemigroups.TYChannelCoefficients
import TYSemigroups.CategoricalTYExistence

/-! # Relabelling a realization along an isomorphism of its black group

The category and its morphisms stay fixed. The red square uses the
permutation isomorphism on its biproduct of channels.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace TYSemigroups.TYChannels.Realization
noncomputable section
universe c d u w v
variable {A : Type u} {B : Type w} {k : Type v}
    [Group A] [Group B] [Fintype A] [Fintype B] [Field k]
    (N : Realization.{c,d} B k) (f : A ≃* B)

def channelPermutation :
    (⨁ fun a : A => N.strand (some (f a))) ≅ (⨁ fun b : B => N.strand (some b)) :=
  biproduct.whiskerEquiv (g := fun b : B => N.strand (some b)) f.toEquiv (fun _ => Iso.refl _)

def reindex : Realization.{c,d} A k where
  C := N.C
  strand a := N.strand (a.map f)
  simple a := N.simple _
  labels e := Option.map_injective f.injective (N.labels e)
  decomposes X := by
    obtain ⟨n,t,⟨i⟩⟩ := N.decomposes X
    refine ⟨n, fun j => (t j).map f.symm, ⟨i ≪≫ biproduct.mapIso (fun j => eqToIso ?_)⟩⟩
    change N.strand (t j) = N.strand (((t j).map f.symm).map f)
    cases hx : t j <;> simp
  unit := eqToIso (by simp) ≪≫ N.unit
  blackBlack a b := N.blackBlack _ _ ≪≫ eqToIso (by simp)
  blackRed a := N.blackRed _
  redBlack a := N.redBlack _
  redSquare := N.redSquare ≪≫ (channelPermutation N f).symm

local notation "M" => reindex N f
private abbrev p (A' : Type*) [Group A'] [Fintype A'] (D : Realization A' k) :=
  proj D.strand D.blackBlack D.blackRed D.redBlack D.redSquare
private abbrev i (A' : Type*) [Group A'] [Fintype A'] (D : Realization A' k) :=
  incl D.strand D.blackBlack D.blackRed D.redBlack D.redSquare

@[reassoc] theorem permutation_π (a : A) :
    (channelPermutation N f).inv ≫ biproduct.π _ a = biproduct.π _ (f a) := by
  rw [channelPermutation, biproduct.whiskerEquiv_inv_eq_lift]
  exact (biproduct.lift_π (f := fun j : A => N.strand (some (f j)))
    (fun j => biproduct.π (fun b : B => N.strand (some b)) (f j) ≫ 𝟙 _) a).trans (Category.comp_id _)

@[reassoc] theorem ι_permutation (a : A) :
    biproduct.ι _ a ≫ (channelPermutation N f).hom = biproduct.ι (fun b : B => N.strand (some b)) (f a) := by
  simp [channelPermutation, biproduct.whiskerEquiv_hom]

theorem reindex_proj (a b t : Option A) :
    p A M a b t = p B N (a.map f) (b.map f) (t.map f) := by
  classical
  cases a with
  | none =>
    cases b with
    | none =>
      cases t with
      | none => rfl
      | some t => exact Category.assoc _ _ _ |>.trans (congrArg _ (permutation_π N f t))
    | some b => cases t <;> simp [p, proj, singleProj, reindex]
  | some a =>
    cases b with
    | none => cases t <;> simp [p, proj, singleProj, reindex]
    | some b =>
      cases t with
      | none => simp [p, proj, singleProj, reindex]
      | some t =>
        by_cases h : a*b=t
        · subst t
          simp [p, proj, singleProj, reindex, map_mul]
        · have h' : f a * f b ≠ f t := fun z => h (f.injective ((f.map_mul _ _).trans z))
          simp [p, proj, singleProj, reindex, h, h']

theorem reindex_incl (a b t : Option A) :
    i A M a b t = i B N (a.map f) (b.map f) (t.map f) := by
  classical
  cases a with
  | none =>
    cases b with
    | none =>
      cases t with
      | none => rfl
      | some t => exact ι_permutation_assoc N f t N.redSquare.inv
    | some b => cases t <;> simp [i, incl, singleIncl, reindex]
  | some a =>
    cases b with
    | none => cases t <;> simp [i, incl, singleIncl, reindex]
    | some b =>
      cases t with
      | none => simp [i, incl, singleIncl, reindex]
      | some t =>
        by_cases h : a*b=t
        · subst t
          simp [i, incl, singleIncl, reindex, map_mul]
        · have h' : f a * f b ≠ f t := fun z => h (f.injective ((f.map_mul _ _).trans z))
          simp [i, incl, singleIncl, reindex, h, h']

/-- The scalar of every closed associator channel is preserved by relabelling,
including the zero contractions at inadmissible boundaries. -/
theorem raw_entry_reindex [IsAlgClosed k] (a b c t l r : Option A) :
    (raw (k:=k) (M).strand (M).blackBlack (M).blackRed (M).redBlack (M).redSquare (M).labels).entry a b c t l r =
    (raw (k:=k) N.strand N.blackBlack N.blackRed N.redBlack N.redSquare N.labels).entry
      (a.map f) (b.map f) (c.map f) (t.map f) (l.map f) (r.map f) := by
  rw [raw_entry, raw_entry]
  apply smul_left_injective k (id_nonzero (N.strand (t.map f)))
  change _ • 𝟙 ((M).strand t) = _ • 𝟙 (N.strand (t.map f))
  rw [ChannelAssociator.entry_eq, ChannelAssociator.entry_eq]
  unfold ChannelAssociator.splittingLeft ChannelAssociator.fusionRight
  simp only [reindex_proj N f, reindex_incl N f]
  rfl
end
end TYSemigroups.TYChannels.Realization
