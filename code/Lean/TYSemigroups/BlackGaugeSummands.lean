import TYSemigroups.BlackGaugeClassification
import TYSemigroups.BlackGradedComparison

/-! A finite sum has one summand iff its identity is nonzero and every
endomorphism is scalar. This test is invariant under a linear equivalence. -/
open CategoryTheory
namespace TYSemigroups.BlackGraded.Gauge
variable {S T k : Type*} [Field k]

private theorem zero_entry (M : Space S k) (i j : M.ι) : ((0 : End M) i j).val = 0 := rfl

theorem one_summand_iff (M : Space S k) :
    Nonempty (Unique M.ι) ↔ (𝟙 M : End M) ≠ 0 ∧ ∀ f : End M, ∃ c : k, f = c • 𝟙 M := by
  classical
  constructor
  · rintro ⟨u⟩
    letI := u
    constructor
    · intro h
      have hh := congrArg (fun f : End M => (f default default).val) h
      exact (one_ne_zero : (1:k) ≠ 0) (by simpa only [Mat_.id_apply_self,Line.scalar_id,zero_entry] using hh)
    · intro f
      use (f default default).val
      apply Mat_.hom_ext
      intro i j
      obtain rfl : i = default := Subsingleton.elim _ _
      obtain rfl : j = default := Subsingleton.elim _ _
      apply Subtype.ext
      change _ = _ * ((𝟙 M) default default).val
      simp [Mat_.id_apply_self]
  · rintro ⟨hid,h⟩
    have ne : Nonempty M.ι := by
      apply Classical.byContradiction
      intro hn
      apply hid
      apply Mat_.hom_ext
      intro i
      exact (hn ⟨i⟩).elim
    obtain ⟨i⟩ := ne
    refine ⟨⟨⟨i⟩, fun j => ?_⟩⟩
    apply Classical.byContradiction
    intro hj
    change j ≠ i at hj
    let p : End M := fun a b => if a = i then (𝟙 M) a b else 0
    obtain ⟨c,hc⟩ := h p
    have at_i := congrArg (fun f : End M => (f i i).val) hc
    have at_j := congrArg (fun f : End M => (f j j).val) hc
    change (p i i).val = c * ((𝟙 M) i i).val at at_i
    change (p j j).val = c * ((𝟙 M) j j).val at at_j
    simp [p, hj] at at_i at_j
    exact one_ne_zero (at_i.trans at_j.symm)

theorem one_summand_map (F : Space S k ⥤ Space T k) [F.Full] [F.Faithful] [F.Additive]
    [F.Linear k] {M : Space S k} (hm : Nonempty (Unique M.ι)) :
    Nonempty (Unique (F.obj M).ι) := by
  obtain ⟨hid, hs⟩ := (one_summand_iff M).mp hm
  apply (one_summand_iff _).mpr
  constructor
  · intro h
    apply hid
    apply F.map_injective
    simpa using h
  · intro f
    obtain ⟨g,rfl⟩ := F.map_surjective f
    obtain ⟨c, rfl⟩ := hs g
    exact ⟨c, by simp⟩

theorem comp_entry {X Y Z : Space S k} [Unique Y.ι]
    (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (j : Y.ι) (l : Z.ι) :
    ((f ≫ g) i l).val = (f i j).val * (g j l).val := by
  have hj : j = default := Subsingleton.elim _ _
  subst j
  simp only [Mat_.comp_apply, Fintype.sum_unique, Line.scalar_comp]

def singletonIsoScalar {X Y : Space S k} [Unique X.ι] [Unique Y.ι]
    (u : X ≅ Y) (i : X.ι) (j : Y.ι) : kˣ where
  val := (u.hom i j).val
  inv := (u.inv j i).val
  val_inv := by rw [← comp_entry u.hom u.inv i j i, u.hom_inv_id, Mat_.id_apply_self, Line.scalar_id]
  inv_val := by rw [← comp_entry u.inv u.hom j i j, u.inv_hom_id, Mat_.id_apply_self, Line.scalar_id]

theorem degree_eq_of_singleton_iso {X Y : Space S k} [Unique X.ι] [Unique Y.ι]
    (u : X ≅ Y) (i : X.ι) (j : Y.ι) : (X.X i).degree = (Y.X j).degree := by
  by_contra hn
  exact (singletonIsoScalar u i j).ne_zero ((u.hom i j).property hn)

end TYSemigroups.BlackGraded.Gauge
