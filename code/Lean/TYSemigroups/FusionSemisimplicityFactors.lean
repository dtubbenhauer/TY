import TYSemigroups.FusionSemisimplicity

/-! # Uniqueness and exactness of the simple-factor multiset

The two competing simple quotients either have isomorphic kernels, or their
kernels meet in the same object with the two quotient labels exchanged.
This proves Jordan–Hölder for the kernel filtrations used in §4E.14. -/
open CategoryTheory CategoryTheory.Limits
namespace TYSemigroups.FusionSemisimplicity
noncomputable section
variable {C L : Type*} [Category C] [Abelian C] {B : L → C}
namespace Factors

theorem ofIso {X Y : C} {s : Multiset L} (F : Factors B X s) (e : Y ≅ X) : Factors B Y s := by
  induction F generalizing Y with
  | zero hX => exact .zero (hX.of_iso e)
  | @step X b t q ep _ ih =>
    exact .step (e.hom ≫ q) inferInstance (ih (kernelIsIsoComp e.hom q))

private def crossLift {X U V : C} (p : X ⟶ U) (q : X ⟶ V) :
    kernel (kernel.ι p ≫ q) ⟶ kernel (kernel.ι q ≫ p) :=
  kernel.lift _ (kernel.lift _ (kernel.ι _ ≫ kernel.ι p) (by simp only [Category.assoc, kernel.condition]))
    (by simp only [← Category.assoc, kernel.lift_ι]; simp)

private def crossIso {X U V : C} (p : X ⟶ U) (q : X ⟶ V) :
    kernel (kernel.ι p ≫ q) ≅ kernel (kernel.ι q ≫ p) where
  hom := crossLift p q
  inv := crossLift q p
  hom_inv_id := by
    apply (cancel_mono (kernel.ι _ ≫ kernel.ι p)).mp
    simp [crossLift]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι _ ≫ kernel.ι q)).mp
    simp [crossLift]

variable [∀ a, Simple (B a)]

/-- Removing any prescribed simple quotient removes one copy of its label. -/
theorem remove_quotient (distinct : ∀ {a b}, (B a ≅ B b) → a = b)
    {X : C} {s : Multiset L} (F : Factors B X s) {a : L} (p : X ⟶ B a) [Epi p] :
    ∃ t, s = a ::ₘ t ∧ Factors B (kernel p) t := by
  induction F generalizing a with
  | zero hX =>
    exfalso
    apply id_nonzero (B a)
    apply (cancel_epi p).mp
    simp [hX.eq_of_src p 0]
  | @step X b t q ep _ ih =>
    by_cases h : kernel.ι q ≫ p = 0
    · let u := Abelian.epiDesc q p h
      have hu : q ≫ u = p := Abelian.comp_epiDesc .. 
      haveI : Epi u := epi_of_epi_fac hu
      have nz : u ≠ 0 := by
        intro hz; apply id_nonzero (B a); apply (cancel_epi u).mp; simp [hz]
      letI := isIso_of_hom_simple nz
      obtain rfl := distinct (asIso u)
      refine ⟨t, rfl, Factors.ofIso ‹Factors B (kernel q) t› ?_⟩
      exact kernelIsoOfEq hu.symm ≪≫ kernelCompMono q u
    · letI := epi_of_nonzero_to_simple h
      obtain ⟨v,hv,Fv⟩ := ih (kernel.ι q ≫ p)
      have h' : kernel.ι p ≫ q ≠ 0 := by
        intro hz
        let u := Abelian.epiDesc p q hz
        have hu : p ≫ u = q := Abelian.comp_epiDesc ..
        haveI : Epi u := epi_of_epi_fac hu
        have nz : u ≠ 0 := by
          intro zz; apply id_nonzero (B b); apply (cancel_epi u).mp; simp [zz]
        letI := isIso_of_hom_simple nz
        apply h
        apply (cancel_mono u).mp
        simp [Category.assoc, hu]
      refine ⟨b ::ₘ v, by rw [hv, Multiset.cons_swap], ?_⟩
      exact .step _ (epi_of_nonzero_to_simple h') (Fv.ofIso (crossIso p q))

/-- Two composition series of the same object have the same labelled factors. -/
theorem unique (distinct : ∀ {a b}, (B a ≅ B b) → a = b)
    {X : C} {s t : Multiset L} (Fs : Factors B X s) (Ft : Factors B X t) : s = t := by
  induction Fs generalizing t with
  | zero hX =>
    cases Ft with
    | zero _ => rfl
    | @step X b l q ep Fq =>
      exfalso; apply id_nonzero (B b); apply (cancel_epi q).mp; simp [hX.eq_of_src q 0]
  | @step X a l q ep _ ih =>
    obtain ⟨v,rfl,H⟩ := Ft.remove_quotient distinct q
    rw [ih H]

/-- Restriction of an epimorphism q to the inverse image of the kernel of p. -/
private def restrictKernel {X Y Z : C} (q : X ⟶ Y) (p : Y ⟶ Z) :
    kernel (q ≫ p) ⟶ kernel p :=
  kernel.lift _ (kernel.ι _ ≫ q) (by simp)

private def comparisonPullback {X Y Z : C} (q : X ⟶ Y) (p : Y ⟶ Z) :
    kernel (q ≫ p) ≅ pullback q (kernel.ι p) where
  hom := pullback.lift (kernel.ι _) (restrictKernel q p) (by simp [restrictKernel])
  inv := kernel.lift _ (pullback.fst _ _) (by rw [← Category.assoc, pullback.condition]; simp)
  hom_inv_id := by apply (cancel_mono (kernel.ι _)).mp; simp [restrictKernel]
  inv_hom_id := by apply pullback.hom_ext
                   · simp
                   · apply (cancel_mono (kernel.ι p)).mp
                     simp [restrictKernel, ← pullback.condition]

private def kernelRestrictionIso {X Y Z : C} (q : X ⟶ Y) (p : Y ⟶ Z) :
    kernel (restrictKernel q p) ≅ kernel q where
  hom := kernel.lift _ (kernel.ι _ ≫ kernel.ι _) (by
    have eq := congrArg (fun x => x ≫ kernel.ι p) (kernel.condition (restrictKernel q p))
    simpa only [Category.assoc, restrictKernel, kernel.lift_ι, zero_comp] using eq)
  inv := kernel.lift _ (kernel.lift _ (kernel.ι q) (by simp)) (by
    apply (cancel_mono (kernel.ι p)).mp
    simp [restrictKernel])
  hom_inv_id := by apply (cancel_mono (kernel.ι _ ≫ kernel.ι (q ≫ p))).mp; simp
  inv_hom_id := by apply (cancel_mono (kernel.ι q)).mp; simp

omit [∀ a, Simple (B a)] in
/-- An exact sequence concatenates its composition factors. -/
theorem extension {X Y : C} {s t : Multiset L} (q : X ⟶ Y) [Epi q]
    (Fk : Factors B (kernel q) s) (Fy : Factors B Y t) : Factors B X (s+t) := by
  induction Fy generalizing X with
  | zero hY =>
    rw [add_zero]
    have hq := hY.eq_of_tgt q 0
    exact Fk.ofIso ((kernelIsoOfEq hq ≪≫ kernelZeroIsoSource).symm)
  | @step Y b l p hp rest ih =>
    let e := comparisonPullback q p
    have eq : e.hom ≫ pullback.snd _ _ = restrictKernel q p := pullback.lift_snd ..
    haveI : Epi (restrictKernel q p) := eq ▸ inferInstanceAs (Epi (e.hom ≫ pullback.snd q (kernel.ι p)))
    rw [Multiset.add_cons]
    exact .step (q ≫ p) inferInstance (ih (restrictKernel q p) (Fk.ofIso (kernelRestrictionIso q p)))

end Factors
end
end TYSemigroups.FusionSemisimplicity
