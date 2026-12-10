import TYSemigroups.MixedVertices
import TYSemigroups.RedSites

/-! Tensor a two-red endomorphism with a black identity, then absorb that
black strand into the right red. The defining red-red-black recoupling
determines the image of every channel projector. -/
open CategoryTheory

namespace TYSemigroups.Diagram.BlackStrand

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    {I : GroupIdeal A S} (R : Relations I k)

private abbrev m : Word S := .one none
private abbrev black (s : S) : Word S := .one (some s)
local notation "obj" => Object.mk (R := R)

/-- Reassociate `(mm)s` and absorb the rightmost black strand. The inverse
inserts the generating red-black splitting. -/
noncomputable def absorption (s : S) :
    obj ((RedSites.word 0).append (black s)) ≅ obj (RedSites.word 0) :=
  (wordSemigroupal R).assocIso (obj m) (obj m) (obj (black s)) ≪≫
    diagramTensorIso R (Iso.refl (obj m)) (redBlackIso R s)

private theorem absorption_hom (s : S) :
    (absorption R s).hom = tensorQ R (ofRaw R (Raw.id m)) (redBlackIso R s).hom := by
  change 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

private noncomputable def whisker (s : S) {U V : Word S} (f : Hom R U V) :
    Hom R (U.append (black s)) (V.append (black s)) :=
  tensorQ R f (ofRaw R (Raw.id (black s)))

private theorem whisker_comp (s : S) {U V W : Word S} (f : Hom R U V) (g : Hom R V W) :
    whisker R s (compQ R f g) = compQ R (whisker R s f) (whisker R s g) := by
  unfold whisker
  rw [← tensorQ_interchange, compQ_id_left]

private noncomputable def conjugate {X Y : Object R} (v : X ≅ Y) :
    End X →ₐ[k] End Y :=
  AlgHom.ofLinearMap
    ((CategoryTheory.Linear.leftComp k Y v.inv).comp (CategoryTheory.Linear.rightComp k X v.hom))
    (by change v.inv ≫ 𝟙 X ≫ v.hom = 𝟙 Y; simp)
    (fun f g => by
      change v.inv ≫ (g ≫ f) ≫ v.hom = (v.inv ≫ g ≫ v.hom) ≫ v.inv ≫ f ≫ v.hom
      simp only [Category.assoc, Iso.hom_inv_id_assoc])

private noncomputable abbrev channel (a : A) := ThreeRedTrees.redChannels (I := I) a
private noncomputable abbrev projection (a : A) :=
  ofRaw R (Raw.proj none none (channel (I := I) a))
private noncomputable abbrev inclusion (a : A) :=
  ofRaw R (Raw.incl none none (channel (I := I) a))

private theorem binary_projection_of_ne {a b : A} (h : a ≠ b) :
    compQ R (RedSites.binary R a) (projection R b) = 0 := by
  change compQ R (compQ R (projection R a) (inclusion R a)) (projection R b) = _
  rw [compQ_assoc, vertex_orthogonal R _ _ _ _ (fun he => h (ThreeRedTrees.redChannels.injective he))]
  simp

variable (I) (χ : TYBicharacter A k) (τ : k)
local notation "D" => globalRelations I χ τ

/-- The algebra map `f ↦ V_s (f ⊗ id_s) V_s⁻¹` between actual two-red
endomorphisms. In Lean's categorical notation the splitting comes first. -/
noncomputable def transport (s : S) : RedSites.B D 0 →ₐ[k] RedSites.B D 0 :=
  (conjugate D (absorption D s)).comp (RedSites.tensorRight D _ (black s))

theorem transport_apply (s : S) (f : RedSites.B D 0) :
    transport I χ τ s f =
      compQ D (absorption D s).inv
        (compQ D (tensorQ D f (ofRaw D (Raw.id (black s)))) (absorption D s).hom) := rfl

/-- Fusing the total channel `b` after absorption factors through the
intermediate red-red channel `b * (φ s)⁻¹`, by the defining mmb relation. -/
private theorem projection_after_absorption (s : S) (b : A) :
    ∃ q : Hom D ((black (I.incl (b * (I.retraction s)⁻¹))).append (black s))
        (black (I.incl b)),
      compQ D (absorption D s).hom (projection D b) =
        compQ D (whisker D s (projection D (b * (I.retraction s)⁻¹))) q := by
  classical
  have hb : I.incl (b * (I.retraction s)⁻¹) * s = I.incl b := by
    rw [← I.incl_mul_retraction, inv_mul_cancel_right]
  let t : outputs I (some (I.incl (b * (I.retraction s)⁻¹))) (some s) :=
    ⟨some (I.incl b), by
      have eq : ∀ u v w : S, some w ∈ outputs I (some u) (some v) ↔ w = u * v := by
        intro u v w; simp [outputs, FusionRules.simple]
      exact (eq _ _ _).mpr hb.symm⟩
  refine ⟨ofRaw D (Raw.proj _ _ t), ?_⟩
  rw [absorption_hom]
  let rb : outputs I none (some s) := ⟨none, by simp [outputs, FusionRules.simple]⟩
  have split : (redBlackIso D s).hom = ofRaw D (.proj none (some s) rb) := rfl
  rw [split]
  simp only [whisker, projection, tensorQ_ofRaw, compQ_ofRaw]
  exact (recoupling_eq I χ τ (.mmb s b)).symm

private theorem binary_transport_off (s : S) {a b : A} (h : b ≠ a * I.retraction s) :
    RedSites.binary D b * transport I χ τ s (RedSites.binary D a) = 0 := by
  let c := b * (I.retraction s)⁻¹
  let V := absorption D s
  obtain ⟨q, hq⟩ := projection_after_absorption I χ τ s b
  have hne : a ≠ c := by
    intro he
    apply h
    rw [he]
    simp [c]
  change compQ D (compQ D V.inv (compQ D (whisker D s (RedSites.binary D a)) V.hom))
    (compQ D (projection D b) (inclusion D b)) = 0
  calc
    _ = compQ D V.inv (compQ D (whisker D s (RedSites.binary D a))
        (compQ D (compQ D V.hom (projection D b)) (inclusion D b))) := by
      simp only [compQ_assoc]
      rfl
    _ = compQ D V.inv (compQ D (whisker D s (compQ D (RedSites.binary D a) (projection D c)))
        (compQ D q (inclusion D b))) := by
      rw [hq, whisker_comp]
      simp only [compQ_assoc]
      exact congrArg (fun z => compQ D V.inv (compQ D (whisker D s (RedSites.binary D a)) z))
        (compQ_assoc D (whisker D s (projection D c)) q (inclusion D b))
    _ = 0 := by rw [binary_projection_of_ne D hne]; simp [whisker]

/-- Absorption translates the channel label by the group-ideal retraction.
This follows in the presented category for arbitrary recoupling scalar τ,
without assuming a braiding, an ambient identity, or finite S. -/
theorem transport_binary (s : S) (a : A) :
    transport I χ τ s (RedSites.binary D a) =
      RedSites.binary D (a * I.retraction s) := by
  classical
  let b := a * I.retraction s
  let F := transport I χ τ s
  have hc : ∑ x : A, RedSites.binary D x = 1 := ThreeRedTrees.binary_complete D
  have ht : ∑ x : A, F (RedSites.binary D x) = 1 := by rw [← map_sum, hc, map_one]
  calc
    F (RedSites.binary D a) = (∑ y : A, RedSites.binary D y) * F (RedSites.binary D a) := by rw [hc, one_mul]
    _ = RedSites.binary D b * F (RedSites.binary D a) := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_single b
        (fun y _ hy => binary_transport_off I χ τ s hy) (by simp)
    _ = RedSites.binary D b * (∑ x : A, F (RedSites.binary D x)) := by
      rw [Finset.mul_sum]
      symm
      apply Finset.sum_eq_single a
      · intro x _ hx
        exact binary_transport_off I χ τ s (fun he => hx (mul_right_cancel he.symm))
      · simp
    _ = RedSites.binary D b := by rw [ht, mul_one]

end TYSemigroups.Diagram.BlackStrand
