import TYSemigroups.BraidingTransport

/-! Balancing of a fixed braiding is a condition on arbitrary natural
automorphisms of the identity. It is invariant under a strong semigroupal
equivalence, including when the categories have no tensor unit. -/

open CategoryTheory
namespace TYSemigroups.Semigroupal

variable {C D : Type*} [Category C] [Category D] {P : Semigroupal C} {Q : Semigroupal D}

/-- Equation (8D.1), in traversal order. -/
def IsBalancing (c : P.Braiding) (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  ∀ X Y, θ.hom.app (P.tensor X Y) =
    P.tensorMap (θ.hom.app X) (θ.hom.app Y) ≫ (c.app X Y).hom ≫ (c.app Y X).hom

abbrev Balance (c : P.Braiding) := {θ : 𝟭 C ≅ 𝟭 C // IsBalancing c θ}

variable (E : P.Equivalence Q)
local notation "F" => E.underlying.functor
local notation "μ" => E.comparison.μ

/-- Pull every component of an identity automorphism back by full faithfulness. -/
noncomputable def Equivalence.pullIdentityAut (θ : 𝟭 D ≅ 𝟭 D) : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => (F).preimageIso (θ.app ((F).obj X))) (fun {X Y} f => by
    apply (F).map_injective
    simpa using θ.hom.naturality ((F).map f))

@[simp] theorem Equivalence.map_pullIdentityAut_app (θ : 𝟭 D ≅ 𝟭 D) (X : C) :
    (F).map ((E.pullIdentityAut θ).hom.app X) = θ.hom.app ((F).obj X) := (F).map_preimage _

private theorem pullAut_twice {U V : Type*} [Category U] [Category V]
    {P₀ : Semigroupal U} {Q₀ : Semigroupal V}
    (e : P₀.Equivalence Q₀) (f : Q₀.Equivalence P₀)
    (u : 𝟭 U ≅ e.underlying.functor ⋙ f.underlying.functor) (θ : 𝟭 U ≅ 𝟭 U) :
    e.pullIdentityAut (f.pullIdentityAut θ) = θ := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply e.underlying.functor.map_injective
  apply f.underlying.functor.map_injective
  rw [Equivalence.map_pullIdentityAut_app, Equivalence.map_pullIdentityAut_app]
  apply (cancel_epi (u.hom.app X)).mp
  exact (θ.hom.naturality (u.hom.app X)).trans (u.hom.naturality (θ.hom.app X))

noncomputable def Equivalence.identityAutEquiv : (𝟭 D ≅ 𝟭 D) ≃ (𝟭 C ≅ 𝟭 C) where
  toFun := E.pullIdentityAut
  invFun := E.backward.pullIdentityAut
  left_inv := pullAut_twice E.backward E E.underlying.counitIso.symm
  right_inv := pullAut_twice E E.backward E.underlying.unitIso

theorem Equivalence.isBalancing_pull (c : Q.Braiding) (θ : 𝟭 D ≅ 𝟭 D)
    (h : IsBalancing c θ) : IsBalancing (E.braidingEquiv c) (E.pullIdentityAut θ) := by
  intro X Y
  apply (F).map_injective
  apply (cancel_epi (μ X Y).hom).mp
  simp only [Functor.map_comp, Equivalence.map_pullIdentityAut_app]
  have n := θ.hom.naturality ((μ X Y).hom)
  simp only [Functor.id_map] at n
  rw [n, h, ← Category.assoc _ ((F).map (P.tensorMap _ _)), E.comparison.natural]
  simp only [Category.assoc, Equivalence.map_pullIdentityAut_app]
  change _ = Q.tensorMap _ _ ≫ (μ X Y).hom ≫ (F).map ((E.pullCrossing c.toCrossing).app X Y).hom ≫
    (F).map ((E.pullCrossing c.toCrossing).app Y X).hom
  rw [E.pull_app_assoc, E.pull_app]

/-- Balancings on the target and its pulled-back braiding correspond on the nose. -/
noncomputable def Equivalence.balanceEquiv (c : Q.Braiding) :
    Balance c ≃ Balance (E.braidingEquiv c) where
  toFun θ := ⟨E.pullIdentityAut θ.val, E.isBalancing_pull c _ θ.property⟩
  invFun θ := ⟨E.backward.pullIdentityAut θ.val, by
    have h := E.backward.isBalancing_pull (E.braidingEquiv c) θ.val θ.property
    change IsBalancing (E.braidingEquiv.symm (E.braidingEquiv c)) _ at h
    simpa only [Equiv.symm_apply_apply] using h⟩
  left_inv θ := Subtype.ext (E.identityAutEquiv.left_inv θ.val)
  right_inv θ := Subtype.ext (E.identityAutEquiv.right_inv θ.val)

@[simp] theorem Equivalence.map_balanceEquiv_app (c : Q.Braiding) (θ : Balance c) (X : C) :
    (F).map ((E.balanceEquiv c θ).val.hom.app X) = θ.val.hom.app ((F).obj X) :=
  E.map_pullIdentityAut_app θ.val X

end TYSemigroups.Semigroupal
