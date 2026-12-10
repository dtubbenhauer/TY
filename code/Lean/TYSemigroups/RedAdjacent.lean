import TYSemigroups.ThreeRedSiteAction
import TYSemigroups.RedSites

/-! The adjacent relation is local on three red strands. On a splitting
column the right operator shifts the argument of the left character.
Whiskering this equality uses only nonempty words and the planar laws. -/

open CategoryTheory
namespace TYSemigroups.Diagram.RedSites

open ThreeRedTrees

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]
    (I : GroupIdeal A S) (χ : TYBicharacter A k) {τ : k}
    (hτ : (Fintype.card A : k) * τ ^ 2 = 1)
local notation "D" => globalRelations I χ τ
local notation "idM" => ofRaw D (Raw.id (red (S := S)))

private theorem ext_three {f g : B D 1}
    (h : ∀ a, compQ D (IL D a) f = compQ D (IL D a) g) : f = g := by
  have expand (v : B D 1) : v = ∑ a, compQ D (PL D a) (compQ D (IL D a) v) := by
    calc
      v = compQ D (ofRaw D (Raw.id triple)) v := (compQ_id_left ..).symm
      _ = _ := by rw [← (show ∑ a, compQ D (PL D a) (IL D a) = ofRaw D (Raw.id triple) from completeL D)]; simp only [map_sum, LinearMap.sum_apply, compQ_assoc]
  rw [expand f, expand g]
  simp_rw [h]

include hτ in
/-- The inverse bicharacter in (6C.3), as an equality of diagrams. -/
theorem adjacent_three (x y : A) :
    let L : B D 1 := tensorQ D (u D χ 0 0 x) idM
    let R : B D 1 := tensorQ D idM (u D χ 0 0 y)
    (L : B D 1) * R = (χ.value x y)⁻¹ • ((R : B D 1) * L) := by
  dsimp only
  apply ext_three I χ
  intro a
  let L : Hom D triple triple := tensorQ D (∑ b, χ.value x b • binaryProjector D b) idM
  let R : Hom D triple triple := tensorQ D idM (∑ b, χ.value y b • binaryProjector D b)
  have hr (a : A) : compQ D (IL D a) R = IL D (y⁻¹ * a) := IL_right_fourier I χ hτ y a
  have hl (a : A) : compQ D (IL D a) L = χ.value x a • IL D a := IL_left_fourier I χ x a
  change compQ D (IL D a) (compQ D R L) = compQ D (IL D a) ((χ.value x y)⁻¹ • compQ D L R)
  rw [map_smul, ← compQ_assoc D (IL D a) R L, ← compQ_assoc D (IL D a) L R, hr, hl, hl]
  simp only [map_smul, LinearMap.smul_apply, hr, smul_smul]
  rw [χ.value_mul_right, χ.value_symm x y⁻¹, χ.value_inv_left, χ.value_symm y x]

section Padding

variable {I} (R : Relations I k)

/-- Place a three-strand endomorphism after a positive prefix. -/
noncomputable def padTriple (d : ℕ) : B R 1 →ₐ[k] B R (d+2) :=
  (castEnd R (show (Word.redPower (S := S) (d+1) (by omega)).append triple = word (d+2)
      from (append_redPower (by omega : 0 < d+1) (by decide : 0 < 3)).trans
        (by congr 1))).comp (tensorLeft R _ _)

private theorem cast_tensor_assoc {U V W X Y Z : Word S} (a : EndWord R U)
    (b : EndWord R V) (c : EndWord R W) (h : U.append V = X) (h' : V.append W = Y)
    (l : X.append W = Z) (r : U.append Y = Z) :
    castEnd R l (tensorQ R (castEnd R h (tensorQ R a b)) c) =
      castEnd R r (tensorQ R a (castEnd R h' (tensorQ R b c))) := by
  cases h
  cases h'
  cases r
  rw [castEnd_apply]; exact tensorQ_assoc a b c

private theorem left_last (d : ℕ) (f : B R 0) :
    extend R (d+1) (atEnd R d f) = padTriple R d (tensorQ R f (ofRaw R (Raw.id red))) := by
  apply cast_tensor_assoc R (ofRaw R (Raw.id _)) f (ofRaw R (Raw.id _))
  rfl

private theorem right_last (d : ℕ) (f : B R 0) :
    atEnd R (d+1) f = padTriple R d (tensorQ R (ofRaw R (Raw.id red)) f) := by
  let U := Word.redPower (S := S) (d+1) (by omega)
  let h : U.append (red (S := S)) = Word.redPower (d+2) (by omega) :=
    append_redPower (by omega) (by decide : 0 < 1)
  have h' : ofRaw R (Raw.id (Word.redPower (d+2) (by omega))) =
      castEnd R h (tensorQ R (ofRaw R (Raw.id U)) (ofRaw R (Raw.id red))) := by
    change (1 : EndWord R _) = castEnd R h (tensorRight R U red 1)
    rw [map_one, map_one]
  unfold atEnd
  simp only [AlgHom.comp_apply]
  change castEnd R _ (tensorQ R (ofRaw R (Raw.id _)) f) = _
  rw [h']
  apply cast_tensor_assoc
  rfl

end Padding

include hτ in
/-- Relation (6C.3) for any two adjacent sites, with standard endomorphism-algebra multiplication. -/
theorem u_adjacent (d : ℕ) (i j : Fin (d+1)) (h : i.val+1=j.val) (x y : A) :
    u D χ d i x * u D χ d j y = (χ.value x y)⁻¹ • (u D χ d j y * u D χ d i x) := by
  induction d with
  | zero => omega
  | succ d ih =>
    induction j using Fin.lastCases with
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp only [Fin.val_last, Fin.coe_castSucc] at h; omega
      | cast i =>
        simpa only [u_castSucc, map_mul, map_smul] using congrArg (extend D d) (ih i j h)
    | last =>
      have hi : i = (Fin.last d).castSucc := Fin.ext (by simp at h ⊢; omega)
      subst i
      cases d with
      | zero =>
        rw [u_castSucc, u_last]
        exact adjacent_three I χ hτ x y
      | succ d =>
        rw [u_castSucc, u_last, u_last, left_last, right_last]
        simpa only [map_mul, map_smul] using congrArg (padTriple D d) (adjacent_three I χ hτ x y)

end TYSemigroups.Diagram.RedSites
