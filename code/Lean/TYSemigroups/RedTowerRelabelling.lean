import TYSemigroups.RedSites
import TYSemigroups.IdealRelabelling

/-! Relabelling a red tower commutes with appending a red strand and placing
the last binary projector. The boundary transports use positive words. -/
open CategoryTheory
namespace TYSemigroups.Diagram.RedSites
open IdealRelabelling
variable {A S T k : Type*} [CommGroup A] [Semigroup S] [Semigroup T]
    [Fintype A] [Field k] [Fintype T]
    {I : GroupIdeal A S} {J : GroupIdeal A T} (F : IdealRelabelling I J)
    (χ : TYBicharacter A k) {τ : k} [hn : Fact ((Fintype.card A : k)*τ^2=1)]
local notation "D" => globalRelations I χ τ
local notation "D'" => globalRelations J χ τ
local notation "H" => hn.out

private noncomputable def relabelEnd {U : Word S} {U' : Word T} (h : F.word U = U')
    (f : EndWord D U) : EndWord D' U' :=
  castEnd D' h (F.mapHom χ τ H U U f)

private theorem relabelEnd_id {U : Word S} {U' : Word T} (h : F.word U = U') :
    relabelEnd F χ (τ := τ) h 1 = 1 := by
  subst U'
  exact (F.functor χ τ H).map_id ⟨U⟩

private theorem relabelEnd_mul {U : Word S} {U' : Word T} (h : F.word U = U') (f g : EndWord D U) :
    relabelEnd F χ h (f*g) = relabelEnd F χ h f * relabelEnd F χ h g := by
  subst U'
  exact (F.functor χ τ H).map_comp (X := ⟨U⟩) (Y := ⟨U⟩) (Z := ⟨U⟩) g f

omit [Fintype T] hn in
private theorem cast_back {U V : Word T} (h : U = V) (f : EndWord D' V) :
    castEnd D' h (castQ h.symm h.symm f) = f := by cases h; rfl

private theorem relabelEnd_tensor {U V W : Word S} {X Y Z : Word T}
    (hW : U.append V = W) (hZ : X.append Y = Z)
    (hu : F.word U = X) (hv : F.word V = Y) (hw : F.word W = Z)
    (f : EndWord D U) (g : EndWord D V) :
    relabelEnd F χ hw (castEnd D hW (tensorQ D f g)) =
      castEnd D' hZ (tensorQ D' (relabelEnd F χ hu f) (relabelEnd F χ hv g)) := by
  subst W; subst Z; subst X; subst Y
  change castEnd D' (F.append U V) (F.mapHom χ τ H _ _ (tensorQ D f g)) = _
  rw [F.map_tensor, cast_back]
  rfl

omit [Fintype A] [Fintype T] in
private theorem mapPower (n : ℕ) (hn' : 0<n) :
    F.word (Word.redPower n hn') = Word.redPower n hn' := by
  simp [IdealRelabelling.word, Word.redPower, IdealRelabelling.lbl]

/-- The induced map of diagram endomorphisms on a given pure-red boundary. -/
noncomputable def redRelabel (n : ℕ) (hn' : 0<n) (f : EndWord D (Word.redPower n hn')) :
    EndWord D' (Word.redPower n hn') := relabelEnd F χ (mapPower F n hn') f

@[simp] theorem redRelabel_mul (n : ℕ) (p : 0<n) (f g : EndWord D (Word.redPower n p)) :
    redRelabel F χ n p (f*g) = redRelabel F χ n p f * redRelabel F χ n p g :=
  relabelEnd_mul F χ _ _ _

@[simp] theorem redRelabel_extend (d : ℕ) (f : B D d) :
    redRelabel F χ (d+3) (by omega) (extend D d f) =
      extend D' d (redRelabel F χ (d+2) (by omega) f) := by
  have e := relabelEnd_tensor F χ (extendWord d) (extendWord d)
    (mapPower F (d+2) (by omega)) (mapPower F 1 (by decide)) (mapPower F (d+3) (by omega))
    f (1 : EndWord D (Word.one none))
  rw [relabelEnd_id] at e
  exact e

private abbrev rr (I : GroupIdeal A S) (a : A) : outputs I none none :=
  ⟨some (I.incl a), by classical simp [outputs, FusionRules.simple]⟩

@[simp] theorem redRelabel_binary (a : A) :
    redRelabel F χ (τ := τ) 2 (by decide) (binary D a) = binary D' a := by
  let t := rr I a
  let v := F.output none none t
  have h : v = rr J a := Subtype.ext (congrArg some (F.incl a))
  let P := ofRaw D (.proj _ _ t)
  let Q := ofRaw D (.incl _ _ t)
  change F.mapHom χ τ H _ _ (compQ D P Q) = _
  have hc := (F.functor χ τ H).map_comp (X := ⟨ThreeRedTrees.pair⟩)
    (Y := ⟨Word.one t.val⟩) (Z := ⟨ThreeRedTrees.pair⟩) P Q
  change F.mapHom χ τ H _ _ (compQ D P Q) = compQ D' _ _ at hc
  rw [hc]
  change compQ D' (F.mapHom χ τ H _ _ (ofRaw D (.proj _ _ t))) (F.mapHom χ τ H _ _ (ofRaw D (.incl _ _ t))) = _
  rw [F.map_project, F.map_include]
  exact congrArg (fun o : outputs J none none => compQ D' (ofRaw D' (.proj _ _ o)) (ofRaw D' (.incl _ _ o))) h

@[simp] theorem redRelabel_last (d : ℕ) (b : A) :
    redRelabel F χ (τ := τ) (d+3) (by omega) (e D (d+1) (Fin.last (d+1)) b) =
      e D' (d+1) (Fin.last (d+1)) b := by
  rw [e_last, e_last]
  have eq := relabelEnd_tensor F χ (atEndWord d) (atEndWord d)
    (mapPower F (d+1) (by omega)) (mapPower F 2 (by decide)) (mapPower F (d+3) (by omega))
    (1 : EndWord D (Word.redPower (d+1) (by omega))) (binary D b)
  rw [relabelEnd_id] at eq
  change _ = castEnd D' _ (tensorQ D' _ (redRelabel F χ (τ := τ) 2 _ (binary D b))) at eq
  rw [redRelabel_binary] at eq
  exact eq

end TYSemigroups.Diagram.RedSites
