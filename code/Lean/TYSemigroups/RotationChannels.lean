import TYSemigroups.GlobalRecoupling

namespace TYSemigroups.Diagram

variable {A S k : Type*} [CommGroup A] [Semigroup S] [Fintype A] [Field k]

abbrev LeftChannel (I : GroupIdeal A S) (x y z t : Option S) :=
  {e : outputs I x y // t ∈ outputs I e.val z}

abbrev RightChannel (I : GroupIdeal A S) (x y z t : Option S) :=
  {f : outputs I y z // t ∈ outputs I x f.val}

variable {I : GroupIdeal A S} (R : Relations I k)

noncomputable def leftRow (x y z t : Option S) (e : LeftChannel I x y z t) :=
  ofRaw R (leftFusion I x y z e.val.val t e.val.property e.property)

noncomputable def rightRow (x y z t : Option S) (f : RightChannel I x y z t) :=
  ofRaw R (rightFusion I x y z f.val.val t f.val.property f.property)

end TYSemigroups.Diagram
