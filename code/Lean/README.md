# The Tambara–Yamagami calculus and finite semigroups

This Lean 4 project formalizes the diagram calculus of Super Cao and Daniel Tubbenhauer. The theorem index and paper audit use the section and result numbers of the manuscript.

| To find | Start here |
| --- | --- |
| Paper statements and Lean declarations | [Theorem index](THEOREMS.md) |
| Hypotheses, diagram conventions and coverage | [Paper audit](PAPER_AUDIT.md) |
| Worked examples and module descriptions | [Formalization notes](formalization-notes.md) |
| Reproduction results for the public sources | [Public verification](verification/public/README.md) |

## Build and check

Install [Elan](https://github.com/leanprover/elan) and Git. From this directory, run the following commands. The committed toolchain and Lake manifest select Lean 4.19.0 and the pinned mathlib revision.

```sh
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean scripts/ReplayProjectProofs.lean
```

The first command downloads precompiled mathlib dependencies. The root module imports every project module. The axiom audit traverses project declarations, and the separate replay checks the project proofs with Lean’s kernel. [Assumptions and scope](ASSUMPTIONS.md)

## Read a figure in Lean

In Example 6A.9 the channel at the bottom is 1 and the channel at the top is g. The resulting matrix unit has row g and column 1. Example 6B.7 uses the same input and output, with the identity channel in the middle. The file below contains both equalities.

```lean
import TYSemigroups.Examples.ComplexThreeRedDrawing

open TYSemigroups.Examples.ComplexCyclic
#check example6A9_as_printed
#check example6B7_as_printed
```

The paper release client applies these equalities with a concrete choice of the normalization sign. Its Lake project imports the formalization as a path dependency. [Client source](examples/PaperReleaseClient/Client.lean)
