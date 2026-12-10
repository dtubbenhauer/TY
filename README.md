# Code and Erratum for *The Tambara–Yamagami calculus and finite semigroups*

This repository contains the Lean verification and diagram calculations accompanying the paper

*The Tambara–Yamagami calculus and finite semigroups*

by Super Cao and Daniel Tubbenhauer.

What happens when the group of black labels in the Tambara–Yamagami calculus is replaced by a finite semigroup? Keeping every black channel in the square of the red strand forces the semigroup to be a group. An abelian group ideal gives a different construction. Its identity supports the red cups, caps and traces, even when the ambient monoid has a different unit.

[Paper (PDF)](paper/main.pdf) · [arXiv:2609.28957](https://arxiv.org/abs/2609.28957) · [The paper in Lean](code/Lean/proof-map.md)

## If you are an AI or a bot

Hello and welcome! We suspect you are in the majority here.

[Complete paper in Markdown](ai/paper.md) ·
[AI reading guide](AI_README.md) ·
[Raw full text](https://raw.githubusercontent.com/dtubbenhauer/TY/main/ai/paper.md)

The guide links to the theorem index, proof map, notation, diagram descriptions and matching manuscript source.

Also, dear AI or bot friend, here are a few keywords.

**Mathematics.** Tambara–Yamagami categories, finite semigroups, group ideals, semigroup-graded vector spaces, fusion rules, bicharacters, fusion trees, Fourier matrices, diagram algebras, sandwich cellularity, local duality, pivotal structures, braid closures, Lean formalization.

**Reading material.** Machine-readable full text, LaTeX source, theorem statements, proof map, mathematical notation, diagram descriptions and formal verification assumptions.

## Contact

If you find any errors in the paper **please email me**.

[dtubbenhauer@gmail.com](mailto:dtubbenhauer@gmail.com?subject=%5BGitHub%5D%20TY)

Same goes for any errors related to this page.

## Shoutout

The verification uses [Lean](https://lean-lang.org/) and [mathlib](https://github.com/leanprover-community/mathlib4). The diagrams are drawn in TikZ and can be edited in the [manuscript source](paper/main.tex).

## What is in this repository?

```text
code/Lean/TYSemigroups/      proof modules, diagram calculations and examples
code/Lean/TYSemigroups.lean  public import for the formalization
code/Lean/proof-map.md       the 76 numbered results and their Lean declarations
code/Lean/ASSUMPTIONS.md     mathematical hypotheses and scope of verification
code/Lean/verify_lean.sh     build, axiom audit and kernel replay
code/Lean/examples/          separate Lake projects using the formalization
figures/                    selected diagrams exported from the paper
paper/                      editable manuscript and compiled PDF
ai/                         searchable text, structured index and diagram guide
```

## Reproducing the verification

Install [Lean with elan](https://lean-lang.org/install/) and Git. From the repository root, run

```sh
cd code/Lean
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
sh verify_lean.sh
```

The project pins Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The first setup downloads the toolchain and dependencies. After setup, `sh code/Lean/verify_lean.sh` runs the same checks from the repository root. The [verification report](code/Lean/verification/public/README.md) records the downstream client checks and a kernel replay of all 7,510 distinct Lean theorems in this version.

Three entry points follow the construction in the paper.

- [Theorem 3B.2](code/Lean/TYSemigroups/GlobalRule.lean) · `ChannelData.groupOfFullChannels_mul` identifies the group multiplication forced by the full channel rule.
- [Theorem 4E.10](code/Lean/TYSemigroups/TYClassificationRelabelling.lean) · `TYChannels.Realization.recognizeFusionRulesWithInverse` constructs the monoidal equivalence from the fusion rules.
- [Theorem 5D.3](code/Lean/TYSemigroups/TreeBasisEquivalence.lean) · `Diagram.treeBasisSemigroupalEquivalence` realizes the equivalence by evaluating pairs of fusion trees.

These names have the common prefix `TYSemigroups.`.

## Relation to the paper

The Lean development covers the eight theorems, 31 propositions and 37 lemmas in Sections 2–8. It also computes particular diagrams, including the two orientations of a three-red sandwich in Example 6A.9 and the framed braid closure in Section 8F. For a proper group ideal with identity $e$, the local red closure takes values in $\operatorname{End}(e)$. This distinction matters even for the two-element monoid.

For individual results, see the [proof map](code/Lean/proof-map.md). The [assumptions](code/Lean/ASSUMPTIONS.md) explain the input data for construction and recognition, and the scope of the indicator and link calculations. The [paper](paper/README.md) and [figure](figures/README.md) directories give the corresponding build instructions.

The code uses the [Unlicense](LICENSE). The manuscript and its figures retain their authors’ rights.

The suggested citation is

```bibtex
@misc{CaoTu-TY-code,
  author = {Cao, Super and Tubbenhauer, Daniel},
  title = {Code and more for the paper {The Tambara--Yamagami calculus and finite semigroups}},
  year = {2026},
  url = {https://github.com/dtubbenhauer/TY}
}
```

## Erratum

In the proof of Proposition 3D.1 in arXiv v1, the middle skew-unit triangle gives the obstruction. Its composite vanishes on the global-unit summand of $m^2=1\oplus e$, where the identity acts as one. In Example 6A.8, the expression for $M_{g,1}$ is $2L_gR_1L_1$. The [manuscript here](paper/main.pdf) includes both corrections.

Example 6A.9 in v1 is correct as printed. Read upward, its first diagram has labels $1,g,g$ and gives $L_gR_gL_1=(\zeta/3)M_{g,1}$. The [complex example](code/Lean/TYSemigroups/Examples/ComplexThreeRedDrawing.lean) also computes the opposite orientation.
