# The Tambara–Yamagami calculus and finite semigroups

[main.tex](main.tex) contains the manuscript of Super Cao and Daniel Tubbenhauer, including the bibliography and the editable TikZ diagrams. [main.pdf](main.pdf) is its compiled version. Section 1E describes the Lean verification and cites this repository.

With a TeX Live installation containing the packages in the preamble, run from the repository root

```sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The source includes its figures and bibliography. Selected [standalone figure PDFs](../figures/README.md) are available for reuse. The [Markdown reading edition](../ai/paper.md), [proof map](../code/Lean/proof-map.md) and [formalization](../code/Lean/README.md) accompany this manuscript.
