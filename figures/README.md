# Selected manuscript diagrams

Eight vector PDFs reproduce complete displays from the paper. The labels inside the drawings and the displayed coefficients are part of the exports. Read each drawing from bottom to top. The [diagram guide](../ai/diagrams.md) gives boundary maps and examples, and the [source index](../ai/diagram-index.md) identifies the other drawings in the manuscript.

| Vector PDF | Location | What to read |
| --- | --- | --- |
| [fusion-vertices.pdf](fusion-vertices.pdf) | Equation (5B.1) | Four pairs of vertices. The two inputs at the bottom merge into the output at the top. |
| [tree-pair.pdf](tree-pair.pdf) | After (5C.4) | The lower tree selects copy λ of root t in the source u. The upper tree includes it as copy μ in the target v. |
| [three-red-overlaps.pdf](three-red-overlaps.pdf) | Equation (6A.7) | The two contraction orders give opposite powers of the bicharacter. |
| [cubic-adjacent-channels.pdf](cubic-adjacent-channels.pdf) | Example 6A.9 | The first diagram goes from channel 1 to g and has coefficient ζ/3. |
| [cubic-fourier-matrix-unit.pdf](cubic-fourier-matrix-unit.pdf) | Example 6B.7, two insets | Middle channel e gives coefficient 1/3. Composing the opposite matrix units gives the e-projector. |
| [local-snakes.pdf](local-snakes.pdf) | Equation (7B.3) | The identity on a red strand from the two orientations of the local bend. |
| [cup-rotation.pdf](cup-rotation.pdf) | Proposition 7E.7 | The inverse pivot on the return strand contributes the scalar ρ. |
| [hopf-closure.pdf](hopf-closure.pdf) | After Proposition 8E.2 | The double crossing is closed with two pivot coupons and the dual return strands. |

## Regenerate the PDFs

Install Python 3.10 or newer, PyMuPDF, and pdfLaTeX with the packages used in [main.tex](../paper/main.tex). From the repository root, run

```sh
python3 figures/export_figures.py
```

The script locates the displays by their source text, compiles them with the manuscript's own preamble, and crops each PDF around the printed mathematics. It omits the equation numbers and surrounding prose.
