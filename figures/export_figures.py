#!/usr/bin/env python3
"""Compile selected displays directly from paper/main.tex and crop the vector pages.

Requirements: Python 3.10+, PyMuPDF, pdfLaTeX, and the paper's LaTeX packages.
Run from any directory. The source manuscript is read-only.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import tempfile
from pathlib import Path

import fitz

# A unique fragment inside each selected display. Names remain stable when
# additions elsewhere in the manuscript change the source line or page number.
DISPLAYS = {
    "fusion-vertices": r"\label{eq:generators}",
    "tree-pair": r"E^t_{\mu,\lambda}=\treepair",
    "three-red-overlaps": r"\label{eq:adjacent-overlaps}",
    "cubic-adjacent-channels": r"\zchannels{3}{1/1,2/g,1/g}=\frac\zeta3",
    "cubic-fourier-matrix-unit": r"\zchannels{3}{1/e,2/e,1/g}",
    "local-snakes": r"\label{eq:snake-picture}",
    "cup-rotation": r"\rotatedcup{\rho}",
    "hopf-closure": r"\hopfclosurepic",
}
OPEN_DISPLAY = re.compile(r"\\(?:begin\{(equation\*?)\}|\[)")


def display_containing(body: str, anchor: str) -> str:
    if body.count(anchor) != 1:
        raise ValueError(f"Expected one invocation of {anchor!r}")
    position = body.index(anchor)
    openings = list(OPEN_DISPLAY.finditer(body, 0, position + 1))
    if not openings:
        raise ValueError(f"No opening display before {anchor!r}")
    opening = openings[-1]
    closing = r"\end{" + opening[1] + "}" if opening[1] else r"\]"
    end = body.index(closing, opening.end())
    if end <= position:
        raise ValueError(f"{anchor!r} lies outside the display")
    fragment = body[opening.end():end].strip()
    return re.sub(r"\\label\{[^{}]*\}", "", fragment).strip()


def main() -> None:
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=here.parent / "paper" / "main.tex")
    parser.add_argument("--output", type=Path, default=here)
    args = parser.parse_args()
    source = args.source.read_text(encoding="utf-8")
    preamble, body = source.split(r"\begin{document}", 1)
    pages = []
    for anchor in DISPLAYS.values():
        display = display_containing(body, anchor)
        pages.append("\\thispagestyle{empty}\n\\[\n" + display + "\n\\]\n")
    document = (preamble + "\n\\begin{document}\n" + "\\newpage\n".join(pages)
                + "\n\\end{document}\n")
    args.output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as dirname:
        work = Path(dirname)
        (work / "figures.tex").write_text(document, encoding="utf-8")
        result = subprocess.run(["pdflatex", "-halt-on-error", "-interaction=nonstopmode", "figures.tex"],
                                cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.returncode:
            raise SystemExit("pdfLaTeX failed:\n" + "\n".join(result.stdout.splitlines()[-24:]))
        with fitz.open(work / "figures.pdf") as src:
            if len(src) != len(DISPLAYS):
                raise ValueError(f"Expected {len(DISPLAYS)} pages, got {len(src)}")
            for page, name in zip(src, DISPLAYS):
                boxes = [fitz.Rect(rect) for kind, rect in page.get_bboxlog()
                         if kind != "ignore-text" and not fitz.Rect(rect).is_empty]
                if not boxes:
                    raise ValueError(f"No ink for {name}")
                bbox = boxes[0]
                for box in boxes[1:]:
                    bbox |= box
                # Preserve the original paths, text and fonts in a small page.
                clip = (bbox + (-4, -4, 4, 4)) & page.rect
                with fitz.open() as out:
                    view = out.new_page(width=clip.width, height=clip.height)
                    view.show_pdf_page(view.rect, src, page.number, clip=clip)
                    out.save(args.output / (name + ".pdf"), garbage=4, deflate=True)


if __name__ == "__main__":
    main()
