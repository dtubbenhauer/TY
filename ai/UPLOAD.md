# Updating the TY reading companion

The repository entry points are [the reading guide](../AI_README.md) and [llms.txt](../llms.txt). For a manuscript update, place the same TeX file and its compiled PDF in `paper/` as `main.tex` and `main.pdf`, and here as `source.tex` and `source.pdf`. The duplicated files keep relative links and PDF destinations consistent in both reading formats.

From the repository root, run

```bash
python3 ai/tools/build_companion.py --date YYYY-MM-DD
```

Replace the date with the snapshot date. The generator uses pdfLaTeX, Pandoc, and Poppler's `pdftotext` and `pdfinfo`. It writes the full reading edition, section files, structured index, diagram source index and [build report](build-report.json). The source remains unchanged. If statement numbers or diagrams move, review the [reading guide](../AI_README.md), [diagram descriptions](diagrams.md), [cubic example](cubic-channels.json), and [exported figures](../figures/README.md) against the new snapshot. After reviewing the generated files, refresh both manifests with the same date.

```sh
python3 ai/tools/update_manifest.py --date YYYY-MM-DD
```
