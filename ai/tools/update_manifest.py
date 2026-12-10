#!/usr/bin/env python3
"""Refresh the reading companion's file hashes and the repository inventory."""
import argparse
from datetime import date
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AI = ROOT / "ai"
GUIDES = ("AI_README.md", "llms.txt", "CITATION.cff")
PUBLIC_LEAN = ROOT / "code/Lean"
INITIAL_REVIEW = {
    "date": "2026-12-10",
    "tex_sha256": "fdab9d6b792b5d7643e413f4f15506fe5a635fbf1dda1604fd72e7c28f1fed4f",
    "pdf_sha256": "2d9463dc9b552fac0b6aceb929d53c110ee54353161c8a9a2e27ddba2b676530",
    "scope": "The guides and drawing conventions were checked against the compiled paper. The proof map covers the 76 numbered theorems, propositions and lemmas in Sections 2–8.",
}
INITIAL_LEAN_SHA256 = "6e1e71771f94ec6fd117117f234bb62ce26d5e74400a552496345ec707ef5d2a"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(path):
    return json.loads(path.read_text(encoding="utf-8"))

def write(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

def records(paths):
    return [{"path": p.relative_to(ROOT).as_posix(), "bytes": p.stat().st_size, "sha256": sha(p)}
            for p in sorted(paths)]

def distributable(path):
    relative = path.relative_to(ROOT)
    if not path.is_file() or any(part in {".git", ".lake", "__pycache__"} for part in relative.parts):
        return False
    if path.name == ".DS_Store" or path.suffix in {".pyc", ".pyo"}:
        return False
    return relative.parts[0] != "paper" or path.name in {"main.tex", "main.pdf", "README.md"}

def library_hash():
    output = hashlib.sha256()
    paths = [PUBLIC_LEAN / "TYSemigroups.lean", *sorted((PUBLIC_LEAN / "TYSemigroups").rglob("*.lean"))]
    for p in paths:
        output.update(p.relative_to(PUBLIC_LEAN).as_posix().encode() + b"\0")
        output.update(hashlib.sha256(p.read_bytes()).digest())
    return output.hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--date", required=True, type=date.fromisoformat, help="Snapshot date YYYY-MM-DD")
    args = parser.parse_args()
    snapshot = args.date.isoformat()
    tex, pdf = (sha(AI / name) for name in ("source.tex", "source.pdf"))
    index = read(AI / "index.json")
    report = read(AI / "build-report.json")
    if (tex, pdf) != (sha(ROOT / "paper/main.tex"), sha(ROOT / "paper/main.pdf")):
        parser.error("paper/main.* and ai/source.* must identify the same manuscript.")
    if (tex, pdf) != (index["source_tex_sha256"], index["source_pdf_sha256"]):
        parser.error("Rebuild the text and index with build_companion.py first.")
    if snapshot != report["snapshot_date"] or snapshot != index["snapshot_date"]:
        parser.error("Use the same snapshot date for the reading edition and the manifests.")
    manifest = AI / "manifest.json"
    review = read(manifest)["editorial_review"] if manifest.exists() else INITIAL_REVIEW
    files = [p for p in AI.rglob("*") if distributable(p) and p != manifest]
    files.extend(ROOT / name for name in GUIDES)
    write(manifest, {
        "schema_version": 1, "title": "The Tambara–Yamagami calculus and finite semigroups — AI reading companion",
        "authors_of_paper": ["Super Cao", "Daniel Tubbenhauer"],
        "snapshot_date": snapshot, "repository": "https://github.com/dtubbenhauer/TY", "entry_point": "AI_README.md",
        "source": {"tex": "ai/source.tex", "tex_sha256": tex, "pdf": "ai/source.pdf", "pdf_sha256": pdf,
                   "authoritative_repository_copy": "paper/main.tex"},
        "editorial_review": review, "needs_editorial_review": (tex, pdf) != (review["tex_sha256"], review["pdf_sha256"]),
        "hand_maintained_files": [*GUIDES, "ai/diagrams.md", "ai/cubic-channels.json", "ai/UPLOAD.md"],
        "generated_text": "ai/paper.md", "section_files": report["section_files"],
        "conversion_counts": report["counts"], "conversion_checks": report["checks"], "files": records(files)})
    package = ROOT / "package-manifest.json"
    digest = library_hash()
    write(package, {
        "package": "TY", "repository": "https://github.com/dtubbenhauer/TY", "prepared_date": snapshot,
        "style_reference": "https://github.com/dtubbenhauer/mutwo", "style_reference_commit": "3ad01d0cad88ea105fb22be2ba22cf5b3af2107b",
        "initial_repository_commit": "07df8f241f56663506c568fa1abb21255d591118",
        "current_manuscript_sha256": tex, "current_manuscript_pdf_sha256": pdf,
        "supplied_lean_r16_archive_sha256": "445638debf8047fc2bab549e4f23f4841bf7619d6cb5f07986d25a8c7207f33b",
        "lean_verification": {"toolchain": (PUBLIC_LEAN / "lean-toolchain").read_text().strip(),
                              "report": "code/Lean/verification/public/README.md",
                              "verified_library_sha256": INITIAL_LEAN_SHA256,
                              "current_library_sha256": digest, "matches_reviewed_library": digest == INITIAL_LEAN_SHA256},
        "hash_scope": "All distributed files except this manifest. Development caches and local LaTeX intermediates are excluded.",
        "files": records(p for p in ROOT.rglob("*") if distributable(p) and p != package)})
    print(f"Refreshed {manifest.relative_to(ROOT)} and {package.name} for {snapshot}.")

if __name__ == "__main__":
    main()
