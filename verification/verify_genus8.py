"""Check the distributed genus-eight paper and a fresh TeX build."""

import sys
from pathlib import Path

from verify_square_endpoint_packet import ROOT, expected_hashes, normalized_pdf_text, require, run, sha256


def main(rebuilt: Path) -> None:
    source = ROOT / "manuscript/genus8-endpoint-review.tex"
    published = ROOT / "output/pdf/genus8-endpoint-review.pdf"
    hashes = expected_hashes()
    for path in (source, published, source.with_suffix(".bib")):
        relative = path.relative_to(ROOT).as_posix()
        require(hashes.get(relative) == sha256(path), f"missing or incorrect checksum for {relative}")

    title = "Rank three at the genus-eight endpoint"
    authors = "Robert Sneiderman and OpenAI GPT-6.2 Astra"
    for pdf in (published, rebuilt):
        output = run(["pdfinfo", str(pdf)]).stdout
        fields = dict(line.split(":", 1) for line in output.splitlines() if ":" in line)
        for key, expected in (("Title", title), ("Author", authors), ("Pages", "5")):
            require(fields.get(key, "").strip() == expected, f"{pdf}: expected {key} to be {expected!r}")
        text = normalized_pdf_text(pdf, "pdftotext")
        for phrase in (authors, "Unrefereed working draft", "The formalization of Theorem 1 is incomplete."):
            require(phrase in text, f"{pdf}: missing {phrase!r}")
    print("PASS: genus-eight checksums, five-page PDFs, byline and manuscript status.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
