"""Build the source attachment, or verify the copy inside the distributed PDF."""
import argparse
import hashlib
import io
from pathlib import Path
from zipfile import ZIP_STORED, ZipFile, ZipInfo


ROOT = Path(__file__).resolve().parent
ARCHIVE = "lean-source.zip"
CHECKSUM = "lean-source.sha256"
INSTRUCTIONS = """Lean proofs for A smooth counterexample for real-bid token auctions

Preparation by Erfan Oliaei
Edition 1, v1.0.0, 26 November 2026
https://github.com/erfano1991/token-auction-counterexample/releases/tag/v1.0.0

From this directory with elan installed:
  lake exe cache get
  lake build
  lake env lean -DwarningAsError=true Audit.lean
  lake env lean -DwarningAsError=true AuditClosure.lean

To kernel-replay the local proof modules against the pinned imports:
  lake env leanchecker -v TokenAuction

Theorem 1: TokenAuction.Paper.real_bid_claim_fails
Theorem 2: TokenAuction.Paper.rate_criterion
Extended-real target prices: TokenAuction.Paper.rate_criterion_extended
Folding construction: TokenAuction.representation_iff
Fixed-bid obstruction: TokenAuction.AdditionalChecks.single_slice_obstruction
The projection to one probability, the two expected payments and the
profile-dependent quantifiers are checked in TokenAuction/Paper.lean.
"""


def proof_archive():
    inputs = [ROOT / name for name in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "TokenAuction.lean",
        "Audit.lean", "AuditClosure.lean", "NOTICE.md"
    )]
    inputs.extend((ROOT / "TokenAuction").glob("*.lean"))
    entries = {path.relative_to(ROOT).as_posix(): path.read_bytes().replace(b"\r\n", b"\n")
               for path in inputs}
    entries["README.txt"] = INSTRUCTIONS.encode("utf-8")
    buffer = io.BytesIO()
    with ZipFile(buffer, "w") as archive:
        for name, data in sorted(entries.items()):
            entry = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            entry.compress_type = ZIP_STORED
            archive.writestr(entry, data)
    return buffer.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify the archive, digest and PDF attachment")
    args = parser.parse_args()
    payload = proof_archive()
    digest = hashlib.sha256(payload).hexdigest()
    if args.check:
        from pypdf import PdfReader
        if (ROOT / ARCHIVE).read_bytes() != payload:
            raise SystemExit("The source archive differs from the current Lean project.")
        if (ROOT / CHECKSUM).read_text(encoding="ascii").strip() != digest:
            raise SystemExit("The saved source fingerprint is out of date.")
        reader = PdfReader(ROOT / "note.pdf")
        if set(reader.attachments) != {ARCHIVE} or reader.attachments[ARCHIVE] != [payload]:
            raise SystemExit("The PDF does not contain exactly one matching Lean source attachment.")
        if not any(digest in page.extract_text() for page in reader.pages):
            raise SystemExit("The PDF does not display the correct source fingerprint.")
    else:
        (ROOT / ARCHIVE).write_bytes(payload)
        (ROOT / CHECKSUM).write_text(digest + "\n", encoding="ascii", newline="\n")
    print(digest, ARCHIVE)


if __name__ == "__main__":
    main()
