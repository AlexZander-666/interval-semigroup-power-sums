"""Rebuild the paper and verify its bytes or write a new PDF."""

import argparse
from os import environ
from pathlib import Path
import re
from shutil import copy2, copyfileobj
from subprocess import run
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write a new PDF to a path that does not exist.")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    env = dict(environ, SOURCE_DATE_EPOCH="1795831200", FORCE_SOURCE_DATE="1",
               LC_ALL="C", TZ="UTC")
    engine = environ.get("PDFLATEX", "pdflatex")
    with TemporaryDirectory(prefix="interval-paper-") as directory:
        scratch = Path(directory)
        copy2(root / "interval.tex", scratch)
        for _ in range(2):
            run([engine, "-no-shell-escape", "-halt-on-error", "-interaction=batchmode",
                 "interval.tex"], cwd=scratch, env=env, check=True)
        log = (scratch / "interval.log").read_text(errors="replace")
        warnings = re.findall(r"^.*(?:Overfull|LaTeX Warning:|Missing character).*$", log, re.M)
        if warnings:
            raise SystemExit("\n".join(warnings))
        rebuilt = scratch / "interval.pdf"
        if args.output is not None:
            with rebuilt.open("rb") as source, args.output.open("xb") as destination:
                copyfileobj(source, destination)
        else:
            bundled = root / "interval.pdf"
            if rebuilt.read_bytes() != bundled.read_bytes():
                raise SystemExit("Rebuilt PDF differs from the bundled PDF. Check the TeX toolchain.")
            print("Rebuilt PDF matches the bundled PDF byte for byte.")


if __name__ == "__main__":
    main()
