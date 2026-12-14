"""Reproduce the finite checks, Lean theorems and preprint. Python 3.10+, standard library only.

    python -I -B -S -X utf8 reproduce.py
    python -I -B -S -X utf8 reproduce.py --only paper --pdf-out rebuilt.pdf

No project build products are imported. A temporary directory is used for
each stage. No network fetches or package installations are performed here.
Use a preinstalled Lean 4.36.0 toolchain and a full TeX Live installation.
"""
import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
EPOCH = "1797206400"                 # 2026-12-14 00:00 UTC
MODULES = ("General", "Power", "Lower", "GeneralFamily", "Small", "Extremes", "Counter")
BUILD_DEPS = {"General", "Lower", "Small"}
EXPECTED = (13, 6, 4, 5, 7, 7, 12)
AXIOMS = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", re.M)


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, cwd, **env):
    result = subprocess.run(args, cwd=cwd, env={**os.environ, **env},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", errors="replace")
    check(result.returncode == 0, f"{args[-1]} failed:\n{result.stdout[-4000:]}")
    return result.stdout


def verify_manifest():
    path = ROOT / "SHA256SUMS"
    if not path.exists():
        print("Source tree without a manifest; skipping integrity check.")
        return
    files = {}
    for row in path.read_text(encoding="ascii").splitlines():
        digest, name = row.split("  ", 1)
        file = (ROOT / name).resolve()
        check(file.is_relative_to(ROOT) and name not in files, "Invalid manifest entry")
        check(file.is_file() and sha(file) == digest, f"Digest mismatch: {name}")
        files[name] = digest
    check("paper/main.pdf" in files and "paper/main.tex" in files and
          all("lean/" + x + ".lean" in files for x in MODULES),
          "Incomplete manifest")
    print(f"Integrity: {len(files)} SHA-256 digests match.")


def lean(work):
    for module in MODULES:
        shutil.copyfile(ROOT / "lean" / (module + ".lean"), work / (module + ".lean"))
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
    version = run(["lean", "--version"], work, LEAN_PATH=".").strip()
    check("version 4.36.0," in version, "Expected Lean 4.36.0; found " + version)
    print(version)
    all_reports = []
    for mod, expected in zip(MODULES, EXPECTED):
        filename = mod + ".lean"
        source = (work / filename).read_text(encoding="utf-8")
        check(not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|^\s*axiom\s", source, re.M),
              "Review untrusted or incomplete proof step in " + filename)
        cmd = ["lean", "-j", "1"]
        if mod in BUILD_DEPS:
            cmd += ["-o", mod + ".olean"]
        out = run(cmd + [filename], work, LEAN_PATH=".")
        reports = AXIOMS.findall(out)
        check(len(reports) == expected and not AXIOMS.sub("", out).strip(),
              "Unexpected Lean log for " + filename + ":\n" + out)
        check(all(ax in ("propext", "propext, Quot.sound") for _, ax in reports),
              "Unexpected axiom list in " + filename)
        namespace = re.findall(r"^namespace ([A-Za-z0-9_.]+)$", source, re.M)
        check(len(namespace) == 1, "Unexpected namespace in " + filename)
        names = re.findall(r"^#print axioms ([A-Za-z0-9_]+)$", source, re.M)
        qualified = [namespace[0] + "." + name for name in names]
        check([decl for decl, _ in reports] == qualified, "Unexpected theorem name in " + filename)
        all_reports.extend(reports)
        print(f"  {filename}: {len(reports)} checked declarations")
    check(len(set(name for name, _ in all_reports)) == 54, "Missing or duplicate declaration")
    counts = Counter(ax for _, ax in all_reports)
    check(counts == {"propext": 4, "propext, Quot.sound": 50}, "Unexpected audit counts")
    print("Lean: 54 declarations checked (4 propext; 50 propext + Quot.sound).")


def arithmetic(work):
    for name in ("exact.py", "threshold.py"):
        shutil.copyfile(ROOT / "checks" / name, work / name)
    py = [sys.executable, "-I", "-B", "-S", "-X", "utf8"]
    print(run(py + ["exact.py"], work).strip())
    base = py + ["threshold.py"]
    example = run(base + ["--p", "1/8", "--rounds", "2", "--budget", "1/512"], work)
    check(example.splitlines() == ["Backward thresholds a_0,...,a_r: 1, 3, 7",
                                   "Least uniform copy count: 7"], "Unexpected example")
    print(example.strip())
    table = run(base + ["--table"], work)
    rows = [[int(i) for i in line.replace("|", " ").split()] for line in table.splitlines()[2:]]
    check(rows == [[4,0,1,4,8,14], [8,0,1,3,6,10], [16,0,1,3,6,10],
                   [32,0,1,3,6,9], [64,0,1,3,6,9]], "Unexpected table")
    print(table.strip())


def paper(work, pdf_out, strict):
    shutil.copyfile(ROOT / "paper/main.tex", work / "main.tex")
    args = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
            "-halt-on-error", "-file-line-error", "main.tex"]
    print(run(["pdflatex", "--version"], work).splitlines()[0])
    digests = []
    for _ in range(3):
        run(args, work, SOURCE_DATE_EPOCH=EPOCH, FORCE_SOURCE_DATE="1")
        digests.append(sha(work / "main.pdf"))
    check(digests[-1] == digests[-2], "LaTeX did not stabilize after three passes")
    log = (work / "main.log").read_text(encoding="utf-8", errors="replace")
    issues = [line for line in log.splitlines()
              if re.search(r"Warning:|Overfull|Underfull|Missing character:|^!", line)]
    check(not issues, "TeX warnings or box problems: " + repr(issues))
    hit = re.search(r"Output written on main\.pdf \((\d+) pages?,", log)
    check(hit is not None, "Page count missing from log")
    print(f"TeX: three clean passes; {hit[1]} pages; no final-pass warnings or box problems.")
    print("Rebuilt PDF SHA-256:", digests[-1])
    shipped = ROOT / "paper/main.pdf"
    if shipped.exists():
        same = sha(shipped) == digests[-1]
        print("Bitwise match to supplied PDF:", "yes" if same else "no (check TeX distribution)")
        if strict:
            check(same, "PDF differs from supplied bytes")
    elif strict:
        raise RuntimeError("Missing supplied PDF")
    if pdf_out:
        with pdf_out.open("xb") as stream:
            stream.write((work / "main.pdf").read_bytes())
        print("Saved rebuilt PDF:", pdf_out.name)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--only", choices=("lean", "arithmetic", "paper", "integrity"))
    parser.add_argument("--pdf-out", type=Path, help="also copy the rebuilt PDF to a new file")
    parser.add_argument("--strict-pdf", action="store_true",
                        help="require byte identity with the bundled PDF")
    args = parser.parse_args()
    if (args.pdf_out or args.strict_pdf) and args.only not in (None, "paper"):
        parser.error("PDF options require the paper stage")
    print("Python", sys.version.split()[0])
    verify_manifest()
    for name in ("arithmetic", "lean", "paper"):
        if args.only and args.only != name:
            continue
        with TemporaryDirectory(prefix="rbr-") as temp:
            cwd = Path(temp)
            if name == "paper":
                paper(cwd, args.pdf_out, args.strict_pdf)
            elif name == "lean":
                lean(cwd)
            else:
                arithmetic(cwd)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
