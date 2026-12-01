#!/usr/bin/env python3
"""Check the import boundaries between the PTXLean libraries and the kernels.

The libraries live in one Lake package, so Lake does not stop one from importing
another. This script enforces the dependency direction by reading each file's import header:

  PTXLean/Core           may import  PTXLean.Core.*  and Lean's own Init, Std, Lean
  PTXLean/Instructions   may also import  PTXLean.Instructions.*
  PTXLean/Reals          may also import  PTXLean.Reals.*  and  Mathlib.*
  Kernels                may import what PTXLean/Instructions may, and  Kernels.*  but not
                         Kernels.Reals.*
  Kernels/Reals          may import what PTXLean/Reals may, and  Kernels.*

So Mathlib enters in two places only, PTXLean/Reals and Kernels/Reals.

Checking direct imports is enough: if every core file imports only core and Lean modules,
nothing else can enter transitively.

It also enforces two rules that come with Lean's module system:

  - every file is a module (its header starts with `module`), because a module cannot
    import a non-module, so the choice has to be uniform;
  - `import all`, which reveals another module's private declarations, is allowed only
    within one library. Lake permits it anywhere inside a package, so without this rule
    the instructions could reach into the core's internals.

Usage: scripts/check-imports.py [REPO_ROOT]
Exits 0 if every import is allowed, 1 otherwise.
"""
import re
import sys
from pathlib import Path

LEAN = ["Init", "Std", "Lean"]
CORE = LEAN + ["PTXLean.Core"]
INSTRUCTIONS = CORE + ["PTXLean.Instructions"]
REALS = INSTRUCTIONS + ["PTXLean.Reals", "Mathlib"]

# library directory name -> module prefixes its files may import
LIBRARIES = {"Core": CORE, "Instructions": INSTRUCTIONS, "Reals": REALS}

KERNELS = INSTRUCTIONS + ["Kernels"]
KERNELS_REALS = REALS + ["Kernels"]

NAME = r"[A-Za-z_«][\w.'«»!?]*"
HEADER_ITEM = re.compile(
    r"\s*(?:(?P<kw>module|prelude)\b"
    r"|(?:(?:public|private|meta)\s+)*import\s+(?P<all>all\s+)?(?P<mod>" + NAME + r"))"
)


def strip_comments(text: str) -> str:
    """Replace `--` line comments and (nested) `/- -/` block comments by a space each.

    A comment separates tokens: Lean reads `import/- c -/Foo` as `import Foo`, so removing
    the comment without a trace would join the two words and hide the import.
    """
    out = []
    i, depth, n = 0, 0, len(text)
    while i < n:
        two = text[i : i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif two == "-/" and depth > 0:
            depth -= 1
            i += 2
            if depth == 0:
                out.append(" ")
        elif depth > 0:
            i += 1
        elif two == "--":
            out.append(" ")
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def header_of(path: Path) -> tuple[bool, list[tuple[str, bool]]]:
    """Read a Lean file's header: whether it is a module, and its imports.

    Each import is (module name, whether it is an `import all`). Imports can only appear
    in the header, so scanning stops at the first item that is not part of it.
    """
    text = strip_comments(path.read_text(encoding="utf-8"))
    is_module, imports, pos = False, [], 0
    while True:
        m = HEADER_ITEM.match(text, pos)
        if not m:
            return is_module, imports
        if m.group("kw") == "module":
            is_module = True
        elif m.group("mod"):
            imports.append((m.group("mod"), m.group("all") is not None))
        pos = m.end()


def allowed(module: str, prefixes: list[str]) -> bool:
    return any(module == p or module.startswith(p + ".") for p in prefixes)


def main() -> int:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent
    src = root / "PTXLean"
    if not src.is_dir():
        print(f"error: {src} is not a directory", file=sys.stderr)
        return 1

    errors, checked = [], 0
    for path in sorted(src.rglob("*.lean")):
        rel = path.relative_to(root)
        # PTXLean/Core.lean and PTXLean/Core/** both belong to the library "Core".
        first = path.relative_to(src).parts[0]
        library = first[:-5] if first.endswith(".lean") else first
        if library not in LIBRARIES:
            errors.append(f"{rel}: not part of any library (expected Core, Instructions or Reals)")
            continue
        checked += 1
        is_module, imports = header_of(path)
        if not is_module:
            errors.append(f"{rel}: not a module (the file must start with `module`)")
        for module, is_all in imports:
            if not allowed(module, LIBRARIES[library]):
                errors.append(f"{rel}: PTXLean.{library} must not import {module}")
            elif is_all and not allowed(module, [f"PTXLean.{library}"]):
                errors.append(f"{rel}: `import all {module}` reaches outside PTXLean.{library}")

    # The kernels: Kernels.lean and Kernels/**, with Kernels/Reals.lean and Kernels/Reals/**
    # as the part that may use the reals.
    kernels = root / "Kernels"
    files = ([root / "Kernels.lean"] if (root / "Kernels.lean").is_file() else []) + (
        sorted(kernels.rglob("*.lean")) if kernels.is_dir() else [])
    for path in files:
        rel = path.relative_to(root)
        parts = rel.with_suffix("").parts
        reals = len(parts) > 1 and parts[1] == "Reals"
        name = "Kernels.Reals" if reals else "Kernels"
        checked += 1
        is_module, imports = header_of(path)
        if not is_module:
            errors.append(f"{rel}: not a module (the file must start with `module`)")
        for module, is_all in imports:
            if not allowed(module, KERNELS_REALS if reals else KERNELS):
                errors.append(f"{rel}: {name} must not import {module}")
            elif not reals and allowed(module, ["Kernels.Reals"]):
                errors.append(f"{rel}: {name} must not import {module}")
            elif is_all and not allowed(module, ["Kernels"]):
                errors.append(f"{rel}: `import all {module}` reaches outside the kernels")

    for e in errors:
        print(e, file=sys.stderr)
    if errors:
        print(f"import check FAILED: {len(errors)} problem(s) in {checked} file(s)", file=sys.stderr)
        return 1
    print(f"import check passed: {checked} file(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
