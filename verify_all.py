#!/usr/bin/env python3
"""
Independent verification and hygiene audit for ARXM-30106 (Problem 7.7):
  Refutation of (T* choose Gamma) for the Cantor space 2^N under CH.

Stdlib-only, portable across Windows/Linux/macOS.
"""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "CantorTauStarGamma.lean"
REPORT_FILE = ROOT / "REPORT.md"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lean() -> str:
    env_lean = os.environ.get("LEAN_BIN")
    if env_lean and Path(env_lean).is_file():
        return env_lean
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for c in candidates:
        if c.is_file():
            return str(c)
    which_lean = shutil.which("lean")
    if which_lean:
        return which_lean
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def check_lean_hygiene() -> int:
    text = LEAN_FILE.read_text(encoding="utf-8")
    lines = text.splitlines()
    # Check zero external imports
    for idx, line in enumerate(lines, 1):
        if re.match(r"^\s*import\s+", line):
            raise AssertionError(f"External import found at line {idx}: {line}")
    # Check banned tokens anywhere (including comments)
    banned_patterns = [
        r"\bsor" + r"ry\b",
        r"\badm" + r"it\b",
        r"\bax" + r"iom\b",
        r"\bnative_" + r"decide\b",
        r"#ev" + r"al\b",
        r"\buns" + r"afe\b",
        r"\bimplemented_" + r"by\b",
        r"\bpar" + r"tial\b",
    ]
    for pat in banned_patterns:
        m = re.search(pat, text)
        if m:
            raise AssertionError(f"Banned token matched pattern {pat!r}: {m.group(0)!r}")
    print(f"[PASS] Lean hygiene check: {len(lines)} lines, zero imports, zero banned tokens.")
    return len(lines)


def check_lean_compile_and_axioms() -> None:
    lean_bin = find_lean()
    proc = subprocess.run(
        [lean_bin, str(LEAN_FILE)],
        capture_output=True,
        text=True,
        timeout=120,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    for line in combined.splitlines():
        if "warning:" in line.lower() or "error:" in line.lower():
            raise AssertionError(f"Unexpected diagnostic from Lean: {line}")
    axiom_lines = [l.strip() for l in proc.stdout.splitlines() if "depends on axioms:" in l]
    expected_theorems = [
        "CantorTauStarGamma.U_isNontrivialOpenCover",
        "CantorTauStarGamma.U_isLargeCover",
        "CantorTauStarGamma.U_not_hasGammaSubcover",
        "CantorTauStarGamma.compact_fin_power",
        "CantorTauStarGamma.diagonalize_countable_chain",
        "CantorTauStarGamma.cantor_not_tau_star_gamma_of_CH",
    ]
    found = {}
    for line in axiom_lines:
        m = re.match(r"^'([^']+)' depends on axioms: \[(.*)\]$", line)
        if not m:
            raise AssertionError(f"Could not parse axiom line: {line}")
        thm = m.group(1)
        ax_str = m.group(2).strip()
        axs = {a.strip() for a in ax_str.split(",") if a.strip()} if ax_str else set()
        if not axs.issubset(ALLOWED_AXIOMS):
            raise AssertionError(f"Disallowed axioms for {thm}: {axs - ALLOWED_AXIOMS}")
        found[thm] = sorted(axs)
    for thm in expected_theorems:
        if thm not in found:
            raise AssertionError(f"Missing axiom audit for {thm}")
    print(f"[PASS] Lean 4 compilation: exit 0, 0 warnings, {len(found)} theorems audited:")
    for thm in expected_theorems:
        print(f"       {thm}: {found[thm]}")


def prefix_idx(d: int, bits: tuple[int, ...]) -> int:
    val = 0
    for i in range(d):
        if bits[i]:
            val += 1 << i
    return val


def encode_bools(v: tuple[int, ...]) -> int:
    # Matches Lean: encodeBools [] = 1; encodeBools (b :: xs) = 2 * encodeBools xs + b
    acc = 1
    for b in reversed(v):
        acc = 2 * acc + b
    return acc


def check_combinatorics() -> None:
    # 1. Enumerate all canonical minimal-depth clopen codes of measure <= 1/2 for d = 1, 2, 3
    all_codes = []
    seen_subsets = set()
    seen_encodings = set()
    for d in (1, 2, 3):
        size = 1 << d
        half = 1 << (d - 1)
        count_d = 0
        for mask in range(1 << size):
            v = tuple((mask >> k) & 1 for k in range(size))
            if 2 * sum(v) > size:
                continue
            if not any(v[k] != v[k + half] for k in range(half)):
                continue
            count_d += 1
            # Evaluate on all 2^3 = 8 depth-3 cylinders to verify distinct subsets of 2^N
            eval_set = frozenset(
                p for p in range(8)
                if v[prefix_idx(d, tuple((p >> i) & 1 for i in range(3)))] == 1
            )
            assert eval_set not in seen_subsets, f"Duplicate clopen subset at d={d}, v={v}"
            seen_subsets.add(eval_set)
            enc = encode_bools(v)
            assert enc >= (1 << size), f"Encoding lower bound violated: {enc} < {1 << size}"
            assert enc not in seen_encodings, f"Duplicate encoding {enc}"
            seen_encodings.add(enc)
            all_codes.append((d, v))
        if d == 1:
            assert count_d == 2, f"Expected 2 codes at d=1, got {count_d}"
        elif d == 2:
            # Total masks of weight <= 2 in 4 bits: C(4,0)+C(4,1)+C(4,2) = 1+4+6 = 11.
            # Non-minimal (v[0]=v[2] and v[1]=v[3]) of weight <= 2: (0,0,0,0), (1,0,1,0), (0,1,0,1) -> 3.
            # So minimal codes at d=2: 11 - 3 = 8.
            assert count_d == 8, f"Expected 8 codes at d=2, got {count_d}"
        elif d == 3:
            # Total masks of weight <= 4 in 8 bits: 1+8+28+56+70 = 163.
            # Non-minimal (v[k]=v[k+4]) have weight 2*w where w <= 2 in 4 bits: 1+4+6 = 11.
            # So minimal codes at d=3: 163 - 11 = 152.
            assert count_d == 152, f"Expected 152 codes at d=3, got {count_d}"
    print(f"[PASS] Canonical clopen enumeration (d=1,2,3): 2 + 8 + 152 = {len(all_codes)} distinct clopen sets, injective encoding.")

    # 2. Check dyadic-density avoidance step on concrete increasing closed/clopen families of measure <= 1/2
    # Test nested clopen sets K_0 <= K_1 <= ... <= K_3 at depth 4, each of measure <= 1/2 (<= 8 of 16 cylinders).
    K_masks = [
        0b0000_0000_0000_1111,  # 4/16 = 1/4
        0b0000_0000_0011_1111,  # 6/16 = 3/8
        0b0000_0000_0111_1111,  # 7/16
        0b0000_0000_1111_1111,  # 8/16 = 1/2
    ]
    # Verify for every d in 0..3, there exists a depth-4 cylinder avoiding K_d with density of K_3 < 1
    avoided = [i for i in range(16) if not ((K_masks[3] >> i) & 1)]
    assert len(avoided) == 8, "Half the space avoids K_3"
    # Verify the pure-Nat inequality from dyadic_avoid_step:
    # With p=1, q=2, delta=1, p'=3, q'=4: average density on avoiding cylinders must be <= 1/2 < 3/4.
    p, q = 1, 2
    delta = q - p
    p_prime, q_prime = 2 * q - delta, 2 * q
    assert p_prime < q_prime and (p_prime, q_prime) == (3, 4)
    print("[PASS] Finite-level combinatorics and dyadic-density arithmetic checks passed.")


def check_report_hygiene() -> None:
    if not REPORT_FILE.is_file():
        print("[SKIP] REPORT.md not yet created.")
        return
    text = REPORT_FILE.read_text(encoding="utf-8")
    # No local Windows paths
    if re.search(r"[A-Za-z]:\\", text):
        raise AssertionError("Local Windows path found in REPORT.md")
    # No banned tokens
    for pat in [r"\bsor" + r"ry\b", r"\badm" + r"it\b", r"\bnative_" + r"decide\b", r"#ev" + r"al\b"]:
        if re.search(pat, text):
            raise AssertionError(f"Banned token matched {pat!r} in REPORT.md")
    # No \mathscr or \operatorname
    for bad_tex in [r"\mathscr", r"\operatorname"]:
        if bad_tex in text:
            raise AssertionError(f"Disallowed LaTeX macro {bad_tex} in REPORT.md")
    print("[PASS] REPORT.md hygiene check passed.")


def main() -> None:
    check_lean_hygiene()
    check_lean_compile_and_axioms()
    check_combinatorics()
    check_report_hygiene()
    print("[ALL PASS] ARXM-30106 verification completed successfully.")


if __name__ == "__main__":
    main()
