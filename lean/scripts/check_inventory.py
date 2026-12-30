"""Validate a Lean axiom report against the public exterior-flow theorems.
Version 0.20, 2026-12-29. Include declarations qualified by the name of their predicate.
Copyright (C) Dave Goel 2026--now. See LICENSE.
"""
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'ExteriorFlow\.([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
DECLARATION = re.compile(r"^(?:theorem|lemma)\s+([\w.]+)", re.M)
BANNED = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern)\b")


def declarations(folder):
    names = set()
    for source in sorted(folder.glob("*.lean")):
        content = source.read_text(encoding="utf-8")
        if BANNED.search(content):
            raise ValueError(f"Unexpected proof escape or axiom in {source}")
        names.update(DECLARATION.findall(content))
    if not names or "conditional_results" not in names:
        raise ValueError("Missing combined theorem")
    return names


def validate(names, report):
    checked = set()
    for name, raw in REPORT.findall(report):
        used = set(filter(None, map(str.strip, raw.split(","))))
        if used - ALLOWED or name in checked:
            raise ValueError(f"Unexpected dependencies or duplicate report for {name} {used}")
        checked.add(name)
    if checked != names:
        raise ValueError(f"Inventory mismatch {sorted(checked ^ names)}")
    return len(checked)


def test():
    assert DECLARATION.findall("theorem Path.bound : True := trivial") == ["Path.bound"]
    good = "'ExteriorFlow.result' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert validate({"result"}, good) == 1
    for report in ("", good + good, good.replace("propext", "other"), good.replace("result", "wrong")):
        try:
            validate({"result"}, report)
        except ValueError:
            continue
        raise AssertionError(report)
    print("Inventory tests passed")


def main():
    if sys.argv[1:] == ["--test"]:
        test()
        return
    report = sys.stdin.read()
    print(report, end="")
    names = declarations(Path(__file__).resolve().parents[1] / "ExteriorFlow")
    print(f"Checked {validate(names, report)} public theorems")


if __name__ == "__main__":
    main()
