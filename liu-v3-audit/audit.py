#!/usr/bin/env python3
"""Reject missing declarations and any transitive axioms beyond Lean's standard three."""
import pathlib, re, sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
audit = pathlib.Path("Functoriality/LiuV3/Audit.lean").read_text()
print_lines = re.findall(r"(?m)^\s*#print\s+axioms\b.*$", audit)
expected = set()
for line in print_lines:
    m = re.fullmatch(r"\s*#print\s+axioms\s+([A-Za-z_][\w.]*)\s*", line)
    if not m:
        raise SystemExit(f"Unparseable audit line (use plain names only): {line!r}")
    expected.add(m.group(1))
if not expected:
    raise SystemExit("No audit declarations: refusing to pass")
# The committed allowlist record pins the declaration set: removing a #print line must fail.
record = pathlib.Path("liu-v3-audit/axiom-audit.txt")
if record.exists():
    pinned = set(re.findall(r"(?m)^(LiuV3\.[\w.]*): ", record.read_text()))
    if pinned - expected:
        raise SystemExit(f"Declarations dropped from Audit.lean: {sorted(pinned - expected)}")
log = pathlib.Path(sys.argv[1]).read_text()
if re.search(r"(?m)^.*\berror:", log):
    raise SystemExit("Lean reported an error")
if re.search(r"\bsorryAx\b", log) or "declaration uses 'sorry'" in log:
    raise SystemExit("sorry present in log")
# Check every axiom list in the log, independently of whether its name parses.
for body in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log, re.S):
    axioms = {a.strip() for a in body.split(",") if a.strip()}
    if axioms - allowed:
        raise SystemExit(f"FORBIDDEN axioms in log: {sorted(axioms - allowed)}")
rows = re.findall(r"(?m)^'(.+?)' depends on axioms:\s*\[([^\]]*)\]", log)
rows += [(n, "") for n in re.findall(r"(?m)^'(.+?)' does not depend on any axioms", log)]
actual = {}
for name, body in rows:
    axioms = {a.strip() for a in body.split(",") if a.strip()}
    if name in actual and actual[name] != axioms:
        raise SystemExit(f"Inconsistent audit for {name}")
    actual[name] = axioms
if expected - actual.keys():
    raise SystemExit(f"Missing audit results: {sorted(expected - actual.keys())}")
for name in sorted(expected):
    print(f"{name}: {', '.join(sorted(actual[name])) or '(none)'}")
print(f"PASS: {len(expected)} listed declarations, standard axioms only.")
print("Axiom audit only: faithfulness of the statements to the paper is reviewed separately (README.md, Lemma11_1Main.lean).")
