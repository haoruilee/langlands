#!/usr/bin/env python3
"""Reject missing declarations and any transitive axioms beyond Lean's standard three."""
import pathlib, re, sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
audit = pathlib.Path("Functoriality/LiuV3/Audit.lean").read_text()
expected = set(re.findall(r"^#print axioms\s+([\w.]+)\s*$", audit, re.M))
if not expected:
    raise SystemExit("No audit declarations: refusing to pass")
log = pathlib.Path(sys.argv[1]).read_text()
if re.search(r"(?m)^.*\berror:", log):
    raise SystemExit("Lean reported an error")
rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.S)
actual = {}
for name, body in rows:
    axioms = {a.strip() for a in body.split(",") if a.strip()}
    if axioms - allowed:
        raise SystemExit(f"FORBIDDEN {name}: {sorted(axioms - allowed)}")
    if name in actual and actual[name] != axioms:
        raise SystemExit(f"Inconsistent audit for {name}")
    actual[name] = axioms
if expected - actual.keys():
    raise SystemExit(f"Missing audit results: {sorted(expected - actual.keys())}")
for name in sorted(expected):
    print(f"{name}: {', '.join(sorted(actual[name])) or '(none)'}")
print(f"PASS: {len(expected)} listed declarations, standard axioms only.")
print("Intermediate proof audit ONLY. This does not certify Lemmas 8.1 or 11.1.")
