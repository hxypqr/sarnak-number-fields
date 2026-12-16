"""Run Lean on the audit entry point and restrict its printed axiom dependencies."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
audit = root / "Audit.lean"
targets = set(re.findall(r"^#print axioms (\S+)$", audit.read_text(encoding="utf-8"), re.M))
if not targets:
    sys.exit("No Lean declarations selected for audit")
allowed = {"propext", "Classical.choice", "Quot.sound"}
result = subprocess.run(["lake", "env", "lean", audit.name], cwd=root,
                        text=True, encoding="utf-8", stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT)
print(result.stdout)
if result.returncode:
    sys.exit(result.returncode)
checked = set()
for name, deps in re.findall(r"'([^\s]+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout):
    used = {item.strip() for item in deps.split(",") if item.strip()}
    if used - allowed:
        sys.exit(f"{name} uses unexpected axioms {used - allowed}")
    checked.add(name)
checked.update(re.findall(r"'([^\s]+)' does not depend on any axioms", result.stdout))
if targets != checked:
    sys.exit(f"Audit declarations differ from expected set {targets ^ checked}")
print(f"Checked {len(checked)} declarations against the standard axiom list.")
