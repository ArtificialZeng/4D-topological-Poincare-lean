#!/usr/bin/env python3
"""Generate only the standard owned Lean audit for explicit local modules."""
from pathlib import Path
import re
import sys

scope = Path(__file__).resolve().parent
modules = sys.argv[1:]
if not modules or len(set(modules)) != len(modules):
    raise SystemExit("Give each existing owned mathematical module exactly once")
for module in modules:
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module) or module == "Audit":
        raise SystemExit("Only simple explicit local module names, excluding Audit")
    if not (scope / (module + ".lean")).is_file():
        raise SystemExit("Missing local mathematical source: " + module)
imports = "\n".join("import " + m for m in modules)
targets = ", ".join("`" + m for m in modules)
body = '''import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := TARGETS
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        count := count + 1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\\t{m}\\t{n}\\t{isPrivateName n}\\t{n.isInternalDetail}\\t{axs}"
  unless targets.all seen.contains do throwError "Missing module in all-owned audit"
  if count == 0 then throwError "No owned mathematical declarations"
  liftIO <| IO.println s!"COUNT\\t{count}"
'''.replace("TARGETS", "#[" + targets + "]")
(scope / "AuditDistinct.lean").write_text(imports + "\n" + body)
print("Generated explicit all-owned Audit for:", ", ".join(modules))
