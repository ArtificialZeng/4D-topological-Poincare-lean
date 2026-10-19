# Actual complete one-handle attaching-trace assembly

Status: author-compiled, exact original trace consumer proved; full relative
handle differential comparison remains open. Original Freedman theorem remains
unproved in Lean. No public push or integration acceptance is claimed here.

- `SeparatedTraceGerms.lean` constructs a unique actual uniform regular germ
  on the union of two closed disjoint spatial subsets. The original germs,
  actual regular representatives, and uniform-neighborhood equality are used.
  It also pastes prescribed geometric homotopies with the original endpoints.
- `SeparatedTraceSSet.lean` derives naturality from uniqueness, for arbitrary
  original simplicial parameters. Both complete chosen component homotopy
  maps are preserved, not merely their endpoints or homotopy classes.
- `OneHandleTraceAssembly.lean` consumes DeepSeek DS042's actual two-disk
  decomposition and returns maps and homotopies on the original named
  `LashofHandleContract.attaching`. Its two terminal theorems have no assumed
  desired comparison, filler, compatibility certificate or replacement family.

The only component-homotopy inputs are the actual prescribed data to be
assembled. The theorem constructs the whole original attaching homotopy.
It does not claim construction of a differential comparison inverse.

Actual build: official Lean 4.35.0, three new modules, zero warnings. The 15
public owned declarations print only `propext`, `Classical.choice`, `Quot.sound`.
Exact final source receipts are recorded in `author-verification.json` and
`build/`. Old failed development attempts are preserved and are not accepted
proof evidence. No inherited library was rebuilt.

Reproduction order with the inherited compiled banks in `environment.json`:

```sh
python3 compile.py SeparatedTraceGerms.lean SeparatedTraceGerms
python3 compile.py SeparatedTraceSSet.lean SeparatedTraceSSet
python3 compile.py OneHandleTraceAssembly.lean OneHandleTraceAssembly
```

Run from this directory. The external DS042 object bank must correspond to
`13c1b8af63b27316bf763b3ad9dcb4b19fcbbf16`; it was already compiled by its
author and is consumed read-only. Exact source identity was checked at intake.

Authorship: Codex constructed uniform-germ/simplicial/whole-homotopy assembly;
DeepSeek independently proved the actual endpoint closedness, disjointness,
cover equation and nonempty witnesses. Source lineage and continuation are in
`CONTRACT.md` and the handoff. Full relative comparison still needs the actual
whole-core and component differential equivalences and formal trace assembly.
