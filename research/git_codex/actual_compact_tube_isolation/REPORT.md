# Actual N4d.2 compact whole-tube isolation — author result

**Proved and compiled, with explicit global zero-section input.** This is a compactness leaf on the route to whole marked 2/3 matching. It does not produce the global geometric singleton N5 premise, framing comparison, old fixed-radius matching, cancellation, or the original Freedman theorem.

Scope: `research/git_codex/actual_compact_tube_isolation`, branch `agent/codex-desk`. No foreign writes, dependency rebuild, model launch, UI action or push.

## Actual proved declarations

Namespace `Poincare4D.ActualCompactTubeIsolation`:

| Declaration | Source | Meaning |
|---|---|---|
| `compact_parameter_isolation` | `source/IsolationCore.lean` | For continuous f:A×Y→X, g:B×Z→X, compact Y,Z and Hausdorff X, exclusion of bad parameter pairs at (a₀,b₀) persists uniformly on a product of neighborhoods of a₀,b₀. |
| `compactTubeIsolationTarget_holds` | same | For arbitrary normed additive normal spaces E,F, two continuous tubes with compact parameter spaces, and positive open normal radii, outputs positive smaller radii whose whole closed restricted tubes meet only inside the prescribed open parameter patches. No finite dimensionality is needed. |
| `nativeTubeIsolationTarget_holds` | same | Literal `NormalSphereProduct r₂/r₃` and original S² parameters. At-most-one zero-section intersection at specified y₀,m₀ implies isolation into any prescribed open neighborhoods of those parameters. |
| `cutTubeIsolationRawTarget_holds` | `source/IsolationRaw.lean` | Exact original N3/N4a raw consumer. It constructs the SAME actual C₂,C₃,H₂,L,B₃,Θ₃,Tτ,Ts, retains every old incoming-marking/gluing equation, then supplies e₂<r₂,κ₂ and e₃<r₃,κ₃ under the explicit original zero-section uniqueness input. |

The complete frozen types are in `IsolationTarget.lean` and `IsolationRawTarget.lean`. Freezes: `abb9209258069df6ce8ea95e597d95ac953b399e` (generic/native) and `f240e58350a744ab5fcef37d1ad2bf36aa33b997` (original raw consumer). Both source hashes remain unchanged.

## Proof, not an isolation assumption

Define the bad closed subset of `(A×B)×(Y×Z)` by equality of f and g together with the parameter pair outside V×W. The equality locus is closed because X is Hausdorff. The bad parameter condition is closed because V,W are open. The projection to A×B is closed since Y×Z is compact; this is the existing Mathlib theorem `isClosedMap_fst_of_compactSpace` (`Mathlib/Topology/Maps/Proper/Basic.lean`). The zero-section hypothesis places (a₀,b₀) outside this projected closed set. A product of neighborhoods in its open complement gives uniform isolation.

For actual normal balls, `Metric.mem_nhds_iff` supplies positive metric radii. Halving the minimum of each radius and the original normal radius converts strict open neighborhoods to the required bounds on ALL closed normal-disk parameters. Native sphere specialization uses compactness of the actual `CellBoundary 3`. No tube injectivity, immersion, local transversality, distance on X or already-established successful isolation is assumed.

The native premise is at-most-one intersection, not existence: it is also sufficient when the cores are disjoint. This is appropriate for the isolation conclusion and does not claim N5 has been established. A later application with an actual N5 meeting simply supplies the stronger known premise.

## Exact original-data consumption

The raw proof invokes `ActualMeridianLocalNormalForm.cutTubeRawTarget_holds` ONCE and keeps that witness package. It does not choose a second independent Ts and identify it with the original one. Its T₂ is the literal `actualIndexTwoBeltTubeDiffeomorph` for p₂ on `FullLevel U g s`, using the SAME R₃,A₀,hs level structure. Ts is the actual cut-height p₃ tube transported by SAME B₃ to s.

Every original incoming closed-normal parameter w₃ retains

```
H₂ (L⁻¹ ⟨allCellMap (Θ₃⁻¹ w₃), hLower⟩) = Ts(w₃.normal,w₃.sphere)
```

as original W points, and the exact iterated-adjunction cell/lower equality. The Θ₃ forward-coordinate laws, actual source chart and radius equality, cut tube point formula, same-band transport, and inverse transport law are retained too.

The added output gives, for every normal parameter of BOTH full sphere tubes with norms ≤e₂,e₃, equality of their points implies y∈V₂ and m∈V₃. The outputs are additionally shrunk below the ORIGINAL marked κ₂ and κ₃ using their existing positive-radius producers.

**How the live N4d.1 author should consume this:** apply `nativeTubeIsolationTarget_holds` directly to that author's ALREADY CHOSEN same T₂,Ts and open marked graph neighborhoods. The generic theorem accepts arbitrary given continuous tubes, so no new witness choice occurs. The raw theorem independently certifies that these inputs are supplied by the original N3/N4a chain; it is not a reason to identify two separately chosen raw existential packages. Root will coordinate the join.

## Validation

Official Lean 4.35.0. Source-bound receipts:

- `build/IsolationTarget-002.json`: generic/native targets, exit 0.
- `build/IsolationCore-001.json`: all three compactness/native proofs, exit 0, no warnings.
- `build/IsolationRawTarget-001.json`: full original target, exit 0.
- `build/IsolationRaw-001.json`: exact original proof, exit 0, two style warnings recommending `let` instead of `letI`.
- `build/IsolationAudit-001.json`: **ALL23, five modules, zero private and 15 generated declarations; std3/private/generated/safety PASS**, exit 0.

The gate traverses EVERY owned declaration by module, including generated/private names, collects transitive axioms and permits only `propext`, `Classical.choice`, `Quot.sound`. It rejects owned axioms, unsafe, partial and implementedBy. Key producers have actual `#print axioms` output. Current source, accepted snapshots, logs and output hashes match their receipts. No full library rebuild or bank hash was run. Exact N4a source/object hashes match the author's successful receipts in `SOURCE_PINS.json`.

One failed target attempt is preserved: `IsolationTarget-001` used the wrong fully qualified namespace for CellBoundary. It was fixed before the target freeze; the accepted source and kernel audit have no sorry dependency. No failure or warning was erased.

## Remaining obligations

- This produces OUTPUT smaller normal radii; it does not say the original fixed κ₂,κ₃ already have no remote entries.
- This restricts the existing tubes. It does not modify/reparametrize the original full handles or extend any chosen normal marking across them.
- Whole selected-tube isolation is conditional on actual global zero-section uniqueness. Whitney disks/DET and any handle-slide producer of that condition remain missing.
- The N4d.1 live author separately owns the actual full tube germ and measured normal-frame block. This packet does not duplicate it.
- Other original cells, all-W collar reinsertion, prescribed framing compatibility, marked pair cancellation, proper product and original theorem remain open.

Author-compiled candidate; no independent mathematical acceptance is claimed here. Build caches remain local and excluded from Git.
