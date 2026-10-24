# Original C3 corner: actual disk chart and native local immersion

This is a local positive-sign result in the Freedman1982 pp385/388 C3 preparation route. The full topological Poincaré theorem, Casson standardness, Whitney disks and DET are NOT proved here.

## What was actually proved

`Poincare4D.ActualC3CornerSourceChart.sourceChartTarget_holds` constructs a genuine open partial homeomorphism into the SAME `OriginalExpandedDisk T w`. That space is the actual closed disk produced by gluing the child disk and truncated cylinder, not the disconnected pre-gluing Sum declared to be a manifold. The map `f` satisfies `f (originalDiskGluing T w z) = truncC3Map T w z` for EVERY original source point.

The source coordinates are the actual `cornerRadii`; their explicit inverse is consumed from Codex-3. The radius domain contains (7/64,7/64), corresponding to original (t,r)=(1/8,1/8). The source chart is open because the actual original gluing map is quotient and every entire fiber over the selected chart is a singleton; restricted injectivity alone would not suffice.

`cornerNativeTarget_holds` and literal `cornerNative_exact_consumer` use Claude's ONE original native `ieFamily` chart, with fixed translation, on an open neighborhood of that point. The same original map in the new source chart is `MDifferentiableAt` with injective `mfderiv` at EVERY point in that neighborhood. Its native coordinate map is affine with the original crossing angles. Both sides of r=1/8 are retained.

## Validation

Seven final source-bound Lean4.35 receipts: Target001, Core002, Main004, NativeTarget002, NativeCore002, NativeMain001, Audit001; all exit0 and zero warnings. All 58 owned declarations (including20 generated) pass std3. The actual transitive proof closure contains83414 constants, no unsafe; 5 pre-existing core implemented_by annotations are observed, none owned. Frozen exact types and literal raw consumer compile. No sorry/admit/new axiom was accepted. Failed experimental compile logs are retained and are not evidence of acceptance.

Supplier proof commits: Codex-3 c604f064736344dd45494fc08dbec94ecb2092b1; Claude-Q2c259e34e. The original suggested rectangle was too wide; Claude correctly used (1/16,3/16) × (31/256,33/256). That still crosses the corner and includes the chosen center.

A second agent checked the NEW assembly/readout semantics and returned LIMITED PASS. It authored the radius supplier, so this is not represented as a second independent review of its own radius proof. Human expert semantic acceptance remains absent.

## Remaining scope

- Negative plumbing sign is not supplied.
- This is a local topological source chart that regularizes this map locally; no global compatible smooth source atlas is declared.
- No statement that the old (t,r) parametrization is differentiable at the corner.
- Child/cylinder seam, end seams, global immersion, self-transversality and prescribed normal framing remain separate obligations.
- No embedded Whitney disk, Whitney move, DET, actual 2/3 handle cancellation, global product, infinite Casson standardness, or final original theorem follows just from this module.

## Consumer and reproduction

Prepend this scope's `objects` and use the full pinned LEAN_PATH in `environment/environment.json`. Import `CornerNativeMain`. `python3 environment/build.py <Module>` uses official Lean with finite time/RSS guards and immutable source-bound receipts; suppliers must have their pinned compiled objects available. Do not rebuild or mutate supplier source as part of a routine consumer run.
