# Actual global boundary regularity: classification and all-kernel checkpoint

Owner Codex proof engineer, `agent/codex`, exclusive directory
`research/git_codex/actual_global_boundary_regularity/`.
Checkpoint proof and verification commit: `e8a29d90aae845803df326b1218c4b134c150de5`.

## Compiled checkpoint

- `interior_kernel_isInteriorPoint`: the actual interior kernel lies in the
  original native interior. This uses `F.interior.interior` on the original
  chart target, q's real radii and `A.sameI`. It does NOT claim W boundaryless.
- `bottom_not_mem_top_kernel` and `top_not_mem_bottom_kernel`: the opposite
  actual endpoint cannot lie in ANY opposite-end kernel, because the literal
  half-handle heights are `1-e*t/2 >= 1/2` and `e*t/2 <= 1/2`. These do NOT
  misuse the two-selected-box disjointness `F.opposite` as a global statement.
- `bottom_isBoundaryPoint` / `top_isBoundaryPoint`: the actual native boundary
  classification `CappedBoundary.boundary_eq_ends` supplies the exact obstruction
  to an endpoint lying in an interior kernel.
- `bottom_mem_allKernels_iff` / `top_mem_allKernels_iff`: endpoint membership in
  the union of ALL joint kernels is equivalent to membership in SOME kernel of
  the SAME end. No nonempty-stratum assumption is added.
- `jointFunction_bottom_noncritical_on_allKernels` / top counterpart: the above
  exact classification composes with Codex `fa28cc10`'s true own-end restriction
  regularity. In the original global moving band, the original E4 boundary
  restriction is noncritical at every endpoint lying in any joint kernel.

## Exact remaining composition

The two full end-wide terminals require DS077's independently assigned
off-allKernels boundary-strip producer, critical-fibre capture, baseline end
identities and isolated original f0/f1 bands. That source is under active work
and is NOT replaced here with a regularity hypothesis, `sorry`, new axiom or
duplicated proof. The final composition is the actual point-membership split
against `allKernels A`. This checkpoint does NOT yet assert those two global
terminals or any boundary-preserving flow.

## Actual verification

Official Lean4.35 `BoundaryKernelClassification-002` and `BoundaryOnKernels-001`
compile exit0, zero warnings, terminal axioms standard3. `Audit-001` checks all
nine owned declarations with the transitive axiom gate, unsafe/partial/
implementedBy gate and absence of owned axioms, and prints exact terminal types.
Source hashes and exact receipts are in `VERIFICATION.json` and `build/`.
Failed author attempts remain distinct from successful receipts.

No old source, architecture or completion estimate was changed. No ambient
noncriticality was substituted for boundary-restriction noncriticality. No
claim about whole-upper comparison, proper h-cobordism product, Whitney disk
existence, DET or the original Poincare theorem is made.
