# Actual co-core attachment height

**FINAL AUTHOR PASS**, one proof source / 17 public declarations, official Lean 4.35.0. All proof sources in this batch are frozen. No canonical, reference, configuration, or previous frozen proof source was changed.

Namespace: `Poincare4D.CocoreAttachmentChart`.

The actual function is `height u = (7/16) * cos (u/2) - u/4`. The source proves its actual derivative, the global upper bound `deriv height u ≤ -1/32`, and strict antitonicity. The cosine bound gives the two explicit affine estimates `-7/16 - u/4 ≤ height u ≤ 7/16 - u/4`, from which both opposite infinite-end limits are proved. Surjectivity is obtained directly by the intermediate value theorem, with the interval bracket points `-4*y+4` and `-4*y-4`; it is not an assumption. The resulting order isomorphism into the order-dual real line supplies the genuine `heightHomeomorph : ℝ ≃ₜ ℝ`, whose forward function is exactly `height`.

The final two lemmas match the existing actual `ActualParentKirbyBridge.tubeCutDisk` formula without changing its parameterization:

- `tubeCutDisk_height negative w`: the height is `height (w : Plane).re`.
- `heightHomeomorph_symm_tubeCutDisk negative w`: applying the global inverse to this actual height recovers `(w : Plane).re` exactly.

Useful additional interfaces are `hasDerivAt_height`, `deriv_height_le`, `strictAnti_height`, `tendsto_height_atTop`, `tendsto_height_atBot`, `heightHomeomorph_apply`, and the two inverse identities.

`evidence/verification.json` records a fresh whole-source compilation with exit 0 and empty diagnostics, all 17 public axiom queries using only `propext`, `Classical.choice`, and `Quot.sound`, 4,989 actual import-header source files and 5,025 tracked hashes unchanged, exact freeze agreement, and zero forbidden tokens or unresolved imports. The exact public queries, fresh object, logs, commands, environment, and before/after source hashes are retained. This batch has only canonical dependencies and no raw dependencies.

This establishes the real-coordinate part needed to recognize the actual cut-tube attachment disk inside the co-core lateral boundary. It does not itself construct that full two-dimensional boundary chart, prove that the entire dumbbell is a three-ball or locally flat, or assert standard ambient placement, preferred longitude, or Kirby zero framing.
