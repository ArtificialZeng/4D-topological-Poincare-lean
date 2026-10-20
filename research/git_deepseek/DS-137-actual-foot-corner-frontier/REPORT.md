# DS-137 actual foot-corner frontier

Status: **DS-137 primary target complete**. The parent relative-handle/global
assembly is not claimed complete.

## Genuine result

`Poincare4D.ActualFootCornerFrontier.exists_actual_foot_corner_frontier`
has exactly the original binders and target, with no extra certificate
hypotheses.  For every `F : BoundaryCompatibleFamily C g iota` and finite
`x`, it supplies one `epsilon` with

* `0 < epsilon`, `epsilon <= 1/8`, and `epsilon <=` the DS136 corner width;
* for `norm v < R` and `|t| < epsilon`, actual chart source and `D` safety,
  plus the **actual** frontier equivalence
  `A(t,v) in frontier (enlargedTail (halfFamily F))` iff
  `(t = 0 and r <= norm v) or (0 <= t and norm v = r)`;
* for `norm v < R` and `|t - 1| < epsilon`, the same source/`D` safety,
  plus the terminal equivalence with
  `(t = 1 and r <= norm v) or (t <= 1 and norm v = r)`.

Here `A = (F.halfspaces x).chart`, `R = (parentTube F x).radius`, and
`r = halfRadius F x = R/2 > 0`.  The joint seam `t = 0/1`, `norm v = r` is
included.  `epsilon` is `min` of the DS136 width and `1/8`; no new
assumption is introduced.

## Proof pieces

* `frontier_transport`: genuine local transport of topological frontier
  through the chart partial homeomorphism, using
  `OpenPartialHomeomorph.preimage_frontier` and locality of frontier on an
  open parameter set.
* `frontier_modelInitial`, `frontier_modelTerminal`: exact two-face model
  frontiers for the closed unions
  `{t <= 0 or norm v <= r}` and `{1 <= t or norm v <= r}`, for `0 < r`.
  The proof computes the closure of the open complement and uses
  `closure_norm_gt`; it is the true sup-norm model, not an invented
  Euclidean sphere.
* `exists_actual_foot_corner_frontier`: applies the DS136 actual membership
  and source/`D` safety on the open box `|t| < epsilon`, `norm v < R`, then
  transports the exact model frontier to the actual enlarged tail.

## Verification

* Primary build: `build/ActualFootCornerFrontier-005.json`, exit code `0`,
  source stable, no `sorry`/`admit` in the module.
* Axiom audit: `build/Audit-001.json`, exit code `0`; all 23 owned
  declarations use only `propext`, `Classical.choice`, `Quot.sound`.
* No edits to DS135/DS136 or unrelated scopes.  No Git writes.

## Next

Use the actual two-face corner equation as input to relative(1)-handle
boundary rounding and the actual 5D trace.  Do not infer the full product,
cancellation, or DET from this local theorem.
