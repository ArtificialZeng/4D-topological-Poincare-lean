# Full middle-face planar inverse of the actual outside base

This research batch has one Lean proof source, `CutFacePlanarChart.lean`, with 32 public declarations. It imports only frozen canonical modules and Mathlib. The parent project baseline is canonical 463; no canonical, reference, configuration or previously frozen source is changed.

The actual map is the existing `BoundaryPeriodicOutside.gamma`, in its original `(s,u)` parameters. At every real `u`, its derivative at `(1/2,u)` is, in real/imaginary output coordinates,

```
[ -3 + (9/8) sin(u/2)                     0 ]
[                  0  -(7/32) sin(u/2)-1/4 ]
```

The diagonal entries are at most `-15/8` and `-1/32`. Their actual Jacobian is at least `15/256 > 0`, for all real `u`, with no small-parameter hypothesis. The midpoint itself is exactly `I * CocoreAttachmentChart.height u`.

`localChart u` is an `OpenPartialHomeomorph (Real × Real) Complex` obtained from the real strict inverse-function theorem applied to that actual invertible derivative. Its forward function is literally `gamma`; the center belongs to its source, its actual image belongs to its target, and the source/target inverse identities are proved. `exists_openEmbedding` exposes the produced genuine open neighborhood. In particular, every original real parameter of the closed normal disk is included in the quantified range.

The theorem is about the planar formula and its genuine local inverse. For large `u` it does not assert membership in a physical outside patch. It does not yet identify the full three-dimensional tube seam, prove whole-union membership, establish local flatness, or prove Kirby-zero framing. Under the later parameter `s=1/2-2*tau`, the longitudinal derivative is `6-(9/4) sin(u/2)`; the planar determinant changes by the factor `-2`. These two coordinate orientations must not be confused.

Run the fresh author gate from the project root:

```
python3 research/cut_face_planar_chart/verify.py
```

The gate rebuilds the complete source with official Lean 4.35.0 into fresh batch objects, queries all 32 public declarations, checks for forbidden proof tokens and unresolved imports, and compares the full actual import-header source/configuration hashes. `source-freeze.json` binds the proof source; `evidence/verification.json` records the terminal result. Independent review is separate.
