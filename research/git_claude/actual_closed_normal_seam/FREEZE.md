# Freeze — CL-ACTUAL-CLOSED-NORMAL-SEAM

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`. Probe run 002 compiled the same Target without receipts;
run 001 failed on an ambiguous `Ambient` open, which was fixed by removing that open.

Definitions:
- `closedSource = {R − 1/32 < ‖z‖ < R + 1/32, ‖w‖ ≤ r}`, using the canonical `GlobalPlumbingSeam.width`, with the WHOLE
  closed normal disk. `lowPiece` is `‖z‖ ≤ R`; `highPiece` is `‖z‖ ≥ R`.
- `closedSeamMap negative b`: on the low piece, `localInclusion (GlobalPlumbingSeam.tubeMap negative b (lowTube p))`;
  on the high piece, `outsideInclusion (highOutside b p)`, where `highOutside b p = (center b + z, w)`.
- `finiteClosedSeamMap sign a`: on the low piece, `FiniteKinkPlumbing.localInclusion sign a.1 (tubeMap …)`; on the
  high piece, `outsideInclusion sign (translatedOutside a.1 (highCorridor a.2 p))`.
- Well-definedness lemmas `highBase_mem`, `highBase_mem_corridor` and `not_low_mem_high` are the strict file's own
  arguments. They use the base bound only.

`closedNormalSeamTarget` has three parts:
- **(0) Source.** It is the open base band ∩ the closed normal disk, and `¬ IsOpen closedSource`.
- **(1) One original kink.** For every sign and side:
  - continuous, injective, `IsOpenEmbedding` for the inherited topology;
  - literal low formula (`closedRealization = if b then signedSwap else id`) and high formula (`center b + z`, `w`);
  - in `boundarySet` iff `‖w‖ = r`;
  - every port `(z,w) : Torus` has a source point with `F = localInclusion (localPorts (b,p)) =
    outsideInclusion (outsidePort b p)`;
  - every strict `GlobalPlumbingSeam.Source` point and every boundary `GlobalPlumbingBoundarySeam.Source` point lies
    in `closedSource`, and `F` equals the canonical `seamMap` / `boundarySeamMap` there.
- **(2) Every finite sign and label.**
  - `∃ L` into `CommonSpace`, an `IsOpenEmbedding`, with `oldMap ∘ L = ⟨a.1, F⟩` and `finiteClosedSeamMap =
    actualMap ∘ L`;
  - `finiteClosedSeamMap` is an `IsOpenEmbedding`;
  - literal low/high representatives, high coordinates `(center a + z, w)`;
  - in `FiniteKinkBoundary.boundarySet` iff `‖w‖ = r`;
  - every finite closed port is covered, by both `localInclusion` and `outsideInclusion (outsidePort ⟨a,p⟩)`.

No success premise. NOT claimed: full Stage PS, framing, DET, infinite Casson.
