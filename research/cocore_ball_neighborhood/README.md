# Actual ambient ball neighborhoods of the two cut co-core feet

Author verification: **PASS**, official Lean 4.35.0. The complete single
source compiles with zero diagnostics; all 19 public declarations use only
`propext`, `Classical.choice`, `Quot.sound`. All 5,045 actual import-header
sources and 5,082 tracked source/config/checker hashes are unchanged. No
forbidden proof tokens or unresolved imports occur. Independent cell peer
review has been requested; author verification is not independent review.

The frozen proof source is `CocoreBallNeighborhood.lean`, SHA256
`d35b9fce04770a784dcf95a28d6721da33d63058e65468063a5e4404bdf8b9ed`.
Only canonical baseline 450 modules are imported. The import-only migration
preserved the mathematical body exactly. Run
`python3 research/cocore_ball_neighborhood/verify.py` from the workspace root.
Full source/object/axiom/hash records are in `evidence/verification.json`.
The checker uses new own objects and excludes hidden package candidates.

The source constructs the actual whole-domain map

```
E3 --CocoreBall.ambientHomeomorph.symm--> E3
   --CocoreBall.linearCoordinates.symm--> R × C
   --CocoreSphereChart.chart negative b--> S3.
```

This is an open embedding with the exact same open-hemisphere range as the
previous literal chart. It uses the existing actual global ambient
homeomorphism of the convex compact co-core cylinder, whose existence and
ball-image properties were proved in canonical `CocoreBall`; no desired
foot or ball-neighborhood condition is supplied as a hypothesis.

`ambientChart_restrict` proves equality on the complete closed unit ball
with the same actual `sphereCocore` composed with the same canonical
`CocoreBall.parameterization`. `image_closedBall` identifies the entire
closed-ball image with the literal actual foot.

`image_openBall` gives its interior in the whole S3, using the actual open
map's preimage-interior equality and global injection. `image_sphere` gives
the actual frontier in the whole S3. Its proof uses compactness and
closedness of the full closed-ball image, then injection and image of set
difference; it does not assume that a frontier in an open hemisphere is
automatically the global frontier. Corresponding exact preimage identities
are also public.

These are real ambient ball coordinates for each individual foot. The
batch does not assert a simultaneous standard-pair comparison, identify
the dumbbell union as a three-ball, prove a preferred normal gauge or Kirby
zero framing, or establish Casson-handle standardness.
