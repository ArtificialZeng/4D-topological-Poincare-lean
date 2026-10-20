# Four-dimensional regular embedded arc avoiding finite smooth curves

Exclusive scope `research/git_codex/four_dimensional_arc_avoidance/`.
No Git/index or Engine operations, no changes to frozen prior/other/reference source.

In the SAME genuine smooth boundaryless four-manifold `M,I4`, let `D` be
open and `c : Fin m → ℝ → M` a finite family of C∞ curves. Define the
literal compact obstacle

```lean
K = ⋃ i : Fin m, c i '' Set.Icc (0 : ℝ) 1
```

Given `p ≠ q`, `p ∈ D \ K`, `q ∈ D \ K` and `JoinedIn D p q`, prove an
actual full-real smooth regular embedded interval arc with endpoints p,q
and interval image in `D \ K`. Neither `JoinedIn (D \ K) p q` nor a
thin-complement-connectivity certificate may be a final input.

First prove actual avoidance connectivity. Reuse the exact reference
`isPathConnected_ball_diff_thin` proof (GeneralPosition.lean:1337), with
dimension4 and one-dimensional smooth parameter covers generated from the
supplied curves in actual charts. Local complement paths plus the connected
range of the original path prove the required global JoinedIn in D\K;
global connectedness of D is not assumed. Then consume the already-proved
`ActualFourDimensionalEmbeddedArc.exists_regular_embedded_arc` unchanged.

Consumer: sequential selection of finite mutually disjoint actual attaching
arcs with distinct feet. Neat level feet, framed tubes and handle exchanges
remain later tasks. No Morse strip, gradient supplier, n≥6 Whitney condition
or desired embedding is introduced as an assumption.
