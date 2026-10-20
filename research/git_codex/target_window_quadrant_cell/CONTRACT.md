# Actual target-cell design gap and approved frontier checkpoint

Root approval: after reading the proposed literal straight-quadrant region and its six raw boundary carriers, root explicitly declined a six-face package. It approved a genuine radial-approach proof of the actual coface lateral frontier. Parent `FullProductExists` stays OPEN.

## Source evidence and rejected candidate

- Frozen `E2-TORUS-ROUTE.md`, step 6, lines 66–69 says only: four quadrant cells; groove filling in `tubeChart` coordinates; eight half-faces; planar Schoenflies and a ball extension. It gives no literal cell inequalities or face incidence theorem.
- `PSI-BLUEPRINT.md`, lines 110–123 describes meridian disks `D_A` in `Im q=0` and `D_B` in `Re q=0`, **with capped hook regions and their tubes removed**. One disk lies above hook A, the other below hook B. It separately describes correspondence of the four open sign-quadrants with product pieces. These are design statements, not compiled disk/cell definitions.
- Receipt 65 constructs 2D floor-chart pieces; receipts 66–67 give the torus rotation and the actual tube symmetry. They do not supply target 3D cells or eight actual half-face disk maps.

The literal straight quadrant candidate would be

```lean
{x : ℝ × ℂ | x ∈ targetWindowCoord s ∧
  0 ≤ sgn a * x.2.re ∧ 0 ≤ sgn b * x.2.im}
```

Its six raw boundary carriers (two flat caps, outer cylinder, two axis planes, actual coface lateral surface) do **not** constitute a source-backed six-disk-face contract. In particular the lateral carrier contains two distinct hook bands, and a hooked axis-plane carrier needs a planar-region decomposition. No disk homeomorphisms, incidence pattern, or straight-quadrant ball theorem is asserted. This candidate is rejected as a **six-face contract**, not disproved as a topological ball.

A correct next cell candidate must specify the actual capped hook regions and split meridian-disk faces (or explicit groove-filling cuts) and prove that their complement is the intended literal quadrant. Their definitions and face matching remain the precise missing design interface. The coordinator will ask the original geometry author to clarify it through Git.

## Approved genuine geometric theorem

The first principal theorem concerns the original corrected target directly, with **every original gauge pair**:

```lean
original_coface_boundary_mem_frontier
  (s rL rN : Bool) (a : Parameters)
  (ha : ‖(a.2 : ℂ)‖ = 2)
  (hbox : originalCofacePoint s rL rN a ∈ actualBox) :
  originalCofacePoint s rL rN a ∈ frontier (targetWindowActual s)
```

The proof must use the radial parameters `(a.1, t • a.2)`, whose strict `t<1` points lie in the **original** corrected coface strict interior. Gauge invariance is the already proved exact equality of that deleted set, not a smoothed replacement disk.

The band specialization sought in literal unwrapped coordinates is:

```lean
bandPt_mem_frontier_targetWindowCoord
  (s : Bool) {p : ℝ × ℂ} (hp : p ∈ Bpar) :
  bandPt (xor s true) p ∈ frontier (targetWindowCoord s)
```

No strict-quadrant or strict-window hypothesis is needed: the endpoint lies in the window by the frozen checkpoint; every radial interior point lies outside its literal exterior even if its unwrapped level leaves the closed window. This is necessary boundary geometry for a later actual-cell proof and is not itself a cell/product theorem.
