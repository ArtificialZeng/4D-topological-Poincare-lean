# Actual joint incoming cap collar — proved; rounded sphere — next target only

## Actual result

`IncomingJointCollarCore.actualIncomingJointCollarTarget_holds` is proved on the SAME literal `ieSet T v`, with the SAME `ieFamily`, `ieMarkedChart T v hT j`, original child index and generator `β`. The raw original input is only `T / NoTerminalVertices / v / j / β`. The real original cap `d` is obtained internally from `actualIncomingImmersedCapTarget_holds` (8af1298fde82611db7b5daebcde404fd33eefcfd), which itself consumes the proved original incoming cut nullity. No successful cap or immersion has been added to the original input.

The mathematical first leaf is `jointCollarTarget_holds`. Its generic input is one actual already-proved cap, its native C∞ regularity, rank on the closed unit disk, and its literal chart collar; the desired deformation is defined explicitly and proved, rather than assumed.

For `ρ(z) = NativeImmersedCap.bump (ε/8) ‖z‖` and `phase(t)=exp(t I)`, the SAME chart formula is

    D(t,z) = c(z, β · phase(t ρ(z)))  if |‖z‖−1| < ε,
             d(z)                   otherwise.

All of the following are proved:

- `D : ℝ × ℂ → ieSet T v` is jointly native C∞, with source model `𝓘(ℝ,ℝ).prod IPlane` and the unchanged physical halfspace target model `JFour`.
- For EVERY real `t`, `D(t,·)` has injective native derivative on the entire original closed disk AND the full closed source collar `|‖z‖−1| ≤ ε/4`.
- `D(0,z)=d(z)`; `D(t,z)=d(z)` whenever `ε/2≤|‖z‖−1|`.
- On the complete closed plateau `|‖z‖−1|≤ε/4`, the formula is exactly `c(z,β·phase(t))`.
- Each whole closed plateau collar is mapped injectively.
- For EVERY `0<δ<π`, the images of the TWO whole closed collars at `t=δ` and `t=2π−δ` are disjoint, including both closed rims.
- On the original source unit circle, `fVal` is precisely the old `innerOpenPoint` with the actual unchanged `annulusMark(z,β·phase(t))`.

The proof never treats a global circle angle as an inverse coordinate. Distinct phases are proved by the actual imaginary parts (`sin δ>0`, `sin(2π−δ)=−sin δ`); original `c` is used only with points proved to be in its source. Thus disjointness follows from the real original chart injection.

The source radial norm is not incorrectly called smooth at zero. `phaseBump_smooth` proves an ACTUAL zero germ on a neighborhood of zero and uses smooth norm only off zero. Its transition support lies inside `|‖z‖−1|<ε/2<ε`. The second chart coordinate has norm one at every time, so all transition arguments belong to the original annulus. Global native smoothness uses the genuine inside-chart germ and the original `d` on an OPEN complement of that smaller closed support.

Rank is not merely openness-of-immersion or a small-parameter assertion: in the chart, the FIRST complex coordinate stays exactly `z`. The actual graph derivative is injective for all `t`; composition with the actual chart derivative and explicit tangent-space casts preserves injection. Outside the support, the map has the original cap germ.

## Exact scope limits

Two cap interiors may coincide or meet. This is permitted for an immersed compression sphere; they are NOT proved separated or embedded. In particular `D(2π−δ,z)` is not silently identified with `D(−δ,z)` away from the plateau, because `ρ(z)` need not be integral.

This packet does NOT prove a whole smooth immersed sphere, prescribed cap framing, an algebraic dual, Disk Embedding, Casson standardness, cancellation, or final Poincaré. It does not transport results back to the smaller old `saSet`: all maps remain in `ieSet`.

## Precise next sphere, not the old continuous seam map

`RoundedCompressionTarget.lean` defines a SINGLE global formula on the original `CellBoundary 3`:

    σ(p) = D( θ(sh(p)), ell(sh(p)) · sxy(p) ).

The source charted space is the existing `CanonicalCellSphere` atlas on the TRUE original norm-sphere (transported by equality of subsets), not an invented product atlas. `actualRoundedCompressionSphereTarget` is compiler-checked but UNPROVED. It takes only original `T/hT/v/j/β` and `0<δ<π`; it does NOT assume successful profiles or smoothness/rank of σ. The actual profiles and all required inequalities are OUTPUTS.

It retains the original actual torus on a smaller central cylinder; the cap seams are genuinely rounded. It deliberately does NOT assert that the old `genericCompression_holds` piecewise C0 map already has matching derivatives. That earlier C0 supplier cuts at heights ±1/2 and attaches two copies of the same cap; its matching point values alone cannot establish native immersion at those seams.

## Remaining honest leaf DAG

1. **Construct real source profiles.** Choose `0<a<b<1/2` sufficiently close to `1/2`. Construct global smooth `θ,ell` such that θ is constant δ / (2π−δ) outside ±b and has θ′>0 inside; ell is `2/√3` outside ±b and `(sqrt(1−h²))⁻¹` on ±a. Their blend must put EVERY transition source point into the true closed collar plateau (`|‖ell(h)sxy(p)‖−1|<ε/4`). One must prove this compact scalar margin, not posit a chart-containment certificate. Choose a close enough to b so θ(−a)<2δ and θ(a)>2π−2δ.
2. **Actual source hemisphere projection.** Prove injectivity of the native derivative of `p↦(2/√3)sxy(p)` where `sh(p)≠0`, using the actual sphere inclusion's derivative and its tangent orthogonality. This is a true local statement, not global injectivity of both hemispheres together. Existing `CanonicalSphereArcNormal.cell_sphere_inclusion_injective/range` may be used directly; no new sphere source is required.
3. **Whole σ native rank and markings.** Joint smoothness follows from the real D above and smooth profiles. At cap-side points use (2) and D's full disk-plus-collar rank. In the central/transition chart, θ′>0 forces the height component of a kernel vector to vanish, then the first complex coordinate forces its remaining source components to vanish. At the endpoints ±b use the constant θ and true cap coordinate germ. Retain pointwise torus and cap formulas and SAME ieSet. No cap-interior separation or framing success is needed for this immersion-only conclusion.

This is a real next consumer of the proved collar family. It still requires (1) and (2)/(3); the compiled target itself is not counted as their proof. Later preservation of a chosen transverse meeting requires choosing the cut marking and retained central angular interval appropriately; a final dual-sphere intersection ledger is not supplied here.

## Source locator

The local source chain cites Freedman 1982, Lemma 4.2, p.388: use a null homotopy of one torus generator to compress to an immersed sphere (local text locator `freedman1982.txt`, lines 1313–1320, as retained by the prior `actual_torus_compression_sphere` target). This packet supplies the missing smooth two-collar first geometry step and does not relabel the previous continuous compression as an immersion.

## Reproduction and status

Use the preserved per-module source snapshots and `environment/build.py MODULE`, with `environment/environment.json`; official Lean 4.35, live 240s / 5GiB watchdog. No dependency rebuild, other-model invocation, foreign-source mutation or Git push. Raw targets were frozen before their producers. `VERIFICATION.json` records the accepted source-bound receipts, warnings, complete owned std3/safety gate and all preserved failures. `RoundedCompressionTarget` is explicitly separated as NEXT_TARGET_UNPROVED.
