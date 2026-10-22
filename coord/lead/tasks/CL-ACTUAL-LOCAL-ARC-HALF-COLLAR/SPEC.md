# Next Casson geometry: original local-arc collar and remaining junction seams

Bounded successor specification, not a re-review or proof. Existing outside-seam atlas proof: `f5b2c1cb2bf505e74cbdc6a37f8e05fefff5227b`; report: `7d6e0752d12990fff162b2ce09752348ce4a916c`. No mathematical source changed, no compilation, no models/UI invoked.

## Immediate coherent task

Continue in the SAME author's `actual_three_stage_smooth_atlas` scope, preserving every frozen old file. **This immediate packet is ONLY the actual parent half-collar below.** The original local-arc crossing charts, their assembly into `LocalFamily`, both path junctions and `seamAtlasTarget` are named successors, not acceptance requirements for this bounded packet.

The bounded geometric producer is **the explicit parent inward collar over the actual local arc, including its exact zero-depth formula, open embedding, inverse, and positive-depth smoothness**. It is not another abstract atlas. No ready collar smoothing or smooth attaching-map premise is allowed. Seal and hand off this producer before moving on; do not claim the full seam target early.

### Immediate half-collar target, to freeze first

For every original `T,w`, every `tau0 in (0,1/2)` and `norm zeta0 < seamDelta T w`, produce `eps>0`, an open neighborhood `V` of `(tau0,zeta0)` in `Real x Complex`, contained in `(0,1/2) x ball 0 delta`, and

```
C : V x [0,eps) -> FiniteKinkPlumbing.Space (T.sign 1 (T.children 1 w).1)
```

with the following exact outputs:

1. `IsOpenEmbedding C` into the ORIGINAL parent block, including its physical boundary with the inherited subspace topology. This is not yet an open embedding into the whole inter-block quotient.
2. At every depth-zero point `(tau,zeta,0)`, C equals the ORIGINAL `explicitAttachMap` at `circleCoordinate.symm tau` and normal `(normalRadius/delta)*zeta`, pointwise for the whole V.
3. At every strictly positive depth, C belongs to the ORIGINAL `blockInterior` and equals the original parent `localInclusion` of the explicitly regularized realization coordinates specified below. The coordinate formula is part of the theorem, not an existential unrelated collar.
4. C is continuous up to d=0, and its inverse on its OPEN image is proved continuous by the explicit radial/base/angle/phase inverse. For d>0, both forward and inverse coordinate expressions are jointly `ContDiffOn` on their actual domains, measured against CP3. Prove the positive radii, strict upper bounds, phase windows and all image membership used by the inverses.
5. The depth-zero slice is exactly the boundary portion of this image; positive depth contributes no additional physical-boundary points. This is the concrete matching condition later needed by `isOpen_seam_blockUnion`.

This target has original model parameters and center-point inequalities only. The regularized formula, inverse, embedding, openness and smoothness are all outputs to prove. Do not assume inverse validity merely because an expression is printed in this report. A later packet glues C to the existing child half-collar and proves the local seam chart; full junction coverage is explicitly outside this packet.

## Exact original data and missing formula

Retain `T : LevelTree`, `w : Vertex T 2`, parent `v=(T.children 1 w).1`, kink `k=(T.children 1 w).2`, and
`delta=seamDelta T w=ExplicitFiniteGeneratorTubes.radius (T.sign 1 v) k`.

Use seam-source coordinates `q=(x,zeta) : Ambient=Complex x Complex`, with `tau=Re x`, signed collar distance `s=Im x`, and `norm zeta < delta`. Negative s is the parent side, positive s the child side. At s=0 the point must remain literally the old seam:

```
a.first = (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
            ((tau : Real) : loopCircle)
a.second = (normalRadius / delta) * zeta
Psi(q) = blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a)
       = blockIn T 1 v (CoreFramedTubeBridge.explicitAttachMap
             (T.sign 1 v) (fun child => T.kinkCount 2 child) k a)
```

Use the existing exact types/child-index conversion from `eamW`, not the schematic count function above. There is no new attaching map, new torus parametrization, or altered quotient relation.

For `0<=tau<=1/2`, the actual single-kink periodic family is the local family at time `2*tau`. Its physical local patch coordinates are exactly

```
polarMap (localCoordinates negative
  (longitudinal negative (2*tau), Re zeta, Im zeta)).
```

First prove this for the ENTIRE normal disk, via `ExplicitFiniteGeneratorTubes.coordinateLift_periodicFamily` / `coordinateLift_re_im`, the actual `periodicFamily`/`Path.trans` formula, and `FiniteKinkGeneratorTubes.oldMap_local` / `actualMap_local`. `FiniteTubeCoreCoordinates.coreCircle_first_half` is only the zero-normal core and is not sufficient. The old `SeamFormula.outsideArcFormula_holds` is the exact pattern for the full-radius lift calculation.

For `s>0`, reuse the existing exact `childCoord`:

```
((outerRadius child - s) * eArg tau,
 eArg tau ^ correction(sign child) * ((normalRadius/delta) * zeta)).
```

Its positive-depth inverse and smoothness already exist. For s<0 the parent coordinates must be NEW regularized coordinates, not the old nonsmooth local formula copied to every depth.

## Four actual nonsmooth loci, with source correspondence

1. `BoundaryPeriodicLocal.weight`, line 73: `min 1 (max 0 ((gap/2-sigma)/gap))`; kinks at sigma=+-gap/2.
2. `BoundaryPeriodicLocal.negativeBaseMap`, lines 18–24, also contains `BoundaryLocalFlowbox.graph`. The graph (`BoundaryLocalFlowbox:21`) has max-kinks at pi/2 and 3*pi/2. This extra source of nonsmoothness must not be missed by smoothing only weight.
3. `LocalPlumbingBoundary.firstRadius/secondRadius`, lines 25–26: `r+max sigma 0` and `r+max(-sigma)0`; the concave radial corner at sigma=0.
4. `ParametricCirclePasting.closedPath`, lines 28–31: `Path.trans` joins the local path to the reversed outside path. Endpoint equality proves continuity, not matching derivatives at tau=1/2 or tau=0=1.

Simply moving the original radii inward while retaining these max expressions leaves the same kinks at every positive depth. Such maps cannot be smooth transitions to the unchanged CP3 interior charts. This obstructs that naive formula, not the existence of a compatible enlarged atlas.

## Concrete first producer: depth-dependent regularized local collar

The following explicit candidate supplies a bounded analytic task. It is mathematically derived here, not a theorem already present in Lean. Author must freeze its definitions and prove every claimed property and domain bound.

For inward depth `d>=0`, define

```
R_d(t) = (t + sqrt(t^2+d^2))/2
G_d(t) = pi-t + 2*R_d(t-pi/2) - 2*R_d(t-3*pi/2)
w_d(sigma) = 1/2 +
  (sqrt((sigma-gap/2)^2+d^2)-sqrt((sigma+gap/2)^2+d^2))/(2*gap).
```

At d=0 these are EXACTLY max(t,0), the original graph, and the original weight. For d>0 they are jointly smooth. Replace graph by G_d in both `negativeBaseMap` and its inverse; all existing inverse identities are algebraic and remain valid with the same d. Replace weight by w_d in `angleMap` and `angleInverse`; their inverse identities likewise remain algebraic. Do not assume the originals smooth.

For the radial part use

```
r1(sigma,d) = normalRadius + (sigma+sqrt(sigma^2+d^2))/2 - d
r2(sigma,d) = normalRadius + (-sigma+sqrt(sigma^2+d^2))/2 - d.
```

At d=0 these are the original `firstRadius` and `secondRadius`. For d>0, `min(r1,r2)<normalRadius`; after shrinking near any original interior local-arc point, both radii are positive and below portRadius, so the point is inside the ORIGINAL plumbing cross. Preserve and prove those local bounds, not a global bound over all real parameters.

The radial map has an explicit inverse. From positive radii rho1,rho2 set

```
sigma = rho1-rho2
m = rho1+rho2-2*normalRadius
d = (-2*m + sqrt(m^2+3*sigma^2))/3.
```

For the interior cross, `m<abs sigma`, this d is strictly positive. The identity `m=sqrt(sigma^2+d^2)-2*d` verifies the inverse. The square-root radicand cannot vanish there. Alternatively the Jacobian is nonzero because at fixed sigma,
`partial_d(r1+r2)=d/sqrt(sigma^2+d^2)-2 < -1` for d>0.

Compose these radial and angle formulas with the regularized base map at
`(longitudinal negative (2*tau), Re zeta, Im zeta)`. Inversion order is: radii recover sigma,d; local phase inverses recover the two angles; the regularized angle inverse recovers the previous angle/transverse parameter; the regularized base inverse recovers longitudinal time/Re zeta; invert the original affine longitudinal map to recover tau. Phase windows must be explicitly chosen around the original point. This gives a concrete route to a homeomorphism up to d=0 and a smooth local diffeomorphism for d>0.

Prove the zero-depth map equals the actual full-normal attaching formula, then transport the local patch through the existing realization homeomorphism and `actualMap_local` into the original parent block. Positive-depth smoothness is measured against the existing CP3 patch/disk coordinates. No new smooth structure on the parent block is chosen.

This regularization does not by itself match the outside-arc collar at the junctions. Those are still separate obligations.

## Raw local-chart signature to freeze after the collar definitions

For every original T,w and every `(tau0,zeta0)` with `0<tau0<1/2`, `norm zeta0<seamDelta T w`, produce an open source U in Ambient containing `((tau0:Complex),zeta0)` and a map `Psi : U -> BlockUnion T` such that:

- U is contained in `0<Re x<1/2`, `norm zeta<delta`, and a sufficiently small signed depth strip; no fixed whole-radius collar width is demanded;
- Psi is an open embedding and its range is in `threeStagePrefix T minus lowSpine T`;
- at every q with Im x=0 its value is EXACTLY the corrected-mark equation above, with SAME tau/zeta;
- on Im x<0 it is the newly proved original parent local collar at depth -Im x;
- on Im x>0 it is the original child `outsideChart` at `childCoord`;
- parent/child coordinate maps and their inverses are smooth on their genuine open halves;
- the two ordered transitions with every old `osMap T v i` are smooth on the actual overlaps, with exact pointwise quotient equalities;
- new-chart/new-chart overlaps have proved transitions. Prefer restrictions of one coherent local-coordinate construction; do not infer compatibility just from individual topological charts.

The pointwise zero-depth condition plus the containing-center condition gives coverage of all original local-arc seam points. Open image must use the actual quotient (`isOpen_seam_blockUnion`), with the two matched boundary images. Non-boundary parent points and child points are separated by the existing quotient lemmas. Off-spine status still needs the actual parent core exclusion and `depth2_mem`; it is not a property of an arbitrary chart.

The target above is a specification, not an already compiled Lean declaration. It must be frozen with the actual existing namespaces and count-index types before proof. It takes only original model data and a center point, not a ready collar or a successful transition package.

## Existing machinery to reuse directly

- `OutsideSeamAtlas.lean`: `osFamily`, `osMap`, `osSrc`, `outsideSeamCompatibleAtlas_holds` (:552), `outsideSeamAtlas_holds` (:583). Retain this atlas's exact original chart maps.
- `LocalAtlas.lean`: `overlapDom` (:37), `LocalFamily` (:41), `lIsManifold` (:155), `lChartDiffeo` (:215). Smoothness is required only on actual overlaps; do not return to globally smooth inverse requirements.
- `SeamQuotient.lean:327`: `isOpen_seam_blockUnion`; plus core/tube separation. Its theorem is not specific to the outside arc.
- `SeamCoords`: original child inverse and IFT package. New parent radial/angle inverses must be proved; the old outside `parentCoord` cannot represent the local arc.
- `KinkCharts`: the literal CP3 patch, port-disk and outside coordinate relations; these are the native comparison atlas.
- `FiniteCommonGeneratorBlocks.lean:36,43`: `oldMap_local`, `actualMap_local` provide the actual finite-block transport for the full-normal formula.

## Junctions and completion boundary

After the open local arc is sealed, charts still must cover tau=1/2 and tau=0=1. Preserve original seam values at depth zero. At nonzero inward distance, any interpolation must prove injectivity/local inverse and smooth transitions to the old outside-seam chart on its genuine overlap. Smoothing the local expressions without treating `Path.trans` speed/tangent mismatch does not close those points. For tau=0=1 use a real lift across the circle seam, with exact integer-shift/correction identities; a chart on [0,1] cannot be asserted open at an endpoint.

The original smooth structure need only match CP3 on the OPEN block interiors; no differentiability of the attaching map on the zero-depth cornered boundary is prescribed by CP3. Thus the non-smooth zero-depth map alone does not make extension impossible. The actual candidate must become smooth for every nonzero depth and must be compatible across any overlaps containing seam points. This is precisely where a coherent family and the two junction constructions matter.

Use the enlarged family to produce one atlas on an open W containing the previous `outsideSeamSet`, every local-arc/junction seam range and the already covered child interiors. Preserve the exact marked chart `innerOpenPoint T v j (annulusMark p)` and its annulus. It should discharge the existing frozen raw target below; additionally export compatibility with the old `osFamily` in the SAME output atlas.

This closes only the depth-1/depth-2 seam atlas. The actual whole null homotopy still must be shown to lie in W before `immersedCap_holds` can be invoked. Root-depth seams, physical boundary/corners, embedded caps, geometric duals, DET and the final original theorem remain separate.

## Existing full raw consumer, unchanged

The following is copied verbatim from frozen `SeamTarget.lean`; do not alter it to obtain apparent success.

```lean
def seamAtlasTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    ∃ W : Set (ThreeStageLowSpineComplement T), IsOpen W ∧
      (∀ p ∈ blockInterior (T.sign 1 v), ∀ h : blockIn T 1 v p ∈ threeStagePrefix T \ lowSpine T,
        (⟨blockIn T 1 v p, h⟩ : ThreeStageLowSpineComplement T) ∈ W) ∧
      (∀ w : Vertex T 2, (T.children 1 w).1 = v → ∀ p ∈ blockInterior (T.sign 2 w),
        ∀ h : blockIn T 2 w p ∈ threeStagePrefix T \ lowSpine T,
          (⟨blockIn T 2 w p, h⟩ : ThreeStageLowSpineComplement T) ∈ W) ∧
      (∀ w : Vertex T 2, (T.children 1 w).1 = v → ∀ a : FiniteKinkPorts.OuterTorus (T.kinkCount 2 w),
        ‖(a.2 : ℂ)‖ < normalRadius →
        ∀ h : blockIn T 2 w (FiniteCorrectedOuterMark.correctedMark (T.sign 2 w) a) ∈
            threeStagePrefix T \ lowSpine T,
          (⟨_, h⟩ : ThreeStageLowSpineComplement T) ∈ W) ∧
      ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
        @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
        (∀ x : W, @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
        ∀ j : Fin (T.kinkCount 1 v),
          ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
              (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ W _ A ∞,
            annulus (collarWidth / 2) ⊆ c.source ∧
            ∀ (p : Ambient) (hp : p ∈ annulus (collarWidth / 2)),
              (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T) =
                innerOpenPoint T v j (annulusMark p hp)

```

Acceptance: freeze only new targets/modules, prove actual geometry and compatibility, run owned Lean/std3/safety gate and the exact raw consumer, and record the author commit. No old full-library rebuild or routine duplicate review is requested.
