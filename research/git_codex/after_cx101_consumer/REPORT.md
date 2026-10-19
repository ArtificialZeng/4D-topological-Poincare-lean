# After CX101: the next source-backed consumer

Bounded source review only,2026-10-18. No Lean proof, new certificate, Git,
Claude call, old-source edit, compilation or acceptance change is made here.
The original p=1 binding is author-fresh checked; all its explicitly pending
reciprocal/root dependency states remain pending. The conclusions below say
what follows **after acceptance of that batch**, not that p=1 proves all B.

## Decision

The next substantial spatial producer is the **p=2 cubical relative regular
extension for a genuine D²×D² handle**, with p=3 next. Build it with arbitrary
Hausdorff target Q if practical, because the existing nearby-factorization
and patching APIs already permit that generality. It must consume original
f/g and their common attaching germ, not near-inclusion embeddings or a
supplied good-position/isotopy certificate. A Euclidean-target specialization
is sufficient for the actual puncture's Q=R⁴ realization consumer; arbitrary-Q
generality is needed for the full published B, but is not a logical prerequisite
of that specialization. The two directions of generality should not be confused.

There is no need to redo E–K index2/3 deformation: those are already genuine
upstream producers of C. Their existence does **not** establish the corresponding
Lashof p=2/3 regular-family extension. Conversely, the top-index E–K p=4
result must not be inserted as a Lashof handle-B p=4 theorem.

## Published contract, actually checked

The local PDF is `open_smoothing_source/sources/lashof_aarhus1970_pp282_355.pdf`.
OCR pp.296,310–317 and selected open-realization paragraphs in pp.297–309
were read;
printed296,312,313,316,317 were additionally rendered and visually checked.
The five reviewed images are in `primary-pages/`, with exact source hashes
and page mapping in `sourcehash-evidence.json`.

- Printed296: B is restriction of the regular-immersion **germ** semisimplicial
  complex near X, and is a **Kan fibration**. X is closed and either compact
  or a closed locally flat submanifold; every component of M\X has noncompact
  closure. This is not an arbitrary closed-set extension assertion.
- Printed312–313: the handle has M=Dᵖ×Dⁿ⁻ᵖ, attaching X=∂Dᵖ×Dⁿ⁻ᵖ,
  and **p<n**. The actual source is open expanded M, and g is on an open
  attaching neighborhood. The relative parameter pair is (simplex,horn),
  replaced there by (cube,one front face), not the entire parameter boundary.
- Printed313–314: a finite common parameter subdivision uses local
  factorization; each processed cell meets previous cells in a lower-face
  union. The new finite-grid package now implements that kind of parameter
  assembly for its p=1 model. It is not spatial handle assembly on arbitrary M.
- Printed316–317: the actual compact-support J and good-position formula are
  followed by a displacement in a **free Dⁿ⁻ᵖ direction**. The printed page
  explicitly says this is where p<n is required. In dimension4, p=2 has two
  free dimensions and p=3 has one. p=0 has empty attaching set and its local
  cubical lifting is a constant-time extension of the supplied front; it is
  not the next deep squeeze problem. No p=4 local B follows from these pages.

## Exact proposed next target (not asserted proved)

The following is a complete proposed type in the current `RegularFamily` /
`AgreeNear` vocabulary. The displayed geometry definitions are new **literal
sets**, not an input/structure containing the wanted extension. They avoid
identifying a square-side boundary with a Euclidean circle without a pair map.
This report does not add or claim compilation of these declarations.

```lean
open Set Topology Poincare4D LashofHandleContract
open scoped ContinuousMap
abbrev TwoPlane := EuclideanSpace ℝ (Fin 2)
abbrev TwoHandleSpace := TwoPlane × TwoPlane

def expandedTwo : TopologicalSpace.Opens TwoHandleSpace :=
  ⟨{x | ‖x.1‖ < 2 ∧ ‖x.2‖ < 2},
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)⟩
def coreTwo : Set TwoHandleSpace :=
  {x | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1}
def attachingTwo : Set TwoHandleSpace :=
  {x | ‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1}
def outerAttachingTwo : Set TwoHandleSpace :=
  {x | 1 < ‖x.1‖ ∧ x ∈ expandedTwo}

theorem exists_cubical_index_two_handle_extension
    {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (k : ℕ) (U : TopologicalSpace.Opens TwoHandleSpace)
    (hUE : (U : Set TwoHandleSpace) ⊆ expandedTwo)
    (houter : outerAttachingTwo ⊆ U)
    (f : RegularFamily (Cube k) expandedTwo Q)
    (g : RegularFamily (Cube k × unitInterval) U Q)
    (hfg : AgreeNear attachingTwo f.eval (g.along (front k))) :
    ∃ (N : TopologicalSpace.Opens TwoHandleSpace)
      (_hMN : coreTwo ⊆ N) (hNE : (N : Set TwoHandleSpace) ⊆ expandedTwo)
      (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
        f.eval (p,⟨x.val,hNE x.property⟩)) ∧
      AgreeNear attachingTwo F.eval g.eval
```

This is the original-style conclusion, not a conditional wrapper taking an
extension/flow as input. For nonempty data take Q=TwoHandleSpace,
U={1/2<‖x.1‖<2,‖x.2‖<2}, f and g the actual inclusion regular families.
The same U witnesses front AgreeNear; attaching contains
`(EuclideanSpace.single 0 1,0)`, and core contains0. Thus neither source nor
attaching is vacuous, for any k including0. This is a mathematical input
witness, not a newly compiled witness theorem here. The space has actual
finite real dimension4, so generic `cubical_extension h4` can operate on it.
For p=3 replace the product by Euclidean3×R, not by keeping a fictitious
external Side parameter: all four physical coordinates remain spatial.

The immediate concrete geometric obligations are a two-block collar product
chart, compact closed seam/window bounds, source compression preserving core
and fixing attaching, and the full closed transverse-disk escape at side
radius3/4. The generic vertical theorem below can consume the actual collar
product chart and a nonzero free vector. It does not produce that chart for us.
The parameter grid/order/whole-front/total-regular pasting should be reused;
it must not be replaced with a new desired-compatible-family input.

## Exact reusable interfaces and actual mismatches

1. `LashofOriginalCubicalHandleBinding.cubicalIndexOneHandle` proves only the
   current unchanged p=1, target-Euclidean4 definition. The binding has no
   hmodel input left, but it is not a p=2 theorem by renaming coordinates.
2. `LashofCubeExtension.cubical_extension` and
   `ExtensionProperty.prod_unitInterval` are actual generic-dimensional-source
   C producers with finrank4 input. `NearbyImmersionFactorization.exists_nearby_regular_factorization`
   is already generic in Hausdorff source/target spaces; it supplies a true
   jointly regular, locally parameterized injective source branch near compact
   C, without original global injectivity.
3. `LashofLocalRegularAmbient.exists_local_regular_ambient_factorization`
   currently takes `RegularFamily P U E`, target E. Its proof first uses the
   generic nearby factorization and then extends the resulting **source**
   branch inside U. A Q:T2 generalization can preserve that proof strategy;
   Q is not required to have one global chart or a global inverse. The current
   `LashofFiniteFixedFactorization.FixedChart`, `exists_centered_chart`,
   `exists_finite_attaching_factorization_cover` also fix target Euclidean4,
   and their window is the one-head/transverse3 band. These are real signatures
   to generalize/rebuild, not arbitrary-Q results already present.
4. `LashofVerticalDisplacement.exists_transferred_vertical_displacement`
   (VerticalDisplacement.lean:93) is already generic in base A and actual
   fibre B≃ₜF. Given an actual continuous cutoff, compact sets and v≠0, it
   constructs displacement and entire escape. `transferredFamily` gives joint
   forward/inverse homeomorphism formulas. The literal p=1 `fiberChart`,
   `exists_collar_displacement`, `SampleCollarRegions`, seam equation
   `|x₀|=3/4` and signed-axis compression do not directly cover a circular
   p=2 attaching sphere. They need actual two-block replacements.
5. `LashofGoodPosition.exists_good_position_extension`, generic strong-J
   source extension, `RegularFamily.reparam/atTime/concatAt`, and
   `LashofFiniteParameterPasting.exists_paste_finite` provide real total regularity/pasting.
   InitialCollarPatch/TwoStage are already generic in Q, but their physical
   p=1 regions are not generic in the spatial handle index.
6. Accepted all-index `RectangularHandleGeometry.sideSize/freeSize`,
   `sourceBoundary_iff_sizes`, `sourceDiskHomeomorph`,
   `exists_one/two/three_localDeformation`,
   `exists_actual_uniform_handle_step` and
   `exists_protected_uniform_handle_step` concern actual **injective**
   near-inclusion embeddings in a side-constrained rectangular target. They
   supply C/deformation machinery, not the wanted noninjective regular-family
   B extension. `PhysicalProtectedChart.exists_physical_protected_chart` gives
   expanded charts for actual finite derived cells, not an arbitrary topological
   manifold's global triangulation or all of B's spatial induction.

## Necessary order from this node to S2

For the minimal actual Q=R⁴ consumer: complete the low spatial indices0,2,3
besides accepted p=1; then actually transport the local handle statements to
source coordinate-neighborhood pairs and prove the relative spatial
coordinate-cover/handle induction. Arbitrary-Q generality may be done with
these producers or afterward; it cannot replace the missing indices or global
induction. C and all-index E–K alone supply neither step.

The targeted canonical S2 chain still contains the explicit argument
`ActualPunctureOpenImmersionInput p` at
`OpenImmersionConsumer.lean:24–32`; line48 consumes it to obtain a **new local
homeomorphism** of the same puncture, and `LocalHomeomorphSmoothing` supplies
its compatible smooth atlas. `ActualLocalImmersion.exists_uniform_local_immersion`
realizes a fixed tangent fibre near a point with common compact-parameter
neighborhood; it is not this global realization.

The first missing vocabulary for stating *full* B literally is the actual
semisimplicial complex of neighborhood-germs of regular families, its
restriction map and the geometric simplex/horn-to-cube-front compatibility.
Current `AgreeNear` and `Microbundle.GermEquiv` are not that complex. The new
cubical incoming-face pair is useful, but is not yet a proof of native horn
lifting. Therefore this note gives an honest local next theorem instead of
inventing a `FullB` certificate with the expected output as a field.

After local B, Lees' differential comparison still needs its concrete relative
microbundle-map comparison and relative restriction/parameter interfaces;
existing `exists_relative_map_homotopyLift` and
`exists_stationary_neighbourhood_homotopyLift` are usable inputs, not an already
connected Kan proof. Published pp.304–309 then use a locally finite coordinate
cover, finite Euclidean PL handles, temporary top-handle disk deletions, and
proper locally finite disjoint rays/tubes to embed the original open source
into the avoid-disk region. No global triangulation of an arbitrary topological
4-manifold is assumed there. Those actual source/global controls are not
supplied by the current p=1 theorem. This remaining chain is not a request to
re-prove or question the published theorem, and no full B/S2 completion follows
from this bounded review.
