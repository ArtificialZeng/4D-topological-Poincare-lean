# Original ambient orientation and SAME-SDR caller confinement

READ-ONLY bounded result. No new Lean target/proof, mathematical completion
credit or route choice. Original theorem remains incomplete.

**Caller confinement is a small adapter from existing results once G/Gprime is
actually supplied. Ambient orientation on the exact original ieSet atlas is a
separate missing original-input leaf in the inspected route.**

## 1. Exact orientation requirement and availability

`Poincare4D.ActualCanonicalPlumbingRealization.actualCanonicalPlumbingRealizationTarget`
(CanonicalPlumbingTarget.lean:20, proved c09e962bc) takes an explicit
`DifferentialGeometry.ManifoldOrientation JFour X 4`, besides smooth d, compact
contractible S, actual P and CompatiblePlumbingData G.

The original ambient is X=`ieSet T (T.children 1 w).1` with EXACT local instances
`lChartedSpace (ieFamily T v)` and `lIsManifold (ieFamily T v)`. The actual
IncomingAtlas.lean:496/585, pin9aefa02ef9cb4a3878b9bba74be6125f9ce3b9ad,
constructs that open footprint and LocalFamily. LocalAtlas.lean:41 defines its
fields: source open/nonempty, open embeddings, cover, smooth transitions on
actual overlaps. There is NO tangent orientation or orientation compatibility
field. No ManifoldOrientation/SmoothOrientation declaration was found in the
inspected incoming/smooth-atlas/original-SDR sources.

A real partial supplier is
`Poincare4D.ThreeStageSmoothAtlas.det_pos` in SeamJacobian.lean:162:
`0 < dXt t u * dYu t u - dYt t u * dXu t u` for t∈Icc0 1 and |u|<1/16.
It is one seam base Jacobian, not a compatible orientation for ALL 4D old/new,
root/child/crossing/junction transition maps.

Existing precise tools do not erase the gap:

- `DifferentialGeometry.ManifoldOrientation.restrictOpen (o) (U : Opens M)`
  returns `ManifoldOrientation I U n` (Orientation.lean:174), but REQUIRES the
  ambient orientation o first.
- `DifferentialGeometry.exists_manifoldOrientation_of_simply_connected`
  (Orientation.lean:436) takes a boundaryless identity-model smooth manifold,
  SimplyConnectedSpace and finrank=n. The ieSet packet supplies neither that
  simple-connectivity input nor a matching identity-model conversion. An SDR
  does not add them.
- `Poincare4D.ActualRegularLevelOrientation.actual_original_orientation_from_realization`
  (RegularLevelOrientationOriginal.lean:38, af8b35bac) supplies orientation of
  the SAME native `FullLevel U R.function c`, given OriginalRealization and an
  actual RegularAt value. It does NOT orient arbitrary ieSet. No exact smooth
  identification from current ieSet/ieFamily to that FullLevel is supplied by
  these inspected inputs.

Precise bounded missing original-input leaf, PROPOSED ONLY:

```
forall T (hT : NoTerminalVertices T) (w : Vertex T 2),
  let v := (T.children 1 w).1
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  Nonempty (DifferentialGeometry.ManifoldOrientation JFour (ieSet T v) 4)
```

It should construct a compatible tangent orientation from the actual corrected
atlas/seam transitions, preserving those exact instances; a chart-orientation
sign choice may be needed rather than asserting every raw chart is positive.
This is a missing proof/interface, not a proof that the ambient is nonorientable.

A weaker orientable open neighborhood containing SAME cap image would need
its own actual orientation/gluing proof. One chart per point is insufficient.
It also is NOT a drop-in argument of the current consumer: the latter takes a
global map d:complex→X. Restricting X to V requires a lift of the SAME global d,
or a precisely proved local-source version of the consumer. No such lift or
unchanged-map bridge is inferred here. Thus local restriction alone does not
solve the exact current orientation input.

## 2. Uniform confinement of the actual realized cut

Existing exact supplier:
`Poincare4D.ActualImmersedNormalThickening.compact_source_normal_radius`,
ConstructedNormalFamily.lean:14 (current sourcedf5d51e5; final receipt006):

```
(S : Set complex) -> IsCompact S ->
(W : Set (complex*complex)) -> IsOpen W ->
(forall z in S, (z,0) in W) ->
exists Omega, IsOpen Omega and S subset Omega and
exists delta>0, Omega * ball0 delta subset W
```

For an ACTUAL CompatiblePlumbingData G and open caller U with d''S⊆U, set
W=(G.Omega×ball0 G.rho)∩G.H^-1(U). G.smooth.continuousOn on its OPEN domain gives
W open using `ContinuousOn.isOpen_inter_preimage`; global continuity of H is not
assumed. G.source_sub/G.rho_pos/G.zero and d''S⊆U prove the zero-section premise.
The old supplier gives one delta>0 UNIFORM over ALL source points in S.

Apply `Poincare4D.ActualRealizedPlumbingCut.actualRealizedCutTarget_holds`
(RealizedCutCore.lean:18, 3e2a1d50) to the SAME G with
`rmax = min oldBound delta`. It returns r<delta and actual Rc:RealizedCut.
CRITICAL: CompactParameters S r is S×closedBall0(r/2), by
PlumbingCollisionQuotientTarget.lean:25. Hence every representative has normal
norm≤r/2<delta and lies in W. `Rc.realization_mk` (RealizedCutTarget.lean:23)
and Quotient induction prove ENTIRE `range Rc.realization ⊆ U`, including its
closed cut boundary. No restriction of Rc to a smaller unverified subset occurs.

The exact small missing adapter statement is therefore:

```
G : CompatiblePlumbingData d S P, IsCompact S,
IsOpen U, d''S subset U, oldBound>0
  -> exists a r ha, 0<r and r<min oldBound G.rho and
     exists Rc : RealizedCut G a r ha, range Rc.realization subset U
```

It can retain every port/separation conclusion of actualRealizedCutTarget as
well. This report gives the source-grounded derivation; it does not compile or
claim a new theorem.

For canonical realization choose delta AFTER the actual canonical Gprime is
selected. Its output has `forall rmax>0` AFTER the fixed epsilon/N/Z/Gprime,
so the SAME normalized packet can be fed that caller-derived bound. Zero is
still SAME d. A pre-normalization radius bound alone is not sufficient.
For the original SAME SDR caller U, its `core_subset` puts cap''closedBall01 in U
by the left union inclusion. Source compactness is the literal closed-ball
compactness already available. No whole normal disk-in-caller, extra successful
containment, contractibility or ambient orientation is needed for THIS adapter.
Orientation is required upstream by canonical normalization, not by actual cut
realization/confinement itself.

EVIDENCE.json rehashes five existing successful source/snapshot/object/log
receipts and records the exact bounded sources. No dependency rebuilt, math
edited, homeomorphism/framing/SDR strengthening claimed, or route changed.
