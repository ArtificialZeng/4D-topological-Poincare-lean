# CX111-POINT-GERM-INVERSE

Owner/scope: Codex, only this directory. Mathematical source: Lashof,
Aarhus1970 printed p300, reverse fixed-point germ identity after pp298–299.
Prerequisites are the actual canonical fixed-fibre realization and the new
actual differential d. The latter's distinct nonauthor peer is used for the
formal gate; author objects were used only in preserved development attempts.

Exact theorem `LashofActualPointGerm.exists_fixed_point_derivative_inverse`:
E is finite-dimensional real inner product space; A is compact Hausdorff;
M has one compatible MetricSpace topology and an actual ChartedSpace E M.
There is NO separate unrelated TopologicalSpace M instance. Input p:M,
original arbitrary continuous f:A×M→E, and genuine canonical
BundleMapRepresentative from snd*tangent(M) to tangent(E) over THAT f.

Actually produce original U:Opens M, p∈U, total-RegularFamily G:A×U→E,
its actual total open embedding and all slice embeddings, and
G(a,p)=f(a,p). Then produce V:Opens M with p∈V and hVU:V≤U such that
for EVERY a:A and y:V:

1. original tangentFibrePoint p a y.val is in original F.source;
2. tangentFibrePoint on the ACTUAL subtype U, with centre ⟨p,hp⟩ and
   endpoint ⟨y.val,hVU y.property⟩, is in the ACTUAL selected d(G).source;
3. d(G) on that U-point equals original F on that original M-point.

The exact full Lean type is in the source and printed by the native audit.
Both original physical points, original base at p and source memberships are
retained, rather than silently identifying tangent(U) with tangent(M).
The same V serves all parameters. No expected G, derivative equality,
preselected source neighborhood or formal-realization certificate is input.

Metric subspaces are paracompact; compact A times paracompact U supplies the
already proved d construction's requirements. This uses the actual native
Mathlib EMetricSpace.Paracompact instance (extra inherited cache scope listed
separately), rather than falsely claiming arbitrary opens of a paracompact
space are paracompact. No new metric is imposed on a different topology.

Together with the existing fixed-fibre recovery(d oldg)=oldg, this gives the
two intended point-germ identities at the REPRESENTATIVE level. It does not
assert moving-base equality f(a,x)=G(a,x), a completed semi-simplicial formal
germ quotient isomorphism, full relative handle comparison or S2/B/Lees.
