# Handoff: original moving source chart and same inverse variation

Task: `CX-ACTUAL-ORIGINAL-MOVING-SOURCE-CHART`.
Exact frozen spec commit: `2ba05a34e968f23404bb50595d5103a92ecafdc2`.
Actual proof commit: `9df36749a79a023b393ed1a5e313ceffa2298106`.
Owner: Codex `/root/local_stationary_chart`.

Primary strong API:
`Poincare4D.ActualOriginalMovingSourceChart.actual_original_moving_source_chart_strong`
in `OriginalMovingSourceStrongRaw`. Main form:
`originalMovingSourceChartStrongTarget_holds` in `OriginalMovingSourceMain`.
Minimal exact spec consumer: `actual_original_moving_source_chart` in
`OriginalMovingSourceRaw`, proved by direct projection from the strong same
cM/J/Uchi witnesses. No independently reselected left chart is involved.

The fixed original B/W/A/E and fixed Phi true boundary-source/zero facts
produce right cM, the full real inverse clock, original closed forward clock,
open common interval J, and actual smooth Uchi inside cM.target mapped into
Phi.target. The SAME cM also has the full inverse-variation formula

```lean
∀ z : ℂ, cM.symm z =
  CanonicalSphereArcNormal.sphereVariation gammaR ((z.re+1)/2,z.im)
```

The missing beta_right_open is proved from both actual second-edge corner
identities and the protected K germ. Smoothness/rank/injection for gammaR
come from the original E.edges.F.V ribbon and right arc. No successful chart,
open edge/domain, corner sign or framing hypothesis was added.

Reusable generic helper in `OriginalMovingSourceCore`:
`exists_variation_sphere_arc_chart` returns the exact sphereVariation map
along with the full axis and its actual source membership. It retains the
compact selector's returned hD; existing geometric rank/smoothness proofs are
reused. `exists_original_moving_source_open_axis` retains that same formula
for the clock-adjusted right chart. Parent and sibling have already consumed
the actual successful Main002/Core002 objects before sealing.

Official Lean4.35 final Target001/StrongTarget002/Core002/Main002/Raw002/
StrongRaw001/Audit001 all exit0, zero warnings; ALL16 (5 generated, 0 private),
transitive standard-three-axiom and safety PASS. Both frozen target/Main/raw
pairs are exact. Minimal target bytes remain the original22ff505c hash.
StrongTarget001 naming failure, Core001 warning and Main001 type failure
are fully preserved. All final source/object/log/environment/wrapper hashes
match their bounded receipts. No supplier source edit or dependency rebuild.

This is the original right source-chart/open-ribbon producer with explicit
representative evidence. Imaginary derivative/sign transport, corner signs,
framing extension, patched stationary/moving gluing and embedded Whitney/DET
remain separate obligations. The original topological Poincare theorem is
incomplete; independent semantic acceptance is not claimed by this handoff.
