# Collared neat-tube producer — frozen author result

CX-COLLARED-NEAT-TUBE-PRODUCER. Exclusive scope `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/collared_neat_tube_producer`. Root approved the exact structure/terminal and added whole-ambient-chart consumer before implementation. No Git/index/Engine, frozen/Claude/DeepSeek/source/dependency changes, or old rebuild. Author verification only; no independent milestone or original theorem completion claimed.

## Exact produced collar data

Module/namespace `CollaredNeatTubeProducer` / `Poincare4D.CollaredNeatTubeProducer`.

`CollaredNeatTube T f a S` stores `neat : ActualOriginalNeatTube.NeatTube T f a S`, actual positive width<1/4, and

```lean
readout : ∀ t (v:Fin 3→ℝ), ‖v‖≤width →
  (|t|<width → neat.correction(t,v)∈T.chart.source ∧
    f(T.chart(neat.correction(t,v)))=f(T.center t)) ∧
  (|t-1|<width → neat.correction(t,v)∈T.chart.source ∧
    f(T.chart(neat.correction(t,v)))=f(T.center t))
```

These are true product neighborhoods for ALL real times near0/1, including times outside the closed core interval. The normal inequality is inclusive, preserving whole normal-boundary points; the existing maximum norm on Fin3→Real is retained. The correction is exactly the SAME actual global map stored by this N. All old NeatTube whole-box source/D, genuine embedding, interior-outside, level feet, normal labels, axis/middle identity, positive radius and actual positive time fderiv properties are retained. Existing `C.neat.map_axis` and `C.neat.feet_level` directly provide the already-proved exact closed-axis and whole-foot relations, so no duplicate wrapper declarations were added.

`exists_collared_neat_tube` has EXACTLY the old `exists_neat_tube` telescope:

```lean
(T:RegularArcTube D p q) (hD:IsOpen D) (hS:IsClosed S)
(hf:ContMDiff I4 IReal ∞ f) (a:ℝ)
(hraw:S⊆{x|a≤f x})
(hcore:∀t∈Ioo (0:ℝ) 1,T.center t∉S)
(h0:f(T.center0)=a) (h1:f(T.center1)=a)
(hd0:deriv(fun t=>f(T.center t))0<0)
(hd1:0<deriv(fun t=>f(T.center t))1) :
Nonempty(CollaredNeatTube T f a S)
```

No G, previously chosen N, endpoint calibration, germ, radius, inverse, or desired embedding/whole-box certificate is an input. The proof chooses ONE actual G, eta and readout from6d4 `exists_same_tube_endpoint_splice`; it calls d89 whole-control with THAT SAME G to construct N, and saves THAT SAME eta/readout. It does not invoke arbitrary bare-NeatTube choice and try to add a desired germ afterwards.

## Same correction/germ under restriction and actual whole chart

`CollaredNeatTube.restrictRadius C r hr hrC` uses existing77a NeatTube radius restriction. Correction, width and full readout are definitionally unchanged; all whole closed-box properties persist.

`exists_charted_collared_neat_tube C` produces

```lean
∃ C' : CollaredNeatTube T f a S,
 C'.neat.correction=C.neat.correction ∧ C'.width=C.width ∧
 C'.neat.radius≤C.neat.radius ∧ C'.neat.radius<C'.width ∧
 range C'.neat.map⊆range C.neat.map ∧
 ∃ A:PartialDiffeomorph ArcModel I4 ArcParameters M ∞,
  (∀z:ClosedArcTubeDomain C'.neat.radius, (z.time,z.normal)∈A.source) ∧
  (∀z:ArcParameters,A z=T.chart(C'.neat.correction z))
```

The source statement uses actual subtype projections, not informal z.time/z.normal. Existing77a constructs A and its real joint inverse on the whole original closed tube neighborhood; no IFT proof is repeated. Set r=min(rA,width/2), yielding a positive radius strictly smaller than width. True source coverage is inherited via the existing literal time/normal-label inclusion; every closed normal boundary vector then lies within the saved readout width. The final formula is GLOBAL, not merely equality on the closed cylinder, so root can perform actual local pullback on the true A.source without replacing the map. The chart's smoothness and inverse are genuine PartialDiffeomorph data. No global continuity of a partial chart outside its true source is asserted.

## Actual official compiler and all-owned audit

Executable `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.

- `build/CollaredNeatTubeProducer-001.json`: first actual math compile, exit0, source SHA256 `ad0b850fee05c2ec4deee8ff730ab1825c5de7e19ab93cbc8652369430dfc19e`. Only harmless unused section-variable warning on the chart consumer.
- `build/Audit-001.json`: actual exit0 ALL23/std3/safety, source SHA256 `a9bf5ba45af83fa1f6e859bffc275cbfe79d29f2017d8957aa05da75e0ae2f57`.

ALL23 includes two actual existence theorems, the genuine radius-restriction function and generated structure/internal declarations; it does not mean23 independent geometry theorems. Automatic module-owned discovery checks transitive axioms only propext/Classical.choice/Quot.sound, rejects owned axioms, unsafe, partial and implementedBy, and explicitly prints both terminal axiom dependencies. Current exact source/environment/log/object hashes, source stability, actual process UTC start/finish and exit0 are checked in successful-receipts.json. The three direct predecessor source/object bindings are recorded without copying or rebuilding old dependencies.

## Precise remaining boundary

This is a genuine produced collar-retaining NeatTube, plus a same-G whole ambient chart after honest radius restriction. It is not a universal conversion of an arbitrary already-chosen bare NeatTube into a collared one. In particular, old finite bare families must construct compatible collared choices inside their actual protected regions rather than assume a missing readout germ.

The saved statement is an actual ORIGINAL-f height readout, not yet a retained/frontier halfspace identity. Such an identity needs the SAME original-R physical retained set, true anchors and connected raw-component saturation; root owns that consumer. Level equality alone is not promoted to retention. No whole-neat finite-family refinement, canonical smooth closed-box structure, full relative(5,4)1-handle pair/exchange, π0 injection, global Whitney disk/framing, DET, cancellation, product or original Poincare completion is claimed.
