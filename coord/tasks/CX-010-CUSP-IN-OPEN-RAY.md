# CX010 — produce the width inside an actual open ray neighborhood

Owner: Codex. Branch agent/codex; worktree /Users/zeng/Lean4D-worktrees/codex.
State: MERGED; exact scoped L1 accepted at integration 0df52621489b3428ae19b5dc68890c2246715c96. Source proof41b86a22517ad863ecf268b256f65ef463540bb8; independent peerbc6dd57d64e6d33a65dec9d735cf950ddca6aaae.

Let E3 := EuclideanSpace ℝ (Fin 3). For an open V : Set (ℝ × E3) with (0,0) ∉ V and ∀ t ≥ 3/4, (t,0) ∈ V, define the actual width

```lean
rayWidth V t := min 1 (Metric.infDist (max (3/4) t, (0 : E3)) Vᶜ / 2)
```

Prove this width continuous and strictly positive. With the SAME displayed map G := RadialCuspProducer.cusp (3/4) (1/(4 * Real.exp 1)) (rayWidth V), prove

```lean
Topology.IsOpenEmbedding G ∧
IsProperMap (fun x : {x : ℝ × E3 // 0 ≤ x.1} => G x.1) ∧
Set.range G ⊆ V ∧ G (1, 0) = (1, 0)
```

A dimension-independent helper is welcome only if the actual E3 instance is compiled. No desired chart/G/width positivity/properness may be taken as an additional hypothesis. This discharges width production for the original end-corridor consumer; it does not construct the global original-center family or compare whole prescribed holes.

Mathematical sources: elementary distance to the nonempty closed complement and the existing Mathlib metric APIs; this explicit construction is ours, not a quoted theorem. Intended normal-tube consumer: Lashof printed pp.308–309, recorded in euclidean_end_tube_producer_plan. Dependency: CX009 proof 37131dd3a26770c901e50756acda07e544dc4d8c, independent peer 3c5afb3cbe0c6677b6ff4b35ae86402f24071ede, L1 actual integration 6ae6d9d3203ef49dca89b1f6d7366fcdae2c28fa. Use the frozen independent cusp bank, not the still-pending DS006 inherited rebuild.

Acceptance: actual official Lean 4.35.0 source compilation; all target-owned/private/generated strict flags and transitive std3 audit; actual loader/source-object provenance; independent semantic/kernel review; exact proof commit then handoff. No change to any earlier frozen source, receipt, shared cache or another worktree. Actual author/peer/integration: all12 owned declarations pass strict std3, with fresh source in each relevant gate and fixed inherited inputs. Full global family remains open. After two substantive failed proof approaches, report the exact obligation rather than adding conditional wrappers.
