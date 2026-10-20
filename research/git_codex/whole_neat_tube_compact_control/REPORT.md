# Whole neat-tube compact control — frozen author result

CX-WHOLE-NEAT-TUBE-COMPACT-CONTROL. Exclusive scope `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/whole_neat_tube_compact_control`. Author-compiled; no independent milestone acceptance is claimed. Root handles Git/index/Engine; none were operated here. Frozen earlier sources, root's active splice source and all old dependency objects were left unchanged. No dependency rebuild or full-library census.

## Exact proved intermediate consumer

Module/namespace `WholeNeatTubeCompactControl` / `Poincare4D.WholeNeatTubeCompactControl`.

`exists_whole_neat_tube_control T hD hS hf a hraw hcore h0 h1 hd0 hd1 G hG hnormal haxis eta heta hread` produces

```lean
∃ r : ℝ, 0<r ∧ r≤T.radius ∧
  (∀ z : ClosedArcTubeDomain r,
    G((z.1:ℝ),(z.2:Fin 3→ℝ))∈T.chart.source ∧
    controlledTubeMap T G r z∈D) ∧
  IsClosedEmbedding (controlledTubeMap T G r) ∧
  (∀ z : ClosedArcTubeDomain r, 0<(z.1:ℝ) → (z.1:ℝ)<1 →
    controlledTubeMap T G r z∉S) ∧
  (∀ v : Metric.closedBall (0:Fin 3→ℝ) r,
    f(controlledTubeMap T G r (zeroTime,v))=a ∧
    f(controlledTubeMap T G r (oneTime,v))=a) ∧
  (∀ z : ClosedArcTubeDomain r,
    0<fderiv ℝ (fun u:ArcParameters => (G u).1)
      ((z.1:ℝ),(z.2:Fin 3→ℝ)) (1,0))
```

The actual closed time subtype points zeroTime/oneTime are explicitly constructed in the Lean statement. The literal map is

```lean
controlledTubeMap T G r z = T.chart (G((z.1:ℝ),(z.2:Fin 3→ℝ)))
```

Inputs: SAME actual T:RegularArcTube D p q on the original smooth boundaryless Euclidean4 model; D OPEN; S CLOSED and S⊆{x|a≤f x}; f globally C∞; original core outsideS at every t∈Ioo01; original scalar endpoint heights a and actual derivative at0<0<derivative at1. G is genuinely global C∞, retains normal labels, fixes the entire original axis, and has actual original height readout/source containment on positive product neighborhoods of both endpoints. Only eta>0 is used; no eta<1/4 strengthening is needed.

**G and its local endpoint readout are explicit INTERMEDIATE helper inputs.** Root's separately authored `SameTubeEndpointSplice.exists_same_tube_endpoint_splice` constructs exactly this data from T/f and true nonzero endpoint derivatives. It is not imported or re-proved here, and the current theorem is not represented as an unconditional original-R terminal. No radius, whole-box safety, derivative positivity, monotonicity, embedding or inverse certificate is an input.

## Genuine whole-box proof

`exists_endpoint_below_width` derives actual small one-sided below-a intervals from original endpoint heights, actual derivative signs, C1 continuity of the scalar derivative and the real mean-value theorem. The width is produced internally.

Write H(z)=T.chart(Gz). Its continuity is proved ONLY on O0=G-preimage(T.chart.source). On this true domain, source openness and D openness give open O00=O0∩H-preimage(D). Choose positive delta within both the derived low-height width and the actual local readout width. Construct ONE open O=O00∩(time-near-endpoints OR H-preimage(S-complement)). Openness of the H-preimage is relative to O00, using ContinuousOn; no global continuity of the total partial chart is asserted. This O contains the WHOLE original Icc01 axis: original tube source/axis/image supplies source and D, and actual core avoidance supplies the middle clause.

Apply committed80cb `exists_same_normal_closed_embedding` to s(z)=(Gz).1 on this actual O, using its C1 restriction and actual axis identity. This internally supplies uniform source radius and strict monotonicity for every normal fiber. Shrink that radius with eta and T.radius. Actual old chart injection, unchanged normal labels and proved strict time monotonicity imply injection of H on the literal closed box. Continuity plus compactness gives genuine IsClosedEmbedding.

For every interior time and EVERY closed normal vector, the O condition either directly puts H outside S, or puts its time inside one of the true endpoint readout/negative-height intervals. In the latter case f(H)<a and S⊆{a≤f} force H outsideS. At exact endpoint times, the same readout gives f(H)=a on the WHOLE two normal feet. The final terminal ALSO explicitly retains the actual positive time-direction fderiv of fst∘G at EVERY closed parameter, extracted directly from the proved uniform bound at the restricted radius; this supplies the next genuine block-IFT/local-chart consumer without assuming such positivity. The same O simultaneously proves the WHOLE new image in D and G-image in the SAME old chart source; the new corrected times need not lie in the old closed Icc01 tube.

## Actual build and owned audit

Official executable `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.

- Primary `build/WholeNeatTubeCompactControl-003.json`: actual exit0; current source SHA256 `e9f4e08a48327797775b211f022596987e670d58e9c9d7e18e1a0a17cdacf233`. Only harmless unused section-variable IsManifold warning.
- `build/Audit-002.json`: actual exit0; current source SHA256 `19fc50c6d78c64dc963852e99b59e72f8523033ad13e40bd00ad4453f0089ef4`; ALL4/std3/safety.

ALL4 consists of two actual theorem declarations, the literal map definition and one generated proof declaration, not four independent geometric theorems. Every owned declaration is automatically discovered by owning module, checked for only propext/Classical.choice/Quot.sound transitive axioms, and rejected if an owned axiom, unsafe, partial or implementedBy declaration. The terminal also has explicit printed transitive axiom output.

Current exact source/environment/log/object hashes, source stability, real process UTC start/finish and exit codes are verified in successful-receipts.json. Failed001, the earlier pre-strengthening math002 and Audit001 are preserved as historical evidence. Only math003/Audit002 bind the final strengthened terminal. Direct source/object binding includes original T, committed same-fiber producer80cb and standard calculus. No old compilation was repeated.

## Exact remaining boundaries

The root must internally supply G in its final T/f or original-R consumer and instantiate D,S, endpoint level/derivative/core data. Whole foot height=a by itself does NOT prove those feet lie in retainedS/frontier; actual retained anchors and connected level-disk component saturation are still needed when that is the desired physical interpretation.

The current theorem supplies a genuine topological closed embedding with an actual smooth coordinate formula on its true open source. It does not declare a canonical smooth structure on the closed box, a global partial diffeomorphism/inverse for G, or any unstated ambient framing agreement. No full relative(5,4)1-handle pair/exchange, π0 injection, global Whitney disk/framing, DET, cancellation, product or original Poincare completion is claimed.
