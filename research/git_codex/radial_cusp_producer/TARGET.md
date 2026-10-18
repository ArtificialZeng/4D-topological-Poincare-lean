# Actual target: explicit square-root cusp

Module/namespace: `RadialCuspProducer`. Main theorem: `RadialCuspProducer.cusp_E3`.

For E3=EuclideanSpace ℝ (Fin 3), arbitrary c:ℝ, scale>0, continuous w:ℝ→ℝ with w(t)>0, use the actual displayed definitions

```text
height c scale (s,z) = c + scale*exp(s) + ‖z‖²,
cusp c scale w (s,z) = (height, (w(height)/sqrt(1+‖z‖²)) • z).
```

The four simultaneous outputs are full `IsOpenEmbedding`, `IsProperMap` on the literal subtype `{x:ℝ×E3 // 0≤x.1}`, the height/width inequalities at every point, and the exact center value `(c+scale*exp(1),0)`. No positivity of c or global lower bound for w is assumed. Generic helpers use finite dimensionality only for properness. No desired embedding, properness, fitted corridor, ray, or certificate is supplied as a premise.

The DS009 contract expressly permits this square-root alternative to its earlier rational formula. The functions are not identified. The contract's mathematical scalar name λ is spelled `scale` in actual Lean because λ is reserved syntax.

Proof scope: explicit local cusp only. Original-center radialization, corridor width production, inversion/coordinate transports, pairwise-disjoint locally finite family assembly, actual whole omitted-hole containment, finite-exception control, and S2 remain outside this proof. The previous bounded plan is frozen separately.

Attribution: the cusp formula/height mechanism was developed in Codex coordination. The actual unit-ball homeomorphism and standard topological APIs are pinned Mathlib. The exponential open-embedding idiom follows the separately credited `PunctureRaySeedPrimitive.escape_openEmbedding`; that proof's source is read-only and is not imported or duplicated as a new puncture theorem here. DeepSeek had no DS009 source/WIP when root transferred the task after its exhausted goal-round limit; no DeepSeek cusp proof is claimed. All code here is Codex's new local proof, pending nonauthor review.

Formal gate: fresh complete target plus two unchanged Mathlib references (CompactlyCoherentSpace and Proper.CompactlyGenerated), with all module-owned private/generated declarations checked for strict safety and only propext/Classical.choice/Quot.sound. The old closure is selected from the independently frozen primitive peer source/main bank, with native companions and actual loader paths bound. Development used the DS006 peer bank only for discovery; formal evidence must select no development/DS006 target or unpaired reference object.
