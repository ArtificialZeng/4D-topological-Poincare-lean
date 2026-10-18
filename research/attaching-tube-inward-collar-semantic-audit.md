# Independent audit: actual attaching-tube inward collar

Frozen source: `formal435/Poincare4D/AttachingTubeInwardCollar.lean`, SHA-256 `3290e3808ae58cfd395d34bcfaffa9d47fc24a9f94866617ca6eea22f31695f7`. No source edits.

Result: **pass within its stated actual-model scope**. `sideMark` uses the actual protected whole attaching map, its actual boundary membership, and its proved avoidance of the retained compact outer collar. Its closed embedding is derived from the actual map's closed embedding and compact source. The inward map is the whole-side global collar composed with this actual marking and the identity on time, so its embedding and zero-time marking are actual consequences of the proved global collar. The complete marking lies in the ambient open set `offCoreAndCollar`; the source does not claim that the product of the smaller closed solid torus with time itself has ambient-open image at its torus edge.

For positive times the actual height is 1-t. The source checks the resulting strict interior condition on both actual quotient pieces: on the local piece one physical radius is less than the normal radius; on the outside piece the base has norm less than 2 (from avoiding the old collar) and the normal radius is strictly smaller. The half-time interval is genuinely contained in Ico 0 1. Restricting the actual embedding to its compact product gives the stated closed embedding, with the original marking still exact at time zero.

This supplies a true parent-side product collar on the protected marking and an ambient open collar neighborhood containing the whole marking. It does not prove the attachment's corner-flattening charts, a required zero-framing comparison, or Casson-handle standardness.

Independent verification: fresh direct-source Lean check and eight key public axiom queries succeeded with zero warnings; only the three standard axioms occur. The target and eight relevant dependency-source hashes were unchanged. Evidence: `research/attaching_tube_inward_collar_semantic/`.
