# Native index-zero basin height entry — author PASS

`Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow.mem_modelBall_of_mem_indexZeroBasin`
proves the exact actual-flow target: given actual D/F, smooth g, hp, k(p)=0,
z∈F.indexZeroBasin(p), and 2(gz−gp)<rm(p)², conclude z∈χp''{y | morseNorm 5 y<rm(p)}.
There is no Boundaryless assumption, reference hardcoded flow or desired entry certificate.

The proof ports Substrip.lean:99–157: reverse the actual continuous flow from a basin hitting time,
take its first exit from the open model ball, and bound all pre-exit model radii by
ρ=√(2(gz−gp)) using actual F.f_flow_le and the zero-index Morse normal form.
The height bound gives ρ<rm. Compactness of the smaller closed chart ball contradicts the first exit.
The unimported reference first-time helper is reproduced privately as a nine-line pure topological proof;
the zero-index normal-form computation is expanded inline. Neither needs a boundary hypothesis.

| Check | Status | Evidence |
|---|---|---|
| Exact actual entry theorem | PASS | NativeIndexZeroBasinLevelEntry-003, empty log |
| Sole ALL-owned gate | PASS | AuditIndexZeroBasinLevelEntry-001, all 4 declarations, std3/safety |
| Independent semantics | NOT_REVIEWED | Author checkpoint only |
| Human expert | NOT_REVIEWED | No acceptance inferred |

Only the new exclusive scope was written. Existing flow, attraction, radial-ray, q/p and supplier files
were not edited or rebuilt. The future actual cancellation transit setup is the consumer; no cancellation,
product, DET or original Freedman completion is claimed. Exact target and full types are preserved separately.
