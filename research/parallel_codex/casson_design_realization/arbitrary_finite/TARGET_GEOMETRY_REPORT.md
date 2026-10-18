# Actual target block geometry — author verification

`FiniteTargetGeometry.lean` is frozen at SHA256 `58601bdb45f0362014c9721b9e7672481efeec74522618ce51bbe4c51b57a673`.

It proves the actual original radius-`outerRadius n` closed disk bundle is covered by its pure planar host and the disjoint physical disks centered at `4*k`, of radius `7/4`, times the entire original closed normal disk. No target coverage, interface, or homeomorphism certificate is an input.

`hostBase_mem_base` proves that the larger removed block disks already exclude every actual plumbing port hole. Thus `hostBaseCoordinates` is a literal homeomorphism, with original subtype/product topologies, from the original host to `HostBase n × closedBall 0 normalRadius`. There is no unexamined residual hole condition.

`hostTarget` and `targetBlock k` are actual closed embeddings. The latter has physical base `4*k+(7/32)•z`, with `z` in the original radius-eight disk, and fixes the complete normal parameter. Their ranges are characterized by distance at least/at most `7/4`. The blocks are pairwise disjoint, and `target_host_blocks_cover` covers the whole target.

The complete `target_interface_iff` proves a host/block collision occurs exactly when the block's original base parameter is on the radius-eight circle and the host point is `targetInnerHostPoint k (z,normal)`. It includes the normal rim; no condition restricts the complex phase or selects core-only parameters.

This is the pure target-side geometry consumed by root's `FiniteMarkedPair.lean`. It does not itself assert cancellation or Casson standardness. Source-side collisions are separately proved by the six frozen decomposition sources. Geometry's independently accepted `HostNormalPhase` supplies the genuine twist needed before the two decompositions can be compared.

Official Lean 4.35.0 author gate compiled this entire source into a fresh empty object directory, excluding the development target. It enumerated every compiled constant and used native `collectAxioms`; all 40 constants (17 public, including all generated/private constants in the complete census) use only `propext`, `Classical.choice`, and `Quot.sound`. The complete source emitted no diagnostics. The 6,842 actual loaded header paths include Init; all 18,274 tracked source/config/prior-object/sidecar artifacts and namespace-overlay targets remained fixed.

Evidence: `target-geometry-evidence/verification.json`, `compiled-declarations.json`, `public-declarations.json`, actual loader, and before/after hashes. Prior own decomposition author objects and root's independent phase/radius objects were reused read-only. The earlier finite marked-pair independent overlay supplies the remaining old dependencies. No old library rebuild or independent review of this source is claimed by this author gate.
