# Actual Whitehead meridian boundary topology

Base `ce3a359f2fd43e2eb67c399d816e885cea3a1b78`.
The exact disk-cut consumer is `WhiteheadDiskCut.signedCore_intersects_of_essentialBoundary`
from the packet accepted at `7a1767bb884b5a5d96cf8ce02738448b627d7811`.

Prove `WhiteheadDiskCut.EssentialBoundaryNonseparation` in the original
radius-two outer torus, then use it in the existing signed-core consumer.
Keep the same disk map, its boundary product chart, and both signs of
the original core. The entry point takes the essentiality witness already
defined for `WhiteheadDiskCut.boundaryMap`.

Official Lean 4.35.0 runs with the original runner and per-run bounds
of 240 seconds, 8 GiB resident memory and 8,000,000 heartbeats.
