# T1 local-degree staging

The source audit walked the missing import closure of
`DifferentialGeometry.Topology.LocalDegree.ChartParity` in the environment
inherited from continuation 5. Only `ChartParity` was absent from the ordered
path. `EmbeddingParity` and its import closure were already supplied by the
accepted signed-coface overlay. The manifest preserves the resolved object
paths, exact source hash, and the import walk. The audit found zero matches
in code and prose for the forbidden tokens, including `termination_by`.

The [union overlay](dev/staging/union) is the first path entry containing
`DifferentialGeometry`. It links existing object files and their companions
and stores the newly built object inside the scope. Staging used the pinned
Lean binary and the 600-second, 8-GiB watchdog, with the queue capped at two
concurrent builds. The sole staged build exited 0 in 42.6 seconds at 3026 MiB.

- [Source audit manifest](dev/staging/manifest.json)
- [ChartParity build receipt](dev/staging/runs/DifferentialGeometry.Topology.LocalDegree.ChartParity/001/receipt.json)


`A9XStagedAudit6` officially passed. It traversed 83,658 reachable declarations
from the corrected atlas and all 12 declarations owned by the staged module.
The atlas itself reaches parity constancy, parity addition, embedding parity
constancy and the degree-to-determinant comparison. The closure contains
exactly `Quot.sound`, `Classical.choice` and `propext` as axioms.
