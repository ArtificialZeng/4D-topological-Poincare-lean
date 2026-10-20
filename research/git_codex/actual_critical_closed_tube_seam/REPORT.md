# Actual boundary-including critical tube seam

Author result: the SAME actual canonical literal-complement map restricts homeomorphically from the entire lower level minus an OPEN larger attaching tube to the entire upper level minus the corresponding OPEN larger belt tube. The restriction includes the whole boundary and has the exact original unit-parameter seam formula, with its actual inverse. This is a four-level seam result; the full five-dimensional handle attachment and the original topological Poincare theorem remain open.

## Exact geometry

Keep the original chart `Dq`, original sphere maps, `rho`, original field/complete flow `F/Phi`, `sigma = rho/2`, `h = handleHeight Dq`, `r = handleRadius Dq`, and literal endpoint heights `ell = c-h`, `upper = c+h/2`. Derive only

```
tau   = 2*rho/3
gamma = sqrt(tau^2+h/2).
```

The proof derives `0 < sigma < tau < rho < r`, `gamma < r`, and `beta < gamma`, where the previous target cutoff is `beta = sqrt(sigma^2+h/2)`. Since `h = r^2`, the target-radius arithmetic is `gamma^2 = 4*rho^2/9+r^2/2 < 17*r^2/18 < r^2`.

Both larger CLOSED normal-subdisk images remain inside the SAME closed barrier ball. The actual original tube formulas give

```
attaching tube: totalnorm^2 = 2*h+2*normalnorm^2
belt tube:     totalnorm^2 = h+2*normalnorm^2.
```

At cutoffs `tau` and `gamma`, each bound is `2*h+2*tau^2 = 2*h+8*rho^2/9 < rb^2 = 2*h+rho^2`. No change of chart, sphere radius, original flow radius, field-matching region or endpoint height is made.

`openAttachingTubeImage Dq tau` and `openBeltTubeImage Dq gamma` are literal images under the unchanged original tube maps, using strict normal-norm inequalities. Their independently proved inverse-chart descriptions retain all of the original tube's chart-target and total-norm restrictions. The original tube inverses prove both exact image equalities, and the original chart continuity proves these literal images are open in the entire actual levels.

`incomingSeamComplement` is the entire lower full level minus `openAttachingTubeImage Dq tau`. `outgoingSeamComplement` is the entire upper full level minus `openBeltTubeImage Dq gamma`, represented via the same point-preserving upper-height equality proof. Both are closed subsets with their inherited topologies. Both lie inside the old literal open complements used by canonical59. General boundary-membership theorems apply to ANY original tube parameter whose normal norm equals `tau` or `gamma`; thus the retained-boundary statement is not restricted to a chosen finite set of parameters.

## Genuine restriction and seam

For every point of the old literal complement, `canonicalLiteral_openTube_iff` proves exact membership correspondence in the two larger OPEN tube images. The proof uses the actual exterior-preservation iff on the global branch: both larger tube images lie inside `closed rb`, so exterior points avoid both. On the genuine local branch it uses the actual original normal-coordinate identity

```
||negative coordinate of G(x)||^2
  = ||positive coordinate of x||^2+h/2.
```

The true original tube image descriptions then give both directions of the cutoff correspondence. No desired image, matching, seam, direction or gauge certificate is an input. `canonicalLiteral_closedComplement_iff` takes complements of this exact iff. The ordinary Mathlib `Homeomorph.subtype` API constructs the restriction, and two point-preserving subtype identifications expose the whole-level closed complements. It supplies the actual inverse and continuity; no generic gluing framework is introduced.

For ALL `u : CellBoundary 3` and `v : CellBoundary 2`, the original lower tube point has inverse-chart split coordinates

```
(sqrt(2*h+tau^2)*v, tau*u).
```

The actual radial/sqrt forward expression sends these coordinates to

```
(gamma*v, sqrt(tau^2+3*h/2)*u).
```

Because `r^2+gamma^2 = tau^2+3*h/2`, this is exactly the ORIGINAL belt-tube point with normal parameter `gamma*v` and sphere parameter `u`. The theorem `canonicalLiteral_seam` proves the ambient equality for the actual old map. `closedSeamHomeomorph_seam` proves the stronger equality in the closed-complement subtype:

```
H (attachingTubeMap Dq (tau*u, v))
  = beltTubeMap Dq (gamma*v, u),
```

with all domain, level and radius proofs constructed from the original data. `closedSeamHomeomorph_symm_seam` proves the actual inverse equality. Both forward and inverse physical bottom/top SET iff laws are retained. Under the exact canonical endpoint atlases, `closedSeamHomeomorph_eq_canonicalDiffeomorph` and its inverse counterpart identify every retained point with the SAME canonical59 diffeomorphism and inverse by reflexive equality. The closed subspaces are supplied as Homeomorph domains; this task introduces no replacement smooth atlas on them.

## Original consumer

`exists_original_selected_closed_tube_seam` starts from original `M`, `h : M ≃ₕ Sphere4`, and `p : M`. It explicitly constructs `R0`, a boundary-separated `Rsep`, and the SAME `refinedOriginalRealization Rsep`. It retains original stage frames, actual handle collars and regular buffer transport.

At each selected index-two stage it outputs true endpoint regularities, then installs the exact `actualFullLevelSmoothChartedSpace` atlases. It outputs the original genuine `F/Phi`, defines `E` to be the SAME canonical59 `canonicalLiteralDiffeomorph`, and outputs the closed-complement restriction `H`. Its conclusion includes both exact pointwise `H/E` identifications, the actual `E` parameter seam equality, whole forward and inverse `H` seam equalities, and both physical end SET iff laws. There is no opaque realization representation, additional regularity premise, new chart or new radius for the field.

## Evidence and scope

Three mathematical modules were compiled in order using the pinned official Lean 4.35.0 and existing inherited object banks. No unchanged library was rebuilt. The final logs for all three mathematical modules are empty and their exit codes are zero. `Audit.lean` checks every declaration owned by all three mathematical modules, including generated/private/internal names, permitting only transitive `propext`, `Classical.choice`, and `Quot.sound`; it rejects owned axioms, unsafe, partial, and `implementedBy` declarations. Exact final module counts and receipts are recorded in the frozen manifest.

The toolchain-version record reports Lean 4.35.0, arm64 Apple Darwin, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Each final receipt records exact argv/cwd, finish time, elapsed time, stable before/after source SHA-256, environment SHA-256 and log SHA-256. The frozen `READY_FOR_COMMIT.json` also hashes sources, tools, output objects, selected exact dependency sources and the toolchain record.

Immediate proof dependency: smooth literal59 `56fe61392bfc3b0c7eca6fae24fd6637dec8f3a8`, frozen manifest SHA-256 `079e3c0a7f15a4de368d6d6bc518fc51daf36fc7391d5eb2af16ea2cd7bfa005`. The inherited literal42 and union117 pins remain `9ad1cf5a550361e03bece10089a7fadcda77678b` and `b7e5a32c04210771389c28df54bc03d3ee86a1f9`. No independent review or integration status for this successor is inferred from these dependencies.

No Git/index operations, prior frozen or synced source edits, global state/environment edits, root normal-frame edits, other-worker edits or UI operations were performed. Author compilation/audit/freeze are supplied for root integration.

## Remaining mathematics

The next actual consumer is the upper four-level adjunction of this closed complement with the original closed `D2 × S2` belt product along the proved original seam, including exact whole-upper coverage and injectivity. That adjunction is not claimed here. A full five-dimensional critical cobordism/handle attachment, corners, relative cancellation, Whitney/Casson/DET, proper product and the final topological Poincare argument also remain open.
