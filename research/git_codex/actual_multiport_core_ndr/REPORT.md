# Actual multiport core NDR and original-block consumer

## Proved original contracts

`Poincare4D.ActualMultiportCoreNDR.actualMultiportCoreNDRTarget_holds` accepts
only arbitrary `n : ℕ` and `sign : Fin n → Bool`. It constructs global
`NDRData (PositiveBoundary sign) (allOriginalCores sign)` for the union of every
original explicit port core. Each original tube map, radius, core clock and both
normal coordinates are unchanged. On the entire original closed transverse disk
(including its edge), motion is exactly `(z,w) ↦ (z,(1-t) • w)` and distance is
`min (‖w‖ / δ) 1`. Support lies in one compact finite union disjoint from the full
original negative collar.

`actualMultiportBlockCollapseTarget_holds`, also with only `n/sign`, consumes the
SAME NDR and SAME original `blockPresentation.realization` to construct a
continuous strong deformation of the actual signed kinky block onto the literal
`coreDisk` image union ALL original port rays. It fixes that union pointwise,
starts at identity, ends in it, and preserves the explicit `cylinderMotion`,
`motionTime` and `cylinderHeight` formulas on every old closed port tube.

## Noninterference and no witness replacement

Each enlarged chart lifts through the common quotient coordinate map. Equality
of two actual image points implies equality in the old sigma space, hence equality
of their original port labels. `wideCharts_disjoint` proves the entire ranges
disjoint, with no new disjointness assumption and no need to shrink the original
closed attaching tube. `chartMotion_mapsTo` proves actual invariance of each
range. Every other port motion is identity there and its distance is one.

The combined distance is the finite product. The combined motion is a finite
composition on the same time parameter. Exact per-region formulas are proved
using disjointness and the duplicate-free finite enumeration. This discharges
all six NDR fields, including the endpoint condition, rather than assuming a
successful global deformation or a future seam extension.

`allOriginalCores_iff` identifies the union with the already existing original
`ExplicitFiniteGeneratorTubes.coreCircle` ranges. `zeroPortNDR` explicitly has
distance one and identity motion; `allOriginalCores_zero` and `allPortSpine_zero`
prove the corresponding empty-port sets. `one_kink_resident` witnesses the
nonempty one-port case and original tube motion. No inhabited-index premise is
used by the general construction.

## Mathematical scope

The boundary NDR fixes the full negative collar because its support avoids it.
The transported block deformation need NOT fix the full negative face: its MC
height changes outside the port core set. This package does not assert that
stronger relative statement, parent-child full-seam compatibility, two-block or
whole-Stage SDR, complement π₁ control, Freedman 4.4/4.5/5.1, design/shrinking,
infinite Casson standardness, Whitney disk embedding/DET or original Poincaré.
The union of port rays is a real block subset, not a redefined standard block.

Source meaning follows Freedman 1982 p.379's block mapping-cylinder/core picture
and p.385's cores plus connecting mapping cylinders. This is a concrete formal
relative-neighborhood construction supplying that assembly, not a claim that
Freedman's complete reembedding theorem has been formalized here.

## Validation and provenance

Author: Codex / relative_three_stage_next. Existing single-port NDR and chart
proofs are reused; root's relative MC proof and C's realization identities are
reused. This package authors actual range disjointness, finite simultaneous NDR
and the full original all-port consumer. See SOURCE_PINS.json and VERIFICATION.json.
Frozen targets and expanded raw types are textually and Lean-definitionally
identical. All owned declarations are checked for standard axioms and absence
of unsupported implementation replacements. Failed attempts remain in build/;
only final successful source-bound receipts count. Supplier objects were reused,
not rebuilt. Author validation is not claimed as independent semantic acceptance.

The first all-owned audit rejected the compiler-generated `listMotion._unsafe_rec`
from the source-level recursive ContinuousMap definition. The definition was
replaced by the existing library `List.foldr`, preserving the finite composition
and all theorem contracts. The affected owned modules were rebuilt; the gate was
not relaxed and the failed audit receipt was retained.

Final validation: 10 final modules, all exit 0 with zero warnings; ALL 91,
PRIVATE 0, GENERATED 27. Both literal raw types and both frozen targets are
verified. The final all-owned audit is AuditMultiportNDR-002, not the rejected
first attempt. `environment/verify.py` validates exact source/snapshot/log/object
bindings and all final receipts. Independent mathematical review is pending.
