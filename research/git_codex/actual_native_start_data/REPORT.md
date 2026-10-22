# Actual native sphere StartData

Author candidate; independent semantic review pending. The original Freedman theorem
and complete finite disk clearing remain incomplete.

## Proven result

`actualNativeStartDataTarget_holds` proves the compiled unchanged target. For an
actual mixed hit q of the SAME fixed sphere `normalSlice O T a`, and an actual disk
map δ with `δ p = beta q.1` and equal native derivative range, it constructs
`d : ManifoldArcRealization.FiniteFamilyDiskClearing.StartData
  (I := sphereComplexModel) (J := JFour) (normalSlice O T a) δ p`
with `d.chart.symm 0 = q.2`.

All original StartData fields are supplied: genuine partial diffeomorphism,
zero in target, local smooth parametrization on its open chart target, center,
formula, injective derivative, complementary/disjoint tangent range, and unique
preimage on the whole original sphere.

`actual_original_mixed_position_with_start_data` has the complete original raw
mixed-position input hypotheses. It internally invokes the proved original raw
producer, retains its SAME V/Bnew, relative replacement, whole collar, original
position and both original side parameters, and appends StartData at each hit.
No mixed-position success is added to those original input hypotheses.

## Model conversion and proof mechanism

`sphereComplexCoordinates` is the real continuous linear equivalence
E2 → (Fin 2 → ℝ) → ℝ × ℝ → ℂ.
`sphereComplexModel` uses Mathlib's `transContinuousLinearEquiv`; it preserves the
original `ChartedSpace E2 (CellBoundary 3)`, topology and points. The boundaryless
and manifold instances are proved, not postulated. `sphereModelChange` is the
proved identity diffeomorphism between the two model readings.

`mfderiv_complex_model` gives the genuine chain rule. Its inverse identity
coordinate derivative is a continuous linear equivalence, which proves
`range_mfderiv_complex_model` and `injective_mfderiv_complex_model`.
`exists_start_data_native` then reuses the old proved
`exists_start_data_of_interior` consumer. The actual specialization obtains
smoothness, derivative injectivity and whole-source uniqueness from
`normalSlice_smooth`, `normalSlice_derivative_injective`, and
`normalSlice_closedEmbedding`. Equality transport in the original IsCompl clause
is eliminated by `tangentTransport_comp_range`, using equality elimination.

## Remaining boundary

The pointwise theorem explicitly requires the actual δ/beta point-value and
native derivative-range correspondence. The separate round-lens transport owns
those statements. No supplied successful chart, parametrization, regularity,
whole-source uniqueness or post-transport transversality is accepted instead of
original geometry. ExitData, disk reparametrization, complete Position/clearing,
embedded disks/Whitney/DET and the original Freedman theorem are outside this result.

## Verification and provenance

Official Lean 4.35; current sources and exact receipts are recorded in
`VERIFICATION.json`. The source-bound watchdog build wrapper is reused unchanged
from the actual original mixed assembly. Only own objects are prepended. Two
missing old-consumer dependency directories were appended using existing objects:
`core_normal_immersion_atlas` and `ordinary_endpoint_source`. Their source bytes
match the Codex-desk reference copies. No old library rebuild is claimed.

Core and main compiled at `NativeStartCore-002` and `NativeStartMain-001`; literal
raw consumer at `NativeStartRaw-002`. Frozen target is `NativeStartTarget-001`.
`AuditNativeStart` enumerates every declaration by owned module, including any
private/generated declarations, checks transitive axioms against only propext,
Classical.choice, Quot.sound, and rejects owned axiom/unsafe/partial/implementedBy.

## Retained failed attempts

- StartProbe-001: missing existing DifferentialNormalComplement object search path.
- StartProbe-002: missing existing OrdinaryEndpointSource object search path.
- StartProbe-003: two exploratory unknown API names, replaced with actual APIs.
- StartProbe-004: exploratory check of a nonexistent namespace field; `.range` is
  the inherited linear-map projection and works in the proofs.
- NativeStartCore-001: line break immediately after field-notation dot; corrected.
- NativeStartRaw-001: scoped unitInterval notation conflicted with named I argument;
  removed unnecessary scope opening, preserving all mathematical types.

All snapshots and receipts are retained. Probe source is in `probes/`; it is not
an exported proof module. No mathematical target was weakened in response to a
failed proof attempt. No index mutation or commit was performed by this author.
