# STATUS — native flow-uniqueness supplier: PENDING (no gate PASS claimed)

This is a self-initiated small supplier. It does not depend on, and is not depended on by, the assigned
`native_equal_index_stage`.

- **Source.** `NativeFlowUniqueness.lean`, sha256 `e6d47b302a5e541e167100ba9f32a31489296fe04a78ed71404cb96cb1cbd673`. It holds:
  - `flow_eq_of_V_eq_on_invariant`;
  - `flow_eq_of_V_eq`;
  - `flow_unique`;
  - `leftSphere_eq_of_same` / `rightSphere_eq_of_same`;
  - `flow_eq_on_ends_of_V_eq'`.
- **Main build.** Official Lean 4.35.0 in the native environment, exit 0 with no messages
  (`build/compile-NativeFlowUniqueness.txt`, 2026-10-21 14:25 +08).
- **Strict gate: NOT PASSED, NOT RUN TO COMPLETION.** Every attempt below is NON-EVIDENCE.
  1. Attempt 1 (with `pp.deepTerms`): SIGKILLed under machine memory pressure (exit 137).
  2. Attempt 2 (without `pp.deepTerms`): stopped by the author at about 49.5 GB RSS.
  3. Attempts 3 and 4: SIGTERMed by ROOT resource recovery at 59–67 GB RSS (root notice; not a mathematical
     failure).
  - Bounded probes show that the cost is importing the native stack, not the gate's checks: a bare
    `import NativeTwistedSpheres` alone reached about 45 GB RSS in 45 s.
- **Controls.** `ForwardOnly`: its only run was killed (exit 137). `NonInvariant`: stopped by the author at about
  43 GB RSS. Both are non-evidence and are not re-run.
- **Per root.** Do not repeat the gate or controls unchanged; keep this candidate pending.
