# CX-COMPENSATED-RETAINED-SIDE — author ready

Two exact actual-image retention lemmas are proved in `CompensatedRetainedSide.lean`, under `Poincare4D.CompensatedRetainedSide`:

- `retained_iff_time_le_on_inward_foot`: strict anti-monotonicity of the calibrated axis height on the actual closed time window gives retention iff `t≤c`.
- `retained_iff_time_ge_on_inward_foot`: strict monotonicity on the same window gives retention iff `c≤t`.

The canonical `inwardFootAnchor c ε r hε.le hr` is internally typed as `(t=c,v=0,ν=0)` in the **unchanged** `ActualHeightCompensatedFoot.InwardFootBox`. Its normal factor remains `FootNormal := Fin 3 → ℝ` with its original sup norm; the independent inward factor is the entire `Icc 0 ε`.

Inputs are precisely: `0<ε`, `0≤r`, the actual map `E`, `Continuous E`, exact physical height readout `g(E q)=h(t)`, true local strict anti-/monotonicity, and retention of the actual canonical anchor. The physical target `X` has only `TopologicalSpace`: no compactness, Hausdorffness, local connectedness, or additional component certificate is assumed.

The reverse implications use a true preconnected product subbox, including the full closed `FootNormal` disk and the full inward interval. Its image under **the same E** is raw by the calibrated `h(t)` readout, contains the original retained anchor, and is therefore saturated by the anchor's actual original raw component. The forward implications use retained-subset-raw and strict order. No retention is inferred from a bare level equality or from the retimed 4D base.

Official Lean 4.35.0: final math receipt `CompensatedRetainedSide-003.json`, exit 0 with empty log. One final `Audit-001.json` checks **ALL11 owned declarations**, including private/generated declarations: standard three axioms only; no owned axiom, unsafe/partial declaration or `implementedBy`. Both terminal theorems have explicit transitive axiom and exact-signature prints. A separate read-only proof review found no substantive defect; it is not a milestone acceptance claim.

`SOURCE_BINDINGS.json` pins the current author-compiled `CompensatedFootParameters-003` source/object plus the existing `RetainedCollarHalfspace` dependency. Root will attach the actual producer's future commit SHA; no unmade commit is invented. All old objects were reused without rebuilding unchanged libraries.

`host-files.txt` is the exact root Git manifest. The original-R producer still must supply the actual compensated physical map/readout, retained anchor, and strict windows derived from the original derivative signs, then instantiate these lemmas. Native smoothness, the complete 5D trace and the original theorem are outside this checkpoint.
