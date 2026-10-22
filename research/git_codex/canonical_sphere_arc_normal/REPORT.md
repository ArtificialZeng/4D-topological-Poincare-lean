# Canonical native sphere-arc normal — proved

The exact frozen raw theorem `Poincare4D.CanonicalSphereArcNormal.canonicalSphereArcNormalTarget_holds` is proved and compiled with official Lean 4.35.0. Its input is the SAME map `γ : ℝ → DifferentialGeometry.Topology.CellBoundary 3`, globally smooth in the genuine canonical sphere atlas, with injective native derivative only for `t ∈ Icc 0 1`. It produces a native tangent field at the SAME `γ t`, a continuous genuine tangent-bundle total lift on all ℝ, the prescribed oriented ambient inclusion identity on all ℝ, and linear independence from the actual native velocity on the closed unit interval. A separate compiled theorem proves that this very total lift is globally C∞.

The target in `source/CanonicalSphereNormalTarget.lean:23` was compiled and frozen before proof work. Its source SHA256 remains `496d560473b3f2f64a7e48260c08d7197fb568a698422334495a0b306e573c2c`; `TARGET_FREEZE.json` records the source-bound target receipt and timestamp. The final audit compares the main theorem's actual elaborated type with the literal frozen target constant. The expanded consumer in `source/CanonicalSphereNormalConsumer.lean:12` restates every input and output, including the literal cross-product formula, and closes from the main theorem.

## Actual geometric construction

Let `x(t) = (γ t).val`, `v(t) = mfderiv Ireal IE3 (fun q => (γ q).val) t 1`, and

```
Y(t) = WithLp.toLp 2 (crossProduct (WithLp.ofLp x(t)) (WithLp.ofLp v(t))).
U(t,s) = (‖x(t) + s • Y(t)‖⁻¹) • (x(t) + s • Y(t)).
```

There is no second normalization of `Y`. The orientation is exactly outward radius CROSS actual ambient velocity, with the standard coordinate order `(x₁v₂ − x₂v₁, x₂v₀ − x₀v₂, x₀v₁ − x₁v₀)`.

1. `SphereCrossAlgebra.lean:13` identifies the real Euclidean inner product with the literal dot product. Its subsequent lemmas prove radius/cross and velocity/cross orthogonality, the cross-product squared-norm formula, polynomial smoothness, and independence of `[v, x × v]` when `‖x‖ = 1`, `x ⟂ v`, and `v ≠ 0`.
2. `CellSphereTangent.lean:28` and `:35` transport Mathlib's sphere inclusion range and injectivity through the supplier's true equality of sphere subsets and actual transported atlas. The range is precisely `(ℝ ∙ x)ᗮ`; it is not an arbitrary two-dimensional coordinate plane. Lines 57–80 prove the actual inclusion chain rule, tangency of ambient velocity, and its smoothness.
3. `SphereNormalVariation.lean:13` proves `x+sY ≠ 0` for ALL `t,s`, without a rank hypothesis: its inner product with the unit radius is 1. Lines 22–46 construct the literal norm-one sphere-valued variation, prove `U(t,0)=γt`, and prove its joint native smoothness. At line 54, the derivative of the inverse norm contributes zero at `s=0` because `x ⟂ Y`, so the actual ambient derivative is exactly `Y`.
4. `CanonicalSphereNormal.lean:25` defines the native normal by applying the actual derivative of `U` at `(t,0)` to `(0,1)`, then transporting its fibre by the proved equality `U(t,0)=γt`. The equality transport is explicit. Private lemmas at lines 10 and 16 prove total-space and inclusion compatibility by equality elimination.
5. `CanonicalSphereNormal.lean:30` obtains continuity by composing the actual native `tangentMap U` with the smooth model-space tangent lift `t ↦ ⟨(t,0),(0,1)⟩`; the fibre equality transports the entire total-space point. This does not identify a varying sphere tangent fibre globally with a continuous E2 coordinate field. The chain rule and computed normalization derivative give the exact inclusion formula at line 43.
6. Only `CanonicalSphereNormal.lean:83` uses the rank hypothesis. Injectivity of the original curve derivative and of the true sphere inclusion imply `v ≠ 0`; the ambient independent pair then gives native independence. The final assembly at line 105 uses this rank argument only for `t ∈ Icc 0 1`.
7. `CanonicalSphereNormalSmooth.lean:18` separately applies the smooth native tangent-map theorem to the SAME field and SAME base equality to prove global C∞ of its actual total lift. Neither smoothness nor the orientation identity needs rank outside the interval. The field may vanish at a stationary point outside the interval.

There is no successful normal lift, desired frame, local addition, coordinate-continuity certificate, or orientation-success hypothesis in the raw input. The normal is not selected by choosing an arbitrary basis. The construction does not require γ itself to be injective.

## Actual compiler and safety evidence

The accepted receipts are: CrossProduct-002, Target-002, SphereCrossAlgebra-002, CellSphereTangent-003, SphereNormalVariation-003, Main-002, Consumer-001, Smooth-001, and Audit-001, with their full module names in `VERIFICATION.json`. All nine runs exited 0 with zero warnings. Each accepted source, source snapshot, selected object, log, environment snapshot, and build-wrapper snapshot matches its recorded SHA256.

`build/AuditCanonicalSphereNormal-001.log` records **ALL77 / 8 mathematical modules**, including **9 private** and **18 other generated/internal declarations** (27 internal-detail declarations total). This includes all 32 declarations of the unchanged Mathlib CrossProduct module and all 45 declarations in the seven new mathematical modules. The audit uses `setExporting false`, visits declarations by actual module identity, checks every axiom closure is contained in `{propext, Classical.choice, Quot.sound}`, and rejects owned axioms, unsafe or partial declarations, and `implementedBy`. It also checks that each selected module contributes declarations and that the final theorem has the exact frozen raw type.

The selected inherited environment lacked a CrossProduct object. Only that exact, unchanged library source was compiled locally; the original header and license are retained. A local read-only namespace overlay makes the unchanged inherited Mathlib bank available beside it. No inherited source or object was modified; no bank was rebuilt or rehashed. `environment/prepare_overlay.py` can recreate these local links. Its local CrossProduct source, object, private/server sidecars, and receipt are pinned.

`SUPPLIER_PINS.json` records the actual selected canonical sphere supplier, its source and existing successful receipt, and selected relevant Mathlib source/object pairs. **Historical receipt limitation:** the supplier's `CanonicalCellSphere-004.json` binds its exact source and exit 0 but did not record an object hash at that historical build. The current selected supplier object is explicitly pinned here; this does not retroactively supply the missing historical hash. The new proof modules and their accepted receipts do have source-and-object binding. This is a provenance caveat, not a newly added mathematical assumption.

Eight failed compilation attempts and their source snapshots/logs remain in `build/`, together with the earlier passing variation attempt that had style warnings. They are not accepted results. The unsuccessful API probe contains no mathematical declarations and is not imported by any accepted module. Setup failures are preserved in `build/SETUP_FAILURE.txt`.

## Consumer and limits

Downstream may import `CanonicalSphereNormal` and use `Poincare4D.CanonicalSphereArcNormal.canonicalSphereArcNormalTarget_holds` immediately. The witness is explicitly `canonicalNativeNormal γ`; its exact inclusion identity and native independence are also exported individually. `CanonicalSphereNormalSmooth` provides the optional stronger native C∞ theorem. The separate lower Whitney consumer owns the native pushforward and quotient argument; this scope does not modify or duplicate them.

This proves the canonical sphere-arc primitive only. Comparison with prescribed original corner signs, full Whitney-circle compatibility, zero framing obstruction, a framed embedded Whitney disk, DET, and the full Freedman theorem are not asserted. This author proof is not an independent peer review or human certification of the full original Freedman semantics; those statuses remain NOT_REVIEWED.

No Git operation, additional model, foreign write, or modification of previously sealed scopes occurred.
