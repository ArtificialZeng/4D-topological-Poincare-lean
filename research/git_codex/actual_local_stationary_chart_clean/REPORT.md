# Source-local native stationary chart cleaning

Task `CX-ACTUAL-LOCAL-STATIONARY-CHART-CLEAN`, integration contract `fcc7e71ee`.
Author Codex `/root/local_stationary_chart`; only the assigned scope is changed.

## Proved interface

`Poincare4D.ActualLocalNativeStationaryChartClean.localNativeStationaryChartCleanTarget_holds`
proves the frozen target. The completely expanded consumer is
`actual_local_native_clean_stationary_chart_from_fibers` in the same namespace.
The native codomain remains the original `X` with `JFour`; the source model
remains literally `IPlane.prod IPlane` on `FourSpace`.

Exactly three parts of the previous signature change:

1. The zero identity requires `(z,0) ∈ D₀.source`.
2. The sheet identity requires `((t : Plane),(v : Plane)*Complex.I) ∈ D₀.source`
   before the unchanged shared-axis equation and sheet conclusion.
3. The resulting zero identity requires `(z,0) ∈ D.source`.

Every other premise and conclusion is retained: the closed map `f` on its
entire original source, source chart `a`, shared open interval `J`, complete
original central fibers, one positive uniform epsilon, the exact representative
identity `(D : FourSpace → X) = D₀`, and the whole stationary range equivalence

```lean
∀ p ∈ D.source,
  D p ∈ Set.range f ↔
    Complex.normSq (UpperArc.radial p.1) = 1 ∧ p.2.re = 0
```

No neighborhood equivalence or successful cleaned chart is added as a premise.
`nativeGlobalStationaryCleanRecoveredTarget_holds` recovers the former global
target from this local theorem; its global zero formula follows from equality
of the representative maps and the former global zero hypothesis.

## Actual proof and source-domain checks

The proof reuses the generic `ActualNativeStationaryChartClean.targetWindow`
from fixed supplier `60cf09e52`. Its two restrictions retain both chart maps,
then the original closed-map neighborhood theorem removes every remote sheet.
The compact entire central arc supplies one uniform coordinate room.

The four former formula uses now prove their required actual membership:

- The central zero formula uses the original `hcentral₀`.
- The output zero formula projects `D.source` through both restrictions to
  `D₀.source`.
- In the forward range implication, membership of `x` in the cleaned source
  gives `stationaryLift (a x) ∈ D₁.source`, hence membership in `D₀.source`.
- In the reverse implication, `stationaryLift_read` identifies the lifted
  coordinate with the actual `p ∈ D.source`, hence it belongs to `D₀.source`.

Thus no extension identity outside the ambient chart domain is used. The
all-source fiber quantifier and closedness of `f` are essential unchanged inputs.

## Real consumer and remaining producer

The source-local zero identity is the form required by the existing
`ActualLocalNativeOpenBand.localNativeOpenBandTarget`, source `12243a63c`,
after the established radial coordinate conversion. That band consumer already
accepts zero identities only on its actual open source sets. Root can use this
chart-cleaning result when composing a genuine ambient chart with the adapted
Euclidean local map.

This helper still takes the actual `D₀` and its source-local zero/sheet equations
as explicit geometric inputs. It does not construct that `D₀` from the original
Poincaré data. The actual compatible source chart, full central fiber control,
and common extended arc must be supplied by their original producers. No global
ambient chart, globally smooth extension, or new original geometric hypothesis
is inferred. Full moving/stationary gluing still needs its actual corner germs.

This result is a local helper for the current formalization, not a completion
of embedded Whitney disks, DET, infinite Casson recognition, actual cancellation,
or the same-W product. The original theorem remains incomplete and unsubmitted.

## Verification and preserved attempts

The inherited official Lean 4.35.0 wrapper has owned source/object directories,
the unchanged 240-second / 5-GiB watchdog, and frozen existing dependency banks.
Target-001 compiled before Core was written, and its source hash was frozen.
Core-001 failed at one reversed equality rewrite; that exact failed source,
log and receipt are preserved. Core-002 corrects the rewrite and compiles.
Raw-001 checks the literal expanded interface. The final all-owned audit checks
Target/Main/raw definitional equality, exact recovery of the old global target,
all transitive axioms, and all owned generated/private declarations for unsafe,
partial, custom-axiom or implementedBy substitutions. See VERIFICATION.json
and source-bound receipts for the final gate result. No dependency rebuild or
independent semantic acceptance is claimed.

Final audit: ALL5, including 1 generated declaration and 0 private declarations;
standard three axioms only, safety PASS, exact local/raw and global-recovery
types PASS, zero final warnings. Author verification is complete; independent
semantic review remains separate.
