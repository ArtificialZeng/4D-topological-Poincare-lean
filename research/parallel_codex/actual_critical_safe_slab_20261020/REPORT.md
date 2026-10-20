# Actual SAME-q safe critical slab and matching field

Author-compiled checkpoint: five mathematical modules and Audit on official Lean 4.35.0, zero warnings. All 48 owned declarations, including generated helpers, pass the standard-three-axiom audit and owned axiom/unsafe/partial/implementedBy rejection. Final source hashes and stable receipts are in verification.json. No prior reference was rebuilt.

## Constructed geometry and exact energies

For the SAME original index-two MorseChart Dq at height c, write h=handleHeight Dq=r². This scope defines

```
r1 = sqrt(2h+rho²/2),
rb = barrierRadius Dq rho = sqrt(2h+rho²),
r2 = sqrt(2h+3rho²/2),
criticalSlab Dq = g⁻¹' Icc (c-h) (c+h/2),
openChartBall Dq rb = Dq.χ '' {y | morseNorm 5 y<rb},
safeSlab Dq rho = criticalSlab Dq \ openChartBall Dq rb,
matchingAnnulus Dq rho =
  (Dq.χ '' {y | r1≤morseNorm 5 y ∧ morseNorm 5 y≤r2}) ∩ criticalSlab Dq.
```

For 0<rho<r, `shellRadii_order` proves positive r1/r2, 2h<r1², r1<rb<r2<chartComplementRadius Dq=2r. In particular sqrt(2h)<r1. The same actual Dq.R and Dq.smoothRadius bounds are proved, not assumed. `slab_upper_eq_original_beltEnergy` explicitly identifies c+h/2 with the ORIGINAL outgoing c+r²/2; the incoming energy is the unchanged c-h.

The original compact-sublevel data prove `criticalSlab_compact`. The actual open chart ball is proved open using original source-radius containment. Removing it gives `safeSlab_compact` and `safeSlab_closed`. The original chart image of the closed model annulus is compact by its original continuity on its actual source; intersecting with the original closed height slab gives `matchingAnnulus_compact` and `matchingAnnulus_closed`.

`matchingAnnulus_subset_actualShell Dq h_rho h_rho_r` is a real geometry proof. On the actual normal-form region, the original energy bounds imply

```
-2h ≤ ||v||²-||u||² ≤ h.
```

The closed annulus gives total Morse radius²>2h. Setting either u=0 or v=0 contradicts these actual inequalities, so both split components are nonzero and the SAME actual shell definition is satisfied. No shell membership, desired field or crossing certificate is an input.

## Critical points: exact retained premise and proved distinct-value route

`NativeSlabSingleton Dq` is precisely

```
∀x∈criticalSlab Dq, IsCriticalPointAt nativeModel g x → x=Dq.χ 0.
```

`safeSlab_native_noncritical Dq hOnly` proves no native critical point lies in safeSlab: the unique candidate is inside the actual open rb-ball since rb>0. No native regular band through q is asserted.

The existing original punctured-gap source `ActualIsolatedCriticalValueGap.exists_original_native_punctured_gap` excludes critical VALUES t≠c near c. It alone does not separate several critical points at the same value c. This scope therefore does not claim unconditional point isolation from that API.

The independently existing `OriginalSmoothBufferTransport.exists_original_distinct_framed_realization` in research/git_codex/actual_original_smooth_buffer_transport/OriginalDistinctFramedRealization.lean supplies a REBUILT/refined original realization R with `Set.InjOn R.function {x | IsCriticalPointAt nativeModel R.function x}`, together with its own families/frames/transports. Its q chart must come from that SAME rebuilt realization, never be transferred from the previous function.

The new compiled corollary

```
nativeSlabSingleton_of_puncturedGap_injective Dq
  (hwindow : h<delta)
  (hgap : ∀t, |t-c|<delta → t≠c → ∀x,g x=t → ¬IsCriticalPointAt nativeModel g x)
  (hinj : Set.InjOn g {x | IsCriticalPointAt nativeModel g x})
  (hcenter : IsCriticalPointAt nativeModel g (Dq.χ 0)) :
  NativeSlabSingleton Dq
```

uses exactly that same-function injectivity and real gap. The literal slab fits inside |t-c|<delta because its actual lower reach is h and upper reach h/2. Noncentral critical values are impossible by hgap; central critical points equal the actual center by hinj. The bound h<delta remains explicit until supplied for the particular SAME original chart.

## Actual original family field consumer

`joint_chart_zero_eq F q hq` proves `(indexTwoChart (F.interior.D q) hq).χ 0=q.val` from the original family center and actual reindexing. No center-identification certificate is a final premise.

`exists_joint_safe_slab_field D0 F q hq h_rho h_rho_r hOnly hB hT` outputs

```
Nonempty (ActualRadialExteriorField Dq (safeSlab Dq rho) (matchingAnnulus Dq rho))
```

for Dq=`indexTwoChart (F.interior.D q) hq`. The actual K/A compactness, closedness, A subset actualShell, native noncriticality, chart center and shell native interior are all internally proved. The final hOnly is the honest pointwise singleton condition in the literal slab with center q.val. hB/hT retain BOTH original physical functions noncritical on the ENTIRE closed slab. Original smooth P and T2 P remain explicit for this global field constructor.

This consumes the existing compiled root `exists_joint_radial_exterior_field`, rather than introducing a desired field as an input. The output is a true globally smooth native field with compact support, dg=1 on safeSlab, both physical-end tangencies, exact SAME-Dq radial matching on matchingAnnulus∩safeSlab, and derivative of the original inverse-chart Morse-radius² equal to zero there.

`exists_joint_safe_slab_field_of_injective_punctured_gap` is the compiled terminal alternative that internally replaces hOnly using the SAME-function hinj, actual hgap and retained hwindow. The original q criticality is supplied from q.property.2 and its actual chart center is proved internally. Whole-window physical-end regularity remains explicit.

## Whole original incoming moved belt and actual barrier trace

`exists_actual_next_belt_safe_slab D2 h2 Dq hq B h_epsilon` composes the earlier actual Sard/tube-clearance/barrier producer. It produces a genuinely small original p-belt displacement a', compact AMBIENT range of the whole moved belt, and a produced 0<rho<r for which

```
range (fun u => (movedBeltAtNext D2 h2 Dq hq B a' u).val) ⊆ safeSlab Dq rho.
```

Every moved point has the exact original incoming energy c-h. The earlier proved whole-belt avoidance of the original CLOSED rb chart ball implies avoidance of the OPEN ball. Only the incoming-level trace of the chart ball was reconstructed in the actual attaching tube; no full five-dimensional ball is asserted to lie in a four-dimensional tube.

Finally `barrierSphereTrace Dq rho` is the SAME original chart rb sphere intersected with the SAME literal closed height slab. `barrierSphereTrace_subset_matching_safe` proves it lies in matchingAnnulus∩safeSlab. Strict radii bounds give annulus membership. Original chart injectivity rules out another inverse coordinate of smaller norm, proving open-ball exclusion at the boundary.

Thus `actualField_radial_on_barrier` and `actualField_radius_rate_on_barrier` expose exact radial matching and actual original radius² derivative zero on that genuine barrier for every constructed field. These are geometry/rate facts, not trajectory-safety assumptions.

## Remaining boundary

The parent owns the actual complete native flow and ODE no-entry/protected crossing work. This scope has not proved that a trajectory stays out of the ball, that a whole belt reaches the outgoing level, or that a crossing agrees with the full original handle attachment. Whole-window end regularity and either true point singleton isolation or the explicit same-function distinct-value/gap/window route remain real premises.

No original chart, g, energy, normal coordinates or physical end was replaced. No Whitney/DET/cancellation/product/Poincare conclusion is claimed.

Dependency-interface refresh: the global field now additionally supplies parallelism and original radius-rate zero on WHOLE A. All five safe-slab math sources remain byte-for-byte unchanged from the frozen checkpoint; their necessary dependency rebuild and Audit-002 pass48/48, official435 exit0, zero warnings. The new dependency hash and refreshed receipts are in verification.json. No no-entry claim is added.
