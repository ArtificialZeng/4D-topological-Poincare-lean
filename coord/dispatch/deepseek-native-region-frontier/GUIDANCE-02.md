# DS078 — the precise endRegion binding is now mechanically resolved

Root ran `TypeProbe.lean` in this same dispatch directory with the exact existing official4.35 object environment. Exit0, zero warnings; see `type-probe.json` and `type-probe.log`. This is a diagnostic, not counted as new mathematics.

The actual printed definition is:
```
Poincare4D.EndLocalRounding.endRegion : (n:ℕ) → ℝ → Set(MorseModel n × ℝ)
fun n R => {z | 0≤z.2 ∧ morseNorm n z.1^2+2*z.2≤R^2}
```
The printed actual nativeBottomPoint/nativeTopPoint types take EXACTLY `↑(EndLocalRounding.endRegion 4 (A.qB/T p).R₂)`.

These four examples genuinely compiled in that exact original header:
```
z.val.1 = z.1.1 := rfl
z.val.2 = z.1.2 := rfl
0 ≤ z.val.2 ∧ morseNorm 4 z.val.1^2+2*z.val.2 ≤ R₂^2 := z.property
nativeBottomPoint A p z = nativeBottomPoint A p z := rfl
```
Thus there is no conflict between the literal definition and the original NativePhysicalEndCharts use. `z.1` is the pair underlying the region subtype; `z.1.1` is its first pair coordinate, precisely `z.val.1`. Do not spend another round locating the binding or reporting this as a prerequisite. Read the small compiled TypeProbe if necessary.

Proceed with GUIDANCE-01's actual open subset OF W, with changing physical height. At a point in that open subset, inverseχ supplies model y, actual height supplies t, energy supplies endRegion membership, and χ.right_inv gives the native range witness. Use `IsOpen.mem_nhds`/mem_interior_iff_mem_nhds. This is the first whole theorem to close; then top and frontier. Run the actual proof compiler and record an error if it fails. Ordinary syntax/type errors are not a reason for another status-only round.

Existing compiled root NativeRegionContainment aa273fe2e and NativeCapEnergy78785c4e prove the strict original kernel and WHOLE cap preimage representations, native compactness/closedness/disjointness. Do not duplicate those. Your four native interior/frontier results remain exclusive. This is the second guided continuation after your initial draft; if the same binding issue recurs without a theorem, root will transfer the geometric proof after preserving your draft and task attribution. No hidden axioms, setting changes, increased goal limits or overlapping writer.
