# Actual fixed-axis transitions of the original endpoint and whole piping tube

Author `/root/native_pairs_gate`. Task `CX-ACTUAL-NATIVE-WHITNEY-PIPING-TRANSITION-BLOCKS-20261107`. Exact raw and both inline literals frozen at author `f10d72865e4fe8b5b6522b03ad96e3b0ab71e392` and integration `90b9dc9e82299f7cbc3d2680412ffbd3c362fbd2`.

The fixed real continuous linear coordinate order is `(u,(t,v)) ↦ (t,[u.re,u.im,v])` with its exact inverse. The original theorem `nativeWhitneyPipingTransitionBlocksTarget_holds` constructs the actual transition `T⁻¹ ∘ E ∘ order⁻¹` from the supplied original whole tube and either exact endpoint chart on the same β and γ. It retains the full composition source and both literal forward and inverse formulas. The whole tube's actual axis germ and the endpoint chart's literal axis supply a genuine open overlap rectangle. The transition fixes the original axis throughout that rectangle.

The generic proof `nativePipingAxisBlocksTarget_holds` differentiates the fixed open axis to obtain first column `(1,0)`. It projects the actual native derivative into transverse blocks `a(t), B(t)`, proves smooth coefficient dependence and joint evaluation, and proves B(t) is a real continuous linear equivalence by using invertibility of the original native derivative. The native derivative is exactly `(s,w) ↦ (s+a(t)w,B(t)w)` at every time in the retained interval.

These results supply the endpoint transitions for later gluing. A compatible frame path, a global chart matching both ends, and the actual piping replacement remain separate.

Target002, Literal001, Core002 and Audit001 passed with zero warnings. The source-bound gate checked 30 owned declarations, 10 actual suppliers, both exact targets and literals, and a closure of 34572 declarations. It found only `propext`, `Classical.choice` and `Quot.sound`. The transitive environment loader diagnostic and the first Core coercion diagnostic are preserved with their original snapshots. No guard was hit. Verification SHA-256 `92d68e9662f40c6271cd074e0042534cb46112375151309bed222fc499b07ecb`.
