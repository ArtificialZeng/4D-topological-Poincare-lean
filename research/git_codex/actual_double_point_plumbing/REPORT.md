# Actual original two-branch local plumbing

The exact frozen `actualDoublePointPlumbingTarget` is proved by
`Poincare4D.ActualDoublePointPlumbing.actualDoublePointPlumbingTarget_holds`.
The raw premises are the SAME globally smooth original maps `f,g : ℂ → X`,
the original points `x,y,q` and equalities `f x=q`, `g y=q`, actual native
interiority of q and surjectivity of the equality-transported original native
difference derivative. There is no input chart, product identification,
normal frame, complement or desired local plumbing map.

The proof internally calls the sealed C3 `doublePointTarget_holds`, retaining
its simultaneous chart C and literal original translations. The actual maps
are definitions, not existentially specified images:

- `H0 C z = C.chart.symm z`;
- `H1 C z = C.chart.symm (z.2,z.1)`.

The output `LocalPlumbing f g x y q` supplies a positive radius strictly below
C.radius. Openness at C(q)=0 supplies an actual target ball; the radius is
min(C.radius/2, ε/2). The entire CLOSED complex polydisk is compact and lies
inside C.chart.target. Both maps are smooth on the open polydisk, and their
restrictions to BOTH the closed and open polydisks are genuine IsEmbedding
maps. The native manifold derivative at every open-polydisk point is bijective
(real rank four), proved from the actual partial diffeomorphism derivative.
The original parametrizations hold on the entire CLOSED source balls:
`H0 C (u,0)=f(x+u)` and `H1 C (v,0)=g(y+v)`. Both centers equal the original q.
The exact plumbing interchange `H0 C z=H1 C (z.2,z.1)` holds throughout the
closed polydisk (in fact it is definitionally valid globally).

Both native vertical quotient bases are mandatory outputs in the frozen
record and are proved. `original_axis_derivative` differentiates the exact
original branch coordinate equation. `originalFrameDerivative` is the actual
inverse chart derivative with the fixed real normal plane first; its tangent
part is proved equal to the original branch derivative. Existing
`normalQuotientBasis` algebra then gives `originalQuotientBasis` in the literal
native quotient `TangentSpace JFour (f(x+u)) / range(mfderiv f (x+u))`, and
likewise for g. `originalQuotientBasis_apply` identifies each basis vector
with the class of the derivative of H0, respectively H1, applied to the fixed
vertical column, transported only along the proved actual basepoint equality.
For the second branch `swappedChart` is the SAME chart with its two complex
coordinates interchanged; no new normal-form hypothesis is inserted.

The exact expanded raw consumer is `exact_original_raw_consumer`. Its entire
statement is checked equal to the frozen raw target after whitespace removal.
`plumbing_of_actual_self_pair` accepts a selected actual self-pair of the SAME
native self-transverse immersion and supplies the local plumbing. C4 can apply
this directly at its actual finite double-point packet. Global immersed normal
thickening and global chart compatibility remain C4 consumers.

The target's first failed elaboration and every proof attempt are preserved.
Target002 fixes only an opened existing namespace and passes before the first
proof attempt. The full target, including both quotient bases, is unchanged
throughout the proof. The five failed implementation attempts are explained
in `evidence/attempt-notes.md` and retain exact snapshots/logs/receipts.

Official Lean 4.35.0 actually compiled all five owned mathematical modules and
the audit. `AuditDoublePointPlumbing-001` exits zero: ALL70 = Target42 +
Geometry12 + NormalQuotients12 + Main2 + Consumer2. The gate scans with
exporting disabled, so private and generated declarations are included:
11 generated/internal and zero private declarations occur. Every owned
declaration's transitive axiom closure is contained in propext,
Classical.choice, Quot.sound; owned axiom, unsafe, partial and implementedBy
entries are rejected. All six accepted logs contain zero warnings.
`VERIFICATION.json` binds current sources, immutable attempt snapshots, logs,
objects, exact environment, official compiler and wrapper, import chronology,
frozen-target chronology and the expanded consumer.

Seven named supplier sources and actual first-resolved objects are pinned in
`SOURCE_PINS.json`. Five existing source/object receipts and the sealed C3
gates/manifests are rechecked. The two historical quotient-algebra suppliers
have separately pinned current source/object hashes; no new original
source/object build certificate is invented for them. Their actually consumed
proof closure is covered by the new std3 audit. No dependency was rebuilt and
no routine full-library census was performed.

Scope limits: the chart and its chosen quotient bases do not determine the
original signed orientation comparison. No signed plumbing convention, zero
Whitney framing, prescribed boundary-frame correction, global original
kinky-handle identification or global immersed normal thickening is proved.
This local selected-two-branch theorem does not exclude an additional sheet;
actual no-hidden-sheet neighborhoods require the separate finite isolated
packet. Embedded Whitney disks, Whitney moves, Casson towers, DET and the full
original Freedman/Poincare theorem remain open. All writes are confined to this
new exclusive directory; no Git operations, new models/agents, foreign edits
or account changes were used.
