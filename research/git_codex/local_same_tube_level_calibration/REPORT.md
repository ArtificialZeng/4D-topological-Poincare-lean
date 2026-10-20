# Local SAME-tube level calibration

Status **AUTHOR_COMPILED_ALL7_STD3**. The FULL requested local SAME-tube
retiming producer is proved and actually compiled. Independent semantic
acceptance is separate.

Terminal:
`Poincare4D.LocalSameTubeLevelCalibration.exists_local_same_tube_level_calibration`.
Its complete elaborated telescope is in `build/Audit-001.log`.

The inputs are the ORIGINAL Euclidean4 smooth T2 manifold M, a prescribed
ACTUAL `T : RegularArcTube D p q`, smooth f:M→R, t0∈Icc01, and the ordinary
nonzero scalar crossing derivative of `t ↦ f(T.center t)` at t0. There is
no retiming, inverse, level chart, normal frame, block-invertibility or
source-rectangle certificate input.

The output is a genuine C∞ PartialDiffeomorph Psi from the ORIGINAL ArcModel
to itself, with (t0,0) in its actual open source. For EVERY z in that source:

```
Psi z ∈ T.chart.source
(Psi z).2 = z.2
f(T.chart(Psi z)) = f(T.center z.1)
```

The theorem also internally produces epsilon>0 and r>0 such that EVERY
|t-t0|<epsilon, norm(v)≤r belongs to Psi.source, and throughout that entire
time interval `Psi(t,0)=(t,0)`. Thus Psi.trans T.chart is an actual locally
level-calibrated piece of the SAME old tube, with the original normal v
labels and SAME core axis. No new tube, curve or framing is selected.

## Real block derivative and actual inverse construction

Set F(z)=f(T.chart z), used C∞ only on the TRUE open old T.chart.source.
The old positive-radius closed-source field supplies (t0,0) in that source.
The actual derivative chain rule along t↦(t,0), together with the exact old
T.axis law, proves dF(t0,0)(1,0) equals the stated real derivative of
f(T.center t). Hence this true first block coefficient is nonzero.

For Q(z)=(F(z),z.normal), its actual derivative is the continuous linear map
B=(dF,snd). If B(s,v)=0 then its second component gives v=0; the first then
gives s*dF(1,0)=0, so s=0. This proves zero kernel and injectivity. Equality
of the ACTUAL finite dimensions proves surjectivity. LinearEquiv.ofBijective
and its real continuous-linear equivalence supply the derivative equivalence
for the existing genuine smooth IFT. No invertibility is assumed. That IFT
produces a true G with source contained in old T.chart.source, smooth inverse
on its real open target, and actual forward G(z)=(F(z),z.normal).

The scalar smooth IFT applied to h(t)=f(T.center t) produces an actual local
inverse of h. Its product with identity on the ORIGINAL Fin3→R normal space
produces H(z)=(h(z.time),z.normal). Both directions are genuinely smooth on
their actual open source/target. The normed-to-ArcModel adapter leaves all
maps and domains unchanged and proves both manifold smoothness directions.

Set Psi=H.trans G.symm. The exact G right-inverse law gives G(Psi z)=H z
on the genuine composition source. Taking its true normal and height
projections proves all three source-wide laws, including actual image
containment in old T.chart.source. For axis points, old T.axis gives
H(t,0)=G(t,0), and G's actual left inverse forces Psi(t,0)=(t,0).

At (t0,0), both local inverse sources and the composition source really
contain the point. The open set Psi.source∩G.source therefore contains an
actual metric ball of positive radius delta. Choosing epsilon=r=delta/2
puts the whole requested time-open/normal-CLOSED rectangle inside this set
by the true product max-distance formula. This also supplies the required
axis source condition. Neither a desired rectangle nor its openness is input.
No partial old tube function is claimed globally smooth.

## Exact official compilation and audit

| Module | Successful actual receipt | All-owned declarations |
|---|---|---:|
| HeightNormalBlockInverse | HeightNormalBlockInverse-002 | 6 |
| LocalSameTubeLevelCalibration | LocalSameTubeLevelCalibration-004 | 1 |
| single all-owned audit | Audit-001 | **7 total** |

All final receipts are official Lean4.35 exit0 with stable source. The block
module log is empty. The actual main log contains only an unused ambient
IsManifold/T2 section-variable warning and is not advertised as empty; its
terminal retains the exact requested original ambient telescope. Earlier
truthful receipts record an existing-object namespace-order repair and
three dependent-model/scalar-chain/projection elaboration corrections. No
mathematical premise was added and no old object was rebuilt to fix them.

The SINGLE audit enumerates ALL owned declarations, including generated
adapter proof constants, checks their complete transitive axioms, and
rejects owned axioms, unsafe/partial constants and implementedBy. ALL7 use
only propext, Classical.choice and Quot.sound. Separate block-IFT and full
terminal axiom prints report the standard three. These counts are audit
coverage, not a claim of seven independent new mathematical theorems.
No optional probe or post-audit mathematical recompilation was performed.

COMPILATION_BINDINGS verifies final source/environment/log/object hashes
against actual successful receipts and first direct-import object resolution.
It also verifies current existing whole-tube and actual-record source,
environment, log and object hashes against their frozen successful receipts.
Readonly source and first-object provenance of the existing scalar IFT is
recorded without claiming a new dependency build. PROVENANCE retains prior
supplier/reference attribution. READY_FOR_COMMIT contains the complete
primary receipt, repo-relative source_files and all exact evidence bindings.

## Consumer and limits

This closes the local neat fixed-level retiming obligation with SAME old
normal coordinate labels. It supports original tube-foot compatibility.
Global endpoint stitching, simultaneous disjoint foot patches, canonical
closed-box smooth structure, relative handle construction/exchange,
Whitney framing/DET, cancellation, product and original Poincare completion
remain separate. Old straightening16, old whole tube and every readonly
reference/other-writer source are unchanged. Only this exclusive scope was
written, with no Git/index/Engine action or old dependency rebuild.
