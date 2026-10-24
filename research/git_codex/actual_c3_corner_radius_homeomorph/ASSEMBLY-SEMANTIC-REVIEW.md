# C3 original-disk radius-chart assembly — independent semantic review

**Verdict: PASS WITH EXPLICIT LOCAL SCOPE.** No concrete missing premise, success assumption, source replacement or cycle was found in the new assembly inspected below. This does not accept the full Poincaré theorem, a global immersed surface, or the remaining Whitney/DET inputs.

Review time: 2026-10-24T15:32:25.688092+00:00. Reviewer: delegated Codex proof engineer on agent/codex-3. This is a model semantic review, not human-expert certification. No mathematical source was modified and no library was recompiled.

**Independence boundary.** The reviewer is independent of the root source-chart/native assembly and Claude's native radius readout. The reviewer authored the radius homeomorphism supplier `c604f0647`; this report is NOT a second independent review of that supplier's proof.

## Precisely reviewed result

Namespace `Poincare4D.ActualC3CornerSourceChart`:

- `sourceChartTarget_holds : sourceChartTarget` in SourceChartMain.
- `cornerNativeTarget_holds : cornerNativeTarget` in CornerNativeCore.
- Literal `cornerNative_exact_consumer` in CornerNativeMain.

Root worktree `/Users/zeng/Lean4D-worktrees/codex-desk`, new scope `research/git_codex/actual_c3_corner_source_chart`. At inspection the Git HEAD was `fe95b2a77`; native proof files were current author WIP. The source hashes below identify the exact reviewed bytes, independent of the later author commit.

| File | SHA256 |
|---|---|
| `AuditCornerSource.lean` | `81ebd155e2b15a79f1a98e2b85c5c101b130a74ea48b411085836d2608b9491e` |
| `CornerNativeCore.lean` | `1e6846566de65c525a7038f0510cd59b33f420be3a05d73b6df64f7413e4e7b5` |
| `CornerNativeMain.lean` | `6adfa741f0e779c53e0dd6bea7fd9ca52b6f043edc7a007b5a1c622eb8f90bc4` |
| `CornerNativeTarget.lean` | `347415d93eb3c4313c7975a0b4814d4705393d52dc6f944ed9697b5f56d6ca60` |
| `SourceChartCore.lean` | `3771dee9fdf2b7788eb5d1651390966ba873c7f6311f882026b7c386e5827666` |
| `SourceChartMain.lean` | `c822c61f5ebb20e2f0995a5fbffafc9c05a82033c4d022be9e0a5c878b7d8c89` |
| `SourceChartTarget.lean` | `ca16dc2023e1649826b50321b4d8c3ad769eb8b000709e347f9ccb6de4b621d2` |

## Interface findings

| Question | Finding | Evidence and limitation |
|---|---|---|
| Genuine original glued disk? | PASS | `OriginalExpandedDisk T w` is the actual complex closed disk of radius `(1+t₁)*outerRadius`. `originalDiskGluing` uses the original child disk unchanged and sends the original cylinder `(t,z)` to `(1+t) • z`. Its continuous surjection is a quotient; same-map agreement on both representatives of the time-zero seam is already proved. The assembly imports this source rather than introducing a new image/model disk. |
| Same original map? | PASS | The output continuous `f` satisfies `∀ z, f (originalDiskGluing T w z)=truncC3Map T w z` on the WHOLE original source. Surjectivity fixes f uniquely. The readout uses that equality, not merely equality of image sets. |
| Genuine open chart after quotient? | PASS | `corner_singleton_fibers` quantifies over ALL original source representatives a. Positive t rules out every child-disk representative via `diskGluing_cross`; cylinder injectivity handles the other branch. `quotient_chart_of_singleton_fibers` proves saturation `q⁻¹(q(χ(V)))=χ(V)` before obtaining openness. It does not incorrectly infer quotient openness from injectivity restricted to χ. |
| Original corner really included? | PASS | Chart source is the exact radiusTarget. Its center `(7/64,7/64)` has inverse `(t,r)=(1/8,1/8)`. `nativeCornerDomain = radiusTarget ∩ radiusInverse⁻¹(readoutRect)` is open and contains that center. Since this center is interior, the result covers both sides of a=b (equivalently r=1/8), not just one half or a singleton. |
| Readout through original ambient atlas? | PASS | Claude's `nativeRadiusReadoutTarget_holds` uses ONE parent left-port member of the original `ieFamily` and ONE translation `(center a,0)`, independent of (t,r). `diskChart_diskPoint`, original CornerFormula and `track_mem` supply the readout/off-spine condition; actual port bounds hold on the explicit narrowed rectangle. Root preserves these same T,w,i,c when substituting radiusInverse. |
| Injective derivative actually produced? | PASS | The inverse-radius identity turns the original physical map into `normalColumns ... y+c`. Its derivative is the two real columns in separate complex factors; Circle coefficients are nonzero, proved via `angular_normal_kernel`. The derivative of native `lChartDiffeo` is injective because its inverse supplies a left inverse. Chain rule and an actual neighborhood equality transfer both differentiability and injectivity to `f ∘ ψ`. Neither rank nor desired immersion is an input. |
| Literal target and circularity? | PASS in inspected chain | Native Target imports already proved suppliers; Core only uses SourceChartMain, radius and native readout suppliers, not its own target proof. Earlier disk/gluing/native derivative and Claude formula/readout do not import the new assembly. The literal Main conclusion matches Target fields, including sign and all geometric equalities. |
| Global smooth source atlas / whole immersion? | MISSING, correctly outside target | ψ is a topological source chart; no smooth compatibility with existing source charts is asserted. The terminal formally supplies MDifferentiableAt and injective mfderiv at each y in O. The affine map is C∞ and the native chart is smooth, but this terminal is not itself a full ContMDiff/global immersion theorem. |
| Negative sign / seam / every point? | MISSING, correctly outside target | Positive plumbing sign only. Time is strictly between 0 and 1/4, so time-zero seam and the outer terminal boundary are excluded. Child interior germs and other local charts remain separate suppliers. No whole-disk coverage or compatible global atlas is constructed. |
| Whitney, framing, DET, cancellation? | NOT CLAIMED | Nothing here produces prescribed framing, separated locally flat embedded Whitney disks, infinite Casson standardness, or the same-W product. |

## Source-level checks beyond the new files

Read the exact definitions/proofs of `originalDiskGluing`, `diskGluing_cross`, `diskGluing_inr_injective`, `diskGluing_quotient`, `originalMap_agrees_on_gluing`, `originalDiskSourceTarget_holds`, and `quotient_chart_of_singleton_fibers` in root's original C3 assembly scope. Read the imported local time/halfTime helpers and open-embedding route in Claude's C3LocalChart. Read Claude's RadiusReadoutTarget and RadiusReadout, including explicit chart index, fixed translation, normal-radius bounds and original track equality. Read `normalColumns`, `angular_normal_kernel`, and `chart_derivative_injective` in ThirdCoreNativeCoordinates/ThirdCoreNativeTransverse. No whole historical transitive source census was attempted.

Claude readout proof `2c259e34e` / handoff `e11ac3b48`. Radius source-coordinate proof `c604f0647` / handoff `e4edc2f61` (reviewer-authored).

## Existing author validation observed, not rerun

`SourceChartMain-004`, `CornerNativeCore-002`, `CornerNativeMain-001`, `AuditCornerSource-001` were read: exit 0, zero warnings, current source and snapshot hashes match; log/object digests match their receipts. Audit log records all 58 owned declarations, private 0/generated 20, producer closure 83,414, standard propext/Classical.choice/Quot.sound and actual use of original gluing/map/radius/readout suppliers. This review did not rerun Lean or substitute its semantic judgment for the kernel gate.

**Disposition:** root may record this precise positive-sign local source-reparameterized differentiability/rank assembly as independently semantically reviewed, preserving the above scope. The next global regularity/atlas coverage task remains open; this report cannot close it by implication.
