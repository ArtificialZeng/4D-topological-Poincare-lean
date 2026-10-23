# Bounded review: actual topological collar extension

Status: **PASS**, bounded independent semantic review.

Proof commit: `bae14180262ca3533b28e8d1b488c82e01a8665f`. Author handoff: `d6d68b86e7d8577ccb351f99a7d82cff9f875482`. All inspected mathematical sources and final receipts match the proof commit byte-for-byte. Six final modules exited zero with zero warnings; ALL16/private0/generated6 and both exact raw/std3/safety gates passed.

## Exact accepted statement boundary

The generic theorem extends a GIVEN genuine level isotopy Ψ : ℝ → X ≃ₜ X through a GIVEN genuine open product collar F into the SAME ambient W. It requires identity at zero, joint continuity of both directions, and one compact K fixing every Ψ t outside K. It constructs the entire ambient homeomorphism family, not only each endpoint map. No differentiability of Ψ or of the generic X/W is assumed.

The actual consumer uses the original SmoothTransportFamily B on the original CappedCylinder W and exactly its flowCollar. The existing smooth P/g/band/B hypotheses remain explicit for constructing that collar; only differentiability of the supplied level isotopy is removed. The compact K being disjoint from BOTH actual physical ends is also explicit, not proved for an arbitrary K.

## Interface checks

| Interface | Result | Source evidence |
|---|---|---|
| Actual product family and inverse | PASS | TopologicalCollarCore productFamily: (h,x) ↦ (h, Ψ(tχ(h))x), inverse uses the very same parameter and Ψ inverse; both joint maps proved continuous. |
| Compact support in original W | PASS | Core lines59–72: closed subinterval is genuinely contained in the open interval, compact product with K; lines90–94: actual continuous F image is compact and lies in O. No global properness or compactness of O assumed. |
| Identity off carrier | PASS | Core lines73–80 derive D fixed off compact product from cutoff=0 or x outside K; lines95–102 derive hRfix by the actual F inverse. |
| Ambient construction and seam continuity | PASS | Core lines103–104 uses existing OpenSubsetHomeomorph.exists_identityExtension. Direct supplier inspected: literal identity outside O, both joint maps pasted on open O and closed-carrier complement; inverse-fixed law derived from homeomorphism injectivity. No success-extension input. |
| Whole-collar formulas | PASS | Core lines111–123 plus final tuple give both directions on ALL original F points, not only the zero level or K. Plateau=1 gives original Ψ action. |
| SAME W and SAME B | PASS | ActualFlowCollarCore lines19–25 define O and F from the original parameters without selecting a replacement W, B, collar or chart. Last formula is definitionally original B.dynamics.flow. |
| Global original height | PASS | Actual core lines28–44: exact original flowCollar_height on O, and identity off support outside O. Forward and inverse separately proved. |
| Both physical ends | PASS | Actual core lines45–58: K avoids bottom/top; B.dynamics.ends gives iff for each real flow time, hence the literal support avoids both; ambient extension fixes them pointwise in both directions. |
| Middle-level exact matching | PASS | Actual core lines59–73: cutoff plateau at s and actual B.flow zero time give forward/inverse Ψ equality on every original FullLevel point. |
| No extra theorem hypotheses | PASS | Both frozen Target/Core/raw expressions match the proof commit; the all-owned audit checks elaborated producer=frozen target=literal raw and standard-three axioms for every owned declaration. |

## Explicit non-conclusions

1. This is NOT a theorem producing an isotopy from an arbitrary single compactly supported homeomorphism ψ. The full isotopy and both joint continuity laws are inputs.
2. It does NOT turn the existing weak continuous disk replacement into an embedded Whitney disk or ambient Whitney isotopy. Such a genuine level isotopy is a separate geometric producer.
3. It does NOT produce the original smooth flow family B or smoothing hypothesis; those existing actual-flow assumptions are unchanged.
4. It does NOT infer N5, marked 2/3 handle cancellation or the same-W product structure from this extension alone.
5. Generic protected sets are fixed only when disjoint from the explicitly constructed compact carrier. Actual physical ends are covered by the additional K-away-ends hypothesis and flow-end preservation.

No mathematical source was edited or recompiled. No supplier was rebuilt; no new model or UI task was launched. No concrete defect warranted another compile.
