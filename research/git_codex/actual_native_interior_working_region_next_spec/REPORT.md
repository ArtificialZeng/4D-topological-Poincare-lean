# Actual native finite interior working region

**PROVED.** The original half-space-model four-manifold needs no global second-countability hypothesis and no false `JFour.Boundaryless` instance. The final original-data theorem constructs a genuine open working region, a smooth Riemannian metric there, and actual whole-source auxiliary disk and original-sphere lifts.

## Exact usable theorem

Import `OriginalNativeWorkingMain`, namespace `Poincare4D.NativeInteriorWorkingRegion`, theorem `originalNativeDiskWorkingTarget_holds`. Its byte-frozen raw target is `source/OriginalNativeWorkingTarget.lean` (Target003). Inputs retain the same original `ProtectedGenericDisk B`, normal product `T`, compact lens, actual round homeomorphism `h/hh`, and global round source map `α`. The input finite exception set and smoothness off it are the unchanged round-clearing hypotheses. Neither interiority, a metric, an ambient full-space model, nor successful lifts are added as original inputs.

The output chooses `V : Opens (nativeInteriorOpen X)`. The existing interior atlas gives its genuine full-vector-space model `IFour = 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))`. It produces:

- `SecondCountableTopology V`, a genuine smooth Riemannian metric, and `CompactlyCoherentSpace V`;
- the original point-valued inclusion `v ↦ v.val.val`, a native local diffeomorphism into the unchanged half-space-model X;
- a continuous whole-ℂ auxiliary `δV`, smooth off the same finite E, with the exact old δ on the closed unit disk **and equality on an open germ at every closed-disk point**;
- equivalent injectivity of actual native derivatives and the new full-model derivatives off E on the closed disk, including the necessary real tangent-space casts;
- exactly the same closed-disk value fibres;
- a continuous lift of the **whole original normal sphere**, pointwise the same `normalSlice O T a`, genuinely smooth in its original E2 source model. The existing source-model-coordinate conversion may then express it in the clearing consumer's complex source model.

The actual inclusion is injective (`native_working_inclusion_injective`). `native_working_map_smooth` derives smoothness for any source model from the smooth original native composite. Root's separate Position/StartData/ExitData transport owns the subsequent clearing assembly.

## Genuine proof DAG

1. Reuse the existing DG `intrinsicInterior`, `interiorChartedSpace`, `interiorIsManifold`, and literal identity diffeomorphism between old/new atlases. The double's merely topological interior patches do not supply these native smooth facts.
2. `native_normalSlice_interior`: the **actual normal-product diffeomorphism** has a genuinely boundaryless full-space source model, so its whole sphere image is native interior. No boundarylessness is asserted for JFour.
3. `protected_round_disk_interior`: B's actual `interior_target` includes the **entire closed original lens**. The original round-source membership theorem therefore supplies every closed-disk point, including corners.
4. `nativeFiniteWorkingRegionTarget_holds`: compactness selects finitely many actual chart sources in the true native interior. Each chart source is second countable, and their finite open union V is second countable by the existing countable-open-cover theorem. Local compactness gives sigma compactness and coherence; the existing smooth-metric existence theorem constructs the metric. X itself is never assumed second countable in this target or either final compact/original target.
5. `nativeCompactDiskWorkingTarget_holds`: first cover the **old closed-disk image plus the whole compact original f-image** by V. Only then use compactness of the closed disk to find R>1 whose original δ-image lies in V. Consume the actual source-saturation theorem and codrestrict δ∘σ into V.
6. Saturation is the actual C2 proof `0f0964093e61f51e4498a400e5351b8a8685ef9b`, handoff `830b82ed4ad3fd22aebd4f1d0ab01511db5121d2` (ALL32, zero warnings). It is smooth, fixes an open neighborhood of the closed unit disk, has image inside radius R, and keeps every original exterior point exterior to the unit disk. Hence σ⁻¹(E)=E. No exterior injectivity/immersion is needed or asserted.
7. Native chain rules through the same inclusion, genuine tangent-space casts, and exact source germs prove derivative-injectivity equivalence; subtype injectivity proves the whole original closed-disk fibre correspondence. `OriginalNativeWorkingMain` discharges all generic interiority premises with steps 2–3.

## Other exact proved APIs

- `nativeCompactDiskWorkingTarget_holds`: the actual generic compact-source/disk theorem with **no SC X**; supports any compact topological source N.
- `nativeFiniteWorkingRegionTarget_holds`: the genuine finite-chart working-space producer.
- `nativeAuxiliaryDiskLiftTarget_holds`: whole-source auxiliary extension into maximal native interior, with the source-saturation premise discharged.
- `nativeInteriorLiftTarget_holds`: whole-interior-valued maps transfer smoothness, rank, regularity and original properness **into** native interior.
- `nativeInteriorWorkingRegionTarget_holds` is an earlier valid helper for the **entire** native interior and retains an explicit SC X assumption. The final original theorem does **not** invoke that assumption; it uses the finite-region producer instead.

## Actual checks and provenance

Official Lean 4.35.0; OriginalNativeWorkingMain001, NativeCompactDiskWorkingCore002 and seven expanded raw consumers001 passed. AuditNativeInteriorWorking001 checked **ALL92** declarations in 20 mathematical modules, including all **33 internal/generated** declarations and 0 private declarations; only `propext`, `Classical.choice`, `Quot.sound`; no owned axioms, unsafe, partial or implementedBy. **Zero warnings** across all current accepted source/object/receipt bindings. The total includes **36 unchanged declarations** from two narrowly missing DG suppliers compiled byte-for-byte in this scope's private overlay; it is not 92 newly invented geometric facts. All 39 attempts, including 14 failed attempts, are preserved.

`CURRENT_PROOF_BINDINGS.json` binds every current mathematical/audit source to its successful source snapshot, actual object and receipt/log. `SUPPLIER_OVERLAY.json` records the unchanged named suppliers. `DIRECT_SUPPLIER_PINS.json` hashes only named actual suppliers, not the whole historical library. Source/environment snapshots and failures remain present. This is author verification; no independent review is claimed.

## Honest limits

No full original clearing conclusion is proved here: root separately assembles Position/StartData/ExitData and invokes the existing clearing theorem. The source saturation may collapse its exterior; no global embedding or properness of that auxiliary exterior is asserted. An open inclusion need not be proper, so no general proper push-forward through it is claimed. Actual compact-sphere properness is a separate valid source argument. There is no Whitney embedded disk, prescribed framing extension, DET, handle cancellation, or complete Poincaré theorem in this packet.
