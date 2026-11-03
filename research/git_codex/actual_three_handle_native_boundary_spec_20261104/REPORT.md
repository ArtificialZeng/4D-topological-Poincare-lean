# Exact next source3 boundary / native working-level consumers

Read-only specification, CX-THREE-HANDLE-NATIVE-BOUNDARY-CONSUMER-SPEC-20261104. No proof, environment, Git or model action was performed; no compiler was run. Only this REPORT.md and SPEC.json were written. All new names/types below are DESIGN targets, not existing or proved constants. The existing source3 primitive/LES proof and source2 read normalizers are reused, not redone. Full original theorem remains UNPROVED.

## Decisive distinction

The completed single-critical-value index2 normalization is not yet an actual3→2 incidence calculation between different critical stages. It says SAME cell read/core is bijective and distinct selected2cells at that SAME critical value have zero composite. Its actual definition `literalTransportEquiv` uses the two real common-deep relative pair-map isomorphisms. It neither supplies a complete global handle basis nor transports this read across arbitrary later critical levels.

The actual normalized CutFamily3 cell is also NOT the old literal3handle. [CUT_CELL:63](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/all_strata_common_cut_attachment/AllStrataCells.lean:63) defines `T.cellMap i = oldMap F c i ∘ T.reparam i`; the interior oldMap is `closedHandle (F.interior.D p.val)`. [CUT_PARAMETERS:18](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/all_strata_common_cut_attachment/InteriorCommonCut.lean:18) uses `interiorParameters d q := (parameters d (q,0)).1`. [RADIAL_FACTOR:31](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/common_end_cut_producer/CommonCutParameters.lean:31) gives its actual factor. On the real core `(q,0)` at time0, that factor is the constant alpha=√(T.delta/handleHeight D3); the cocore coordinate remains0. Thus the true normalized boundary is at g=c−T.delta, whereas the old native attaching sphere is at g=c−handleHeight D3. They have the same angular source, different radii and different level values.

The shortest next hard proof is a SAME-angle positive radial homotopy between those exact endpoint maps **IN THE LITERAL lower sublevel**. Its physical trajectory is inside the SAME old chart and stays g<=c−T.delta. Only after that literal comparison should the existing lower transport/a and LES naturality be used. Ambient-W homology alone would erase the actual pair provenance.

## Existing exact source3 and parameter APIs

Source3 proof commit: `d7add980873c2186983c3bcdc88afb2d6491fcf3`. [S3_TARGET:20](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_handle_boundary/source/HandleBoundaryTarget.lean:20) has:

```lean
CoreDisk := ClosedCell 3
CoreSphere := CleanSphereArcs.SphereTwo
coreBoundary : Set CoreDisk := {u | ‖u.val‖=1}
coreBoundarySphere : CoreSphere ≃ₜ coreBoundary
```

Its forward vector is exactly the input sphere vector. No current public `source3BoundaryParam` constant was found by exact-name search in codex-desk Lean sources. The explicitly typed alias below uses the real existing API and introduces no rotation, reflection or chosen sphere parameterization. [INDEX_CAST:32](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_original_smooth_sphere_tubes/ActualOriginalSmoothSphereTubes.lean:32) already supplies `indexThreeChart`, which only transports the actual index equality; the chart's actual critical value g(p) is retained, and `p.property` proves g(p)=c when the common-cut formula requires that equality.

[S3_CLASS:34](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_handle_boundary/source/SourceDiskClass.lean:34) internally supplies the same canonical relative3disk generator `coreFundamentalClass`, its actual LES boundary `coreBoundaryClass` and its primitivity. [S3_DIAGRAM:39](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_handle_boundary/source/OriginalCoreBoundaryDiagram.lean:39) proves connecting naturality for the actual pair map. [S3_CORE:21](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_handle_boundary/source/OriginalHandleBoundaryCore.lean:21) proves the original actual triple-boundary formula for the old chart. None is a proof about a normalized CutFamily3 cell until the genuine source-map comparison is made.

## Consumer 1: exact normalized3 boundary → SAME old attaching sphere in literal lower

Proposed only new parameter aliases, to freeze with the new raw:

```lean
-- DESIGN ONLY: new aliases are to be frozen before a proof; not existing/proved here.
-- Existing source3 API is coreBoundarySphere : CoreSphere ≃ₜ coreBoundary.
def source3BoundaryParam : C(CoreSphere,CoreDisk) :=
  ⟨fun z => (coreBoundarySphere z).val,
    continuous_subtype_val.comp coreBoundarySphere.continuous⟩

-- Canonical equality cast only, analogous to the existing index2 cast.
def threeHandleIndexHomeomorph (k : ℕ) (h : k=3) :
    StandardHandle 3 2 ≃ₜ StandardHandle k (5-k) := by
  subst k
  exact Homeomorph.refl _

def threeCellParameters (F : JointFamily U g f₀ f₁ u v N)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) :
    StandardHandle 3 2 ≃ₜ cellSpace F c (.inl p) :=
  threeHandleIndexHomeomorph (F.interior.k p.val) h₃
```

Executable bounded RAW design:

```lean
-- DESIGN raw type; no compilation/proof is claimed in this report.
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
  (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
  (f₀ : P → ℝ) (f₁ : U → ℝ) (u v c ε : ℝ)
  (N : Set (CappedCylinder (U:Set P)))
  (F : JointFamily U g f₀ f₁ u v N)
  (T : CutFamily F c ε) (hg : Continuous g)
  (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3),
  let D₃ := indexThreeChart (F.interior.D p.val) h₃
  let alpha := Real.sqrt (T.δ / handleHeight D₃)
  0<alpha ∧ alpha<1 ∧
  ∃ (cutBoundary oldBoundary : C(CoreSphere,T.lowerSet)),
    (∀z, (cutBoundary z).val = T.cellMap (.inl p)
      (threeCellParameters F p h₃ (source3BoundaryParam z,closedCellCenter 2))) ∧
    (∀z, (oldBoundary z).val = (actualAttaching D₃ z).val) ∧
    (∀z, g (cutBoundary z).val=c-T.δ) ∧
    (∀z, g (oldBoundary z).val=c-handleHeight D₃) ∧
    ∃ gamma : C(unitInterval × CoreSphere,CoreDisk),
      (∀s z, (gamma (s,z)).val =
        ((1-(s:ℝ))*alpha+(s:ℝ)) • z.val) ∧
      ∃ H : cutBoundary.Homotopy oldBoundary,
        (∀s z, (H (s,z)).val=handleCore D₃ (gamma (s,z))) ∧
        (∀s z, g (H (s,z)).val =
          c-handleHeight D₃*((1-(s:ℝ))*alpha+(s:ℝ))^2)
```

This raw does not take a successful homotopy, desired boundary class or level identification as input. `T.E_eq`, `T.delta_eq`, the interior `oldExtent=1`, and CutData.delta_small supply delta<height/2 internally; no new radius hypothesis should be added. The actual h3 equality reindexes the SAME F.interior.D and SAME source handle parameters. All original critical-value equalities use `p.property`, not an invented c3=c2 identification.

Concrete proof DAG and difficulty:

1. Establish the core-only reparameterization formula by unfolding `interiorParameters`, `parameters`, `factor`, using the actual E/R/e/delta equalities. Zero cocore and zero time eliminate the R/s/time terms. The first coordinate is alpha times the EXACT original closed source q; the second stays0. This is a genuine current formula, not whole-handle equality.
2. Construct cutBoundary and oldBoundary with continuity from actual closedHandle/handleCore and the SAME canonical sphere-boundary parameter. Prove the former value c−delta by `interiorParameters_value`; prove the latter value c−height by `handleAttaching_value`/`attachingSphere_value` and the exact source coordinate identity. Lower membership for both follows from these actual values and delta<height/2.
3. Prove0<alpha<1 and gamma's closed-disk membership for r(s)=(1−s)alpha+s. Preserve the angle z at every time. `handleCore_value` gives g(H)=c−height*r(s)^2<=c−delta, since r(s)>=alpha and height*alpha^2=delta. Prove continuity on the actual source product and subtype. This is the only new geometric comparison; no old source generator, IFT, radial localizer or ODE needs reproving.
4. Use the real coherence of `T.unionHomeomorph`: the normalized whole3core `q ↦ a(T.cellCopy⟨.inl p,threeCellParameters(...)(q,0)⟩)` has its ENTIRE source boundary in transported LOWER itself. Compose the literal-lower homotopy through `x ↦ a(T.lowerCopy x)` to compare the actual boundary restriction with the image of oldBoundary. This uses real lowerCopy coherence, not membership merely in the larger discarded infinity fibre.
5. Apply the existing source3 canonical boundary and `integralRelativeConnecting_natural` to that genuine normalized pair map. The resulting precise equality is:

```lean
-- K3 is the constructed SAME normalized3core map; hK3 its actual boundary map.
-- Ltr is oldBoundary followed by the actual lowerCopy/a map.
integralRelativeConnecting 2 (transportedLowerCut F A a)
  (integralRelativeHomologyMap 3 K3 hK3 coreFundamentalClass) =
  integralSingularHomologyMap 2 Ltr integralCanonicalSphereClass
```

This equality is a downstream corollary of RAW1 plus existing LES, not an input and not a definition of a coefficient. An original-only wrapper should consume the current full original normalized-read producer and append these maps/comparisons UNDER its SAME rho/A/E/e/a/C branch, retaining the whole old tuple verbatim. Do not ask for a successful source3 map/homotopy as a new original premise.

## Consumer 2: SAME actual native attaching sphere through SAME real regular-gap flow

The count already fixes its real B. [BAND_FAMILY:23](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_regular_level_smooth_transport/ActualSmoothLevelTransport.lean:23) stores `dynamics`, `maps`, `apply_flow`, inverse flow, actual end preservation, cocycle and self. [BAND_FLOW:41](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_regular_level_smooth_transport/NativeSmoothRegularFlow.lean:41) gives the complete smooth flow and exact value law while both levels stay in the real regular band. [NATIVE_SPHERE:46](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_sphere_identification/source/OriginalSphereIdentificationTarget.lean:46) defines the actual counted `originalAttachingFamily D3 h3 B t ht` via THAT band map and literal equal-vector sphere parameter; it is not an arbitrary map homotopic somewhere in W.

The next bounded RAW design is:

```lean
-- DESIGN raw type; no coefficient/desired count/working-level pi1 input.
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
  (a b : ℝ) (R : RegularBand U g a b) (c₃ : ℝ)
  (D₃ : MorseChart 5 3 three_le_five c₃ fiveModel g)
  (h₃ : c₃-handleHeight D₃∈Icc a b)
  (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)
  (L : ℝ) (hLold : c₃-handleHeight D₃≤L) (hLt : t≤L),
  let Y := ({x : CappedCylinder (U:Set P) | g x≤L}:Set _)
  ∃ (oldInY nativeInY : C(CoreSphere,Y)),
    (∀z, (oldInY z).val=(actualAttaching D₃ z).val) ∧
    (∀z, (nativeInY z).val=(originalAttachingFamily D₃ h₃ B t ht z).val) ∧
    ∃ H : oldInY.Homotopy nativeInY,
      (∀s z, (H (s,z)).val = B.dynamics.flow (actualAttaching D₃ z).val
        ((s:ℝ)*((c₃-handleHeight D₃)-t))) ∧
      (∀s z, g (H (s,z)).val =
        (1-(s:ℝ))*(c₃-handleHeight D₃)+(s:ℝ)*t) ∧
      (∀s z,
        (((H (s,z)).val∈Set.range (bottom (U:Set P))) ↔
          (actualAttaching D₃ z).val∈Set.range (bottom (U:Set P))) ∧
        (((H (s,z)).val∈Set.range (top (U:Set P))) ↔
          (actualAttaching D₃ z).val∈Set.range (top (U:Set P)))) ∧
      integralSingularHomologyMap 2 oldInY integralCanonicalSphereClass =
        integralSingularHomologyMap 2 nativeInY integralCanonicalSphereClass
```

Concrete proof DAG:

- First prove the whole parameter equality at source level: `(actualAttaching D3 z).val = (attachingSphereAt D3 (cellBoundary3Sphere.symm z)).val`. Both source homeomorphisms are identity on the real vector, so this is a source-preserving equation, not only equality of images. Existing `corePairBoundary_sphere`, `sourceSphere_val`, `original_source_sphere_eq`, and `cellBoundary3Sphere` supply the actual conventions.
- Put H(s,z)=B.dynamics.flow(old(z),s*(ell3−t)), ell3=c3−height. The intermediate level is `(1−s)*ell3+s*t`, which lies in the SAME `Icc a b` by convexity, and is <=L by the two genuine cut inequalities. Use `B.dynamics.smooth.continuous`, its `value` law and `ends`; use `B.apply_flow` for the exact final point. No new flow, frame, reparameterized sphere or normal coordinates are selected.
- Derive the actual H2 equality by homotopy invariance. In the RAW1 application choose L=c3−T.delta, with ell3<=L proved from CutData and t<=L obtained from the ACTUAL working-level choice. Do not erase that latter real geometric obligation.

The generic B input is legitimate here because it is precisely the already accepted original count input and is not a successful incidence result. An original-only terminal must supply the REAL regular band and B internally through the existing `exists_actual_smooth_level_transport`/original Morse data API. It must not posit a nonexistent global regular band crossing critical points, silently shrink a fixed input old chart, or replace the already selected B.

## An actual impossible same-critical-value shortcut

For a SAME CutFamily(c), an index2 old belt level is `c+(handleRadius D2)^2/2 > c` and an index3 old attaching level is `c−handleHeight D3 < c`. A closed interval containing both contains the actual critical value c. Therefore the all-stratum `RegularBand U g a b` required by the native count cannot exist for these two same-c charts. Different cells at that c are valid simultaneous adjunction cells; they are not the generic native2/3 pair in one regular band. Do not treat the new same-c cross read=0 theorem as an original adjacent-critical3→2 boundary calculation.

For the real incidence one needs distinct actual critical stages c2,c3 and genuine regular-gap/sublevel transport connecting the earlier2read and the later3 attaching source. The existing `literalTransportEquiv` compares literal/transported lower at ONE stage; it does not move the earlier read through arbitrary later critical values. If the desired interval contains another critical level, a regular-gap theorem is inapplicable; actual handle-level comparison must explicitly account for that cell. This remains a separate downstream obligation after these two bounded source3/flow leaves.

## Preserve the entire original native count contract

[NATIVE_TARGET:33](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_native_outward_count/source/OriginalBandNativeCountTarget.lean:33) and [NATIVE_CORE:33](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_native_outward_count/source/OriginalBandNativeCountCore.lean:33) were read fully. `originalBandNativeCountTarget_holds` obtains the previous package and retains the SAME kappa/e/mu/v/maps/hit set and all old facts before adding its marked native readings. A new integrated consumer should reuse exactly that pattern: append the bridge for SAME D3/B, not return a projection of convenient old facts. In particular preserve:

- ONE kappa unit chosen before every original geometry.
- SAME P/U/g/hg, real regular band R, distinct independent c2/c3 and actual D2/D3.
- actual belt and attaching native cut memberships h2/h3; SAME smooth family B/t/ht.
- SAME tube opens O/Q, full band tube diffeomorphisms T/S and zero normal z3.
- SAME e and computed common mu unit; SAME actual small parallel displacement v.
- full f/k source and slice equalities, BOTH native derivative equalities.
- whole actual marked-arc derivative/native cooriented index identity.
- true meet transversality for all source pairs and complete finite pair set.
- complete internally bound source hit set hf.
- actual degree equals complete local sum and common mu times complete outward sum.
- full Gamma/tau regular-source presentation branch and its complete native signed sum.
- all actual isolated-zero/fderiv-invertibility/determinant/localdegree/chart-factor/local sign/native pointwise formulas.

The actual native count target has no cap/d0/a fields. Those belong to separate original geometric-cap consumers. These proposed bridge leaves do not alter them and do not prove any new post-insertion cap result; if incorporated into such a combined original consumer, that external cap/g/d0/a ledger must itself be retained verbatim. Absence of those fields from this target cannot be presented as having transported them.

## What these consumers do not prove

Even after RAW1/RAW2, a true actual3→2 coefficient must be independently read through the actual pair/connecting maps and the earlier selected2 read transported across the correct original gap. The current native degree reads belt2 against the attaching3 normal tube, while the cellular boundary normally reads attaching3 against belt2 collapse; the real swap/duality/orientation-unit comparison remains necessary. No primitive/global basis/canonical +1/desired count/zero-or-unit normalization follows here. Working-level pi1, the actual labelled residual ledger, prescribed Whitney applicability/post-insertion preservation, DET, infinite Casson, actual marked cancellation and SAME-W original theorem remain open formalization tasks; no mathematical novelty/impossibility claim is made.

## Provenance and validation limits

This is not a fresh compilation, proof candidate, or independent review of the newly authored source2 normalization. Existing normalization Main001/Audit001 are actually terminalZERO by their current author receipts; the stage is recorded as author-compiled, with its own binder/review boundary. Its existing source2 raw freeze is674d2d0595387b4447df19e98d5625a26fdb2a63, and the prior source2core relative iso is75f5630dda9b8bb91345c29bb9e5cb6f3b33285f. None of their radial/localizer/primitive proofs is repeated by these proposed leaves.

Each dependency below is bound to current actual source bytes, with exact paths and last source Git commit in SPEC.json. Last source commit is provenance, not a fresh build claim; a source can be current worktree WIP while the report pins its bytes.

| Source | SHA256 |
|---|---|
| TASK | `77427184098767de5eb24f1099314268be792778bba47da27dbf01d464bafec8` |
| S3_TARGET | `7adc3db6813bde861fdcb722cbb5a3f2a7fe5b3850095718359a5968dd373bd2` |
| S3_CLASS | `1dccbd23b7687130303107f84841ef93549e6b07383309c2f775d5a15fcfa778` |
| S3_DIAGRAM | `2e49398a40859f86b4e3af97b8cd558ba662308d2d109573ed3dccef4c184a66` |
| S3_CORE | `47bd9c5a485e4a61d25b4d9f9c31b56d115c327e9279b2b8712ca46809e21271` |
| S3_MAIN | `cfe28f7176e44d3e5dcef669dde7ef309e298c064ec94f059b6cd477b6b5598f` |
| CUT_FAMILY | `3330057e562d4c210f9c7b5518651362733e1d79c65ec359472c204e25df979a` |
| CUT_CELL | `cc5f581abc71c5f5bea4720657f36fe68fe5a0c69d7365f613d7076bc7fbdff4` |
| CUT_PARAMETERS | `f1feb8dce94f70043cdc2be56d4604b4ce149acabcc85feb5d809c3c9a1eae3c` |
| RADIAL_FACTOR | `313042c63cadf54dcb9fd90c5493409c4e273eebc9e8d8b63fb4d6398d927f38` |
| INDEX_CAST | `b2b858996ac6ae12ba5386377263bb46980736f0714b64e591186e16069fe7fb` |
| LEVEL_SPHERES | `3199953f36908432e1e7332f541193cbafa354a08c22bd2415a70c2e8adcc883` |
| SOURCE_SPHERE | `63052eb91ee5d28c9842022dd9e3ca61ca4867f46c83c96451f3cebc9396f7c3` |
| BAND_FAMILY | `74d0071584e130785a6a8a78c3e675aeba572b2ef57b6eadd62a5f7eeb67b8aa` |
| BAND_FLOW | `bc1a6fc39ecc1df14a3e88ecd300343649dc2e54554cf782807582ac3cbf377e` |
| BAND_LAWS | `c8b1edb8d24a282bbc8bf77aff8d82db5382b40ad7b038046d807b7ac5d9dc76` |
| NATIVE_SPHERE | `8f7e7311b1b503cb002dcf3f3706ab22f9ca2fd824321f69f9c4e3aa3c17ba72` |
| NATIVE_TARGET | `7737e68a31d9765d68c90a88455c1cc1f3c266049cf72ace79ec650f04c4d9f5` |
| NATIVE_CORE | `8cc1bfd87b8693980dd2a74794589050c1bcdf448cc3afeee9aa9b789269e47c` |
| NATIVE_MAIN | `83a73159e6042c65cf8c8524921dc4bd8feaf2402eee90c570c682f0cfddec66` |
| READ_TARGET | `e1fba571c638bcdec10178b980658a1b975c19eec9184a833b877b5e782f5db2` |
| READ_MAIN | `7743631c0786fd496867df8adf9a76b4141aa2e640505b692cb9ee95bb0583ca` |
| DEEP_TARGET | `d829954300a37ba4b2a15653f308bad2a519b6577b17cf102a30fc842ddea762` |
| LOWER_HOMEOMORPH | `d79f182c35be3f0b125ec6c7a53d3f92d2bd0a187e8c57a1a359dea6cc4d1fef` |
