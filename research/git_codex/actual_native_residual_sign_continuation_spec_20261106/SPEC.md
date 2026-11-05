# Actual native residual signs: bounded next-consumer specification

There is a concrete route with two bounded leaves: a fixed-real-chart native sphere/plane coefficient dictionary, then SAME χ/e finite-family sign continuation in charts produced from the SAME G.H. It gives one computed ν_j∈{±1} before ALL small v for each old mixed label j; actual lower and upper sphere coefficients become −ν_j and +ν_j. This is not yet a proved theorem, a global orientation construction, SignedFamilyGeometry, or Whitney applicability.

Read-only work released 2026-11-05T17:29:40.671563+00:00. Exactly18 substantive new primary reads; source reading stopped there. No compiler, proof/env/cache/Git/network/model action. Only SPEC.md/SPEC.json were written. Full original theorem UNPROVED.

## Actual current coefficient and conventions

`ActualIntersectionSign.localSign A B` is the integer sign of det(jointMatrix A B), with columns [A₀,A₁,B₀,B₁]. A nontransverse determinant gives0. Existing `sheetDifference_hasFDerivAt`, `differenceDerivative_matrix`, `derivativeMatrix_det_ne_zero`, and `localSheetDifferenceTarget_holds` compute the TRUE derivative of f(left)−g(right): its matrix is [A|−B]. Since the second block is TWO dimensional, `jointMatrix_neg_second_det` proves det[A|−B]=det[A|B]. `localSign_swap` likewise uses an EVEN 2+2 block swap. Neither convention creates the desired minus sign. The minus comes from one source orientation reversal.

Current selected `ActualSheetCoefficientTarget` has a genuine native coefficient:

```lean
meetingCoefficient (f g : C(SphereTwo,X)) (a b : SphereTwo) (h : f a=g b) : ℤ
```

It uses actual mfderiv, inverse source chart tangent equivalences, SAME ambient chart at f(a), and equality transport of g's derivative into that SAME tangent fiber. Its own documentation calls this a LOCAL CHART coefficient, not an assigned global geometric sign. It is presently sphere×sphere; current opposing g:ℂ→X on a real cut/expanded disk is not silently a SphereTwo map. No matched arbitrary sphere×ℂ oriented coefficient API was found in the inspected current interfaces. The precise required construction is given below, through actual native derivatives and same-fiber transport, not a scalar label.

Existing `CapSignTarget.positiveFrame` is positive for the actual outward-normal-first sphere orientation; it uses native inclusionD and the genuine3×3 outward determinant. `paired_positive_frames`, `cap_germ_derivative`, `opposite_frame_coefficients` and `TwoLiftCapSigns.signed_pair_from_cap_markings` already prove the old outward cap orientation comparison from actual capCoord derivatives/closed-cap jets. Reuse them. At a lower deep cap, capCoord reverses outward source orientation relative to (1,i); at an upper deep cap it preserves it. Thus the correct factors with the SAME complex orientation on g are lower−1, upper+1. Their source scale2/√3 has positive square and causes no extra sign.

At v=0, old e₀ identities give the same old cap foot and opposing foot on both branches. At new v, qLower uses e_v and qUpper uses e_−v; BOTH feet and physical images may differ. Do not identify qUpper(v,j) with capReflect(qLower(v,j)). Old reflection may be used only to obtain a positive frame at a single upper point, or at the actual common zero foot. It is not an identity of continued endpoints.

## A genuine fixed local chart before all parameters

Selected `SameGMixedHitChart.same_g_zero_inverse_chart` supplies from SAME G, x_j∈G.Omega and the actual cap-interior fact:

```lean
∃ c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞,
  cap x_j∈c.source ∧ c (cap x_j)=0 ∧
  ∃ a_j>0, a_j<G.rho ∧ ∀ z∈ball 0 a_j,
    (x_j+z.1,z.2)∈G.Omega ×ˢ ball 0 G.rho ∧
    G.H (x_j+z.1,z.2)∈c.source ∧
    c (G.H (x_j+z.1,z.2))=z ∧
    z∈c.target ∧ c.symm z=G.H (x_j+z.1,z.2)
```

This is a real4D inverse of the actual G.H, not an assumed normal frame. Original χ=1 germ at x_j gives an open A_j where χ is identically1. e₀'s literal pair equality and genuine he imply the continued left feet approach x_j and right feet approach y_j. Shrink each positive parameter radius so ALL actual ±v feet lie in these true product rooms, with ‖(z−x_j,v)‖<a_j. Then c_j(maskedParallel G χ v z)=(z−x_j,v) on a genuine SOURCE neighborhood, not just at one point. The first coordinate derivative is consequently the actual inl.

For the opposing sheet, g is genuinely native-smooth, and g⁻¹(c_j.source) is an open source neighborhood of y_j. Shrink so all continued right feet lie there. On that open set c_j∘g is an ordinary smooth map ℂ→ℂ×ℂ; its fderiv is continuous along the actual continuous right-foot function. This is where derivative C0 must be proved from actual smoothness; it must NOT be added as a desired determinant-continuity premise. No general joint-mfderiv continuity API was exported by the inspected interfaces, and none is required for the first sheet after the exact G coordinate germ. The new proof still needs the standard current Mathlib ContDiffOn→continuous-fderiv selector for the fixed written g map; this selector name was not further searched after the18-read stop and is not falsely claimed compiled here.

ALL-parameter native PlaneMixedSurjectiveOn is an actual old completed-family output. At each hit, c_j's genuine derivative CLE transports the full native sheet-difference map, yielding the ordinary [inl|−D(c_j∘g)] derivative. Equal real dimensions give invertibility, and the existing difference/sign algebra gives a nonzero computed determinant and a real ±1 coefficient. There is no determinant/nonzero/unit success premise in the original producer. Continuous nonzero determinant on the connected parameter ball (or along t·v) then fixes the computed coefficient.

One-j rooms alone are insufficient for a uniform original family: Q.finite_pairs gives Finite oldMixed, so a finite positive-radius choice supplies ONE eta before ALL j/v. Empty oldMixed is handled without choosing a hit (take any eta<eta0 and the empty charts/ν functions). SAME χ/e/G/g and all original r/C remain untouched. The exact old Q.neighborhood containment is not incorrectly treated as containment in an arbitrarily new c_j.source; true c_j-source control is internally obtained by he/e₀ and shrinking.

## New definitions and Leaf1 — actual native dictionary

Suggested scope/module names are proposals for Root to lease, not created/claimed by this spec: `actual_native_chart_mixed_coefficient`, `NativeChartMixedCoefficientTarget/Core/Main`. Use selected `ActualIntersectionSignDerivative`, `CapSignGerms`, actual source coordinate conventions and the actual native tangentTransport. The following definitions are mathematical design notation for new names, NOT existing imported constants or compiled code:

```lean
complexPairCoordinates (z : ℂ × ℂ) : Fin 4 → ℝ :=
  ![z.1.re,z.1.im,z.2.re,z.2.im]
complexSheetMatrix (L : ℂ →L[ℝ] (ℂ × ℂ)) : ActualIntersectionSign.SheetMatrix :=
  Matrix.of (fun i j => complexPairCoordinates (L (if j=0 then 1 else Complex.I)) i)
stdFirstSheetMatrix := complexSheetMatrix (ContinuousLinearMap.inl ℝ ℂ ℂ)

-- All h below are ACTUAL same-physical-point equalities.
A_c(f,x) := (mfderiv JFour ICoord c (f x)).comp (mfderiv IPlane JFour f x)
B_c(f,g,x,y,h) := (mfderiv JFour ICoord c (f x)).comp
  ((ManifoldRelativeImmersion.tangentTransport h.symm).toContinuousLinearMap.comp
    (mfderiv IPlane JFour g y))
nativeChartPlaneCoefficient c f g x y h :=
  ActualIntersectionSign.localSign (complexSheetMatrix A_c(f,x))
    (complexSheetMatrix B_c(f,g,x,y,h))

A_c^sphere(S,p) := (mfderiv JFour ICoord c (S p)).comp
  (mfderiv SphereModel JFour S p)
B_c^sphere(S,g,p,y,h) := (mfderiv JFour ICoord c (S p)).comp
  ((ManifoldRelativeImmersion.tangentTransport h.symm).toContinuousLinearMap.comp
    (mfderiv IPlane JFour g y))
nativeChartSphereFrameCoefficient c S g p y h u w :=
  ActualIntersectionSign.localSign
    (Matrix.of (fun i j => complexPairCoordinates
      (A_c^sphere(S,p) (if j=0 then u else w)) i))
    (complexSheetMatrix B_c^sphere(S,g,p,y,h))
```

The matrix wrappers record the literal real coordinate order (Re first, Im first, Re second, Im second). Native coefficients themselves are built from actual mfderiv, actual c derivative and physical-point equality transport. They are not free source/ambient frames. The coefficient is LOCAL to the fixed ambient chart orientation. A sphere frame below must be genuinely outward-positive as defined by the existing positiveFrame; invariance under any positive frame change is proved with existing localSign_sources_pos, not assumed per time.

Full Leaf1 theorem type DESIGN (uncompiled):

```lean
(
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
  (f g : ℂ → X)
  (hf : ContMDiff IPlane JFour ∞ f) (hg : ContMDiff IPlane JFour ∞ g)
  (x y : ℂ) (h : f x=g y) (hc : f x∈c.source),
  nativeChartPlaneCoefficient c f g x y h =
    ActualIntersectionSign.localSign
      (complexSheetMatrix (fderiv ℝ (fun z=>c (f z)) x))
      (complexSheetMatrix (fderiv ℝ (fun z=>c (g z)) y))
) ∧ (
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
  (f g : ℂ → X)
  (hf : ContMDiff IPlane JFour ∞ f) (hg : ContMDiff IPlane JFour ∞ g)
  (S : CellBoundary 3 → X) (p : CellBoundary 3) (y : ℂ)
  (hdeep : CompressionSphere.sh p < -(1/2:ℝ) ∨
    (1/2:ℝ) < CompressionSphere.sh p)
  (hGerm : S =ᶠ[𝓝 p] f ∘ CompressionSphere.capCoord)
  (h : f (CompressionSphere.capCoord p)=g y)
  (hS : S p=g y) (hc : S p∈c.source)
  (u w : EuclideanSpace ℝ (Fin 2))
  (hpositive : ActualCompressionCapSign.positiveFrame p u w),
  nativeChartSphereFrameCoefficient c S g p y hS u w =
    (if CompressionSphere.sh p<0 then (-1:ℤ) else 1) *
      nativeChartPlaneCoefficient c f g (CompressionSphere.capCoord p) y h
)
```

The real cap germ input is internally supplied for the selected sphere: actual deep feet, b<1/2, the full lower/upper cap formulas from TwoCapSphere, jointCap_fixed/real protected collar, and the existing cap-germ/closed-jet APIs give a neighborhood identity with the appropriate masked cap. A pointwise image equation alone is not substituted for it. Native source frames exist by the already proved outward frame theorem; no assumed continuously varying preferred frames enter this contract. The first clause proves ordinary-written/native equality at a genuine hit; the second proves actual outward sphere versus complex cap coefficient. This is why the leaf is more than scalar-sign constancy.

## Leaf2 — actual SAME-family ν_j continuation

Suggested scope/modules: `actual_masked_residual_native_signs`, `MaskedResidualNativeSignsTarget/Core/Main`. Parent is exact Feet environment plus only Root-authorized absent Leaf1 objects/source after the ENTIRE parent, once Leaf1 is genuinely compiled. Do not append absent tube-role/donor orientation paths. Symbols sourceDisk/oldMixed/negParameter below are the actual existing ones from the selected Feet interface; the native coefficient/matrix symbols are the new Leaf1 definitions.

Full Leaf2 theorem type DESIGN (uncompiled):

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (cap g : ℂ → X) (C : Set ℂ) (hC : IsCompact C)
  (P : IsolatedDoublePointPacket cap sourceDisk)
  (G : CompatiblePlumbingData cap sourceDisk P)
  (Q : FiniteMixedPlumbingFamily cap g sourceDisk C)
  (χ : ℂ → ℝ) (eta0 : ℝ) (heta0 : 0<eta0) (hetarho : eta0<G.rho)
  (hcap : ContMDiff IPlane JFour ∞ cap)
  (hg : ContMDiff IPlane JFour ∞ g)
  (hcapInt : ∀ z∈sourceDisk, JFour.IsInteriorPoint (cap z))
  (hχ : ContDiff ℝ ∞ χ)
  (hχone : ∀ j : oldMixed cap g C, χ =ᶠ[𝓝 j.val.1] fun _=>1)
  (hjoint : ContMDiffOn (IPlane.prod IPlane) JFour ∞
    (fun p : ℂ × ℂ => maskedParallel G χ p.2 p.1)
    (univ ×ˢ ball (0:ℂ) eta0))
  (e : ∀ v : ball (0:ℂ) eta0,
    oldMixed cap g C ≃ MixedPairs (maskedParallel G χ v.val) g sourceDisk C)
  (he0 : ∀ j : oldMixed cap g C,
    (e ⟨0,mem_ball_self heta0⟩ j).val=j.val)
  (he : Continuous (fun p : ball (0:ℂ) eta0 × oldMixed cap g C => (e p.1 p.2).val))
  (htrans : ∀ v : ball (0:ℂ) eta0,
    PlaneMixedSurjectiveOn (maskedParallel G χ v.val) g (sourceDisk ×ˢ C)),
  ∃ (eta : ℝ) (heta : 0<eta) (hetaeta0 : eta<eta0),
    let inc : ball (0:ℂ) eta → ball (0:ℂ) eta0 :=
      fun v=>⟨v.val,ball_subset_ball hetaeta0.le v.property⟩
    ∃ charts : oldMixed cap g C → PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞,
    ∃ nu : oldMixed cap g C → ℤ,
      (∀ j, nu j=1 ∨ nu j= -1) ∧
      (∀ j, cap j.val.1∈(charts j).source ∧ charts j (cap j.val.1)=0) ∧
      (∀ (v : ball (0:ℂ) eta) (j : oldMixed cap g C),
        maskedParallel G χ v.val (e (inc v) j).val.1∈(charts j).source ∧
        (fun z=>charts j (maskedParallel G χ v.val z)) =ᶠ[𝓝 (e (inc v) j).val.1]
          (fun z=>(z-j.val.1,v.val)) ∧
        nativeChartPlaneCoefficient (charts j) (maskedParallel G χ v.val) g
          (e (inc v) j).val.1 (e (inc v) j).val.2 (e (inc v) j).property.2.2 = nu j) ∧
      (∀ (v : ball (0:ℂ) eta) (j : oldMixed cap g C),
        nativeChartPlaneCoefficient (charts j) (maskedParallel G χ (-v.val)) g
          (e (inc (negParameter v)) j).val.1
          (e (inc (negParameter v)) j).val.2
          (e (inc (negParameter v)) j).property.2.2 = nu j) ∧
      (∀ j : oldMixed cap g C,
        Continuous (fun v : ball (0:ℂ) eta =>
          (ActualIntersectionSign.jointMatrix stdFirstSheetMatrix
            (complexSheetMatrix (fderiv ℝ (fun y=>charts j (g y))
              (e (inc v) j).val.2))).det) ∧
        ∀ v : ball (0:ℂ) eta,
          (ActualIntersectionSign.jointMatrix stdFirstSheetMatrix
            (complexSheetMatrix (fderiv ℝ (fun y=>charts j (g y))
              (e (inc v) j).val.2))).det ≠ 0)
```

All inputs are real prior outputs: original smooth cap/g and cap interior, G's rank/zero/source/smooth data, Q's finite old labels, χ's smoothness and1 germs, genuine joint masked-family∞, SAME e/e₀/he and ALL-hit native mixed surjectivity. None is desired sign constancy or chart compatibility. Charts and ν are OUTPUTS chosen before all small v. Derivative continuity/nonzero determinant and true chart source/germ control are also OUTPUTS. The correct finite construction must retain all old witnesses and may shrink only the common parameter ball.

Actual native endpoint consequence, using existing actual qLower/qUpper (their capCoord feet and strict deep laws) and Leaf1, for every outward-positive source frame:

```text
NativeSphereCoeff(c_j, S(v), g, qLower(v,j), rightFoot(e_v j)) = -ν_j
NativeSphereCoeff(c_j, S(v), g, qUpper(v,j), rightFoot(e_-v j)) =  ν_j
```

The same formulas hold at t·v because 0≤t≤1 keeps it in the ball; hence both actual signs are constant along their respective ±t·v paths and opposite at nonzero v. These are paths through a family of surfaces, not purported clean Whitney boundary arcs on the final fixed sphere.

Official commands ONLY after Root grants each actual lease/environment and freezes its compiled raw (none run here):

```sh
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_native_chart_mixed_coefficient/environment/build.py NativeChartMixedCoefficientTarget
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_native_chart_mixed_coefficient/environment/build.py NativeChartMixedCoefficientCore
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_masked_residual_native_signs/environment/build.py MaskedResidualNativeSignsTarget
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_masked_residual_native_signs/environment/build.py MaskedResidualNativeSignsCore
```

Reuse the official driver/240s8GiB8M guards, raw-first Root freeze, actual Main/literal and standard owned/source-binding gates. Root chooses final names and task decomposition.

## Global orientation, current resolver and actual Whitney frontier

A fixed c_j orients its actual open image and, together with canonical oriented complex g source, determines a legitimate local coorientation of that sheet. It suffices for relative opposition of the two endpoints because BOTH actual parameter paths start at the same physical zero point and stay in that one chart. It does NOT export a global ManifoldOrientation on arbitrary X or a common ν independent of j. The generic current Feet target has no global oX input/output. `localFamilyOrientationTarget` requires genuine PositivePhysicalChanges; that hypothesis is not supplied for arbitrary X merely by IsManifold or the present Feet contract.

If a later caller has a real SAME-X `ManifoldOrientation JFour X 4`, it must compare its genuine smooth orientation with the FIXED c_j orientation along the two actual paths. That comparison is a locally constant unit with the same zero value on both paths, so it multiplies both computed endpoint signs by one δ_j and preserves opposition. This comparison must use the actual smooth-orientation pullback/change of charts; do not assert continuity of native preferred-chart correction values. No new global orientation is assumed silently in either proposed local leaf.

Resolver correction is explicit: Feet environment SHA `46e55ddf4b6b4a186c4bc95cee9cf73e206db10a3553d22e1c77709c43716875` first resolves `NativeOrientationTarget` to codex-2 `actual_native_endpoint_orientation/objects/NativeOrientationTarget.olean`. The desk `actual_native_orientation_next_spec` same-name source was initially read as a reference. Metadata verification then established that the ACTUAL selected codex-2 source is byte-for-byte identical (SHA8763b48f4bd5976883f52e09381ff50bbcfd80d92a91e747f556ff4347c6383c) and selected object77d0be5223a21221cd47446b1ab8a5a1b416fca51738039e4522217caaac28dc is exactly bound by codex-2 NativeOrientationTarget001 receipt0b8a183ca232874a9c7f7ebf74d7926e8f2e2ee167151a94b66f21a091fcf2bd. Thus this correction API and its preferred-coordinate warning ARE available from the genuine current selected module; the desk object is not substituted. No nineteenth mathematical body read was needed for this identical-source comparison. Four tube-role reference modules are ABSENT from this current prefix. They explain an already proved NORMAL-TUBE-specific dictionary, not a current cap×g dependency. The proposed new leaves need none of these absent/donor modules; no alias or path was changed. Full exact mismatches/first objects are in SPEC.json. The selected codex-2 body is covered by exact byte identity with the already read source; only its hash/receipt metadata were additionally inspected.

`EndpointSignBridgeTarget` already insists its abstract sign indexing SignedFamilyGeometry is NOT automatically a native geometric index. It takes actual SignedFamilyGeometry and matched-collar data, then relates EndpointCompatibility to a SUM of actual cooriented endpoint indices being0. Current `meetingCoefficient` and that SignedFamilyGeometry frontend use TWO SphereTwo maps; g on the actual expanded disk is not yet such a source by a type cast. The two leaves supply real local native sign data for Root's full residual ledger; downstream use must provide the actual carrier/source dictionary or an honest sphere×disk version, physical pair indexing and the original coorientation/orientation comparison. This spec neither reselects an old normal-tube sphere nor turns a homotopy into literal g. Clean arcs/lifts, other-sheet avoidance, actual prescribed endpoint framings/winding and disks remain separate. Determinant signs/opposition do not compute Whitney winding, DET/Casson, cancellation or the full theorem.

## Exact evidence and stopping boundary

TASK SHA `67b484a49756cccf9cbfdb0c56bfc1b76e1f471b1c9675ad539ea20caae309d3`, task.json SHA `de55a72db35a95cd7245fbf290cb87fa61166f7f248003df7dc87d218d6f6eb5`.18 substantive primary reads; no19th selected/donor body was opened after quota. Current Feet source/objects and selected first-provider/legacy receipts were inspected READ ONLY; no proof or compiler success is newly claimed. Some earlier tube reference bodies were authored by this agent; this is API design, not independent review of those proofs. Historical limits and resolver mismatches are retained, not repaired by appending sources.

| Read | Primary module | Source SHA256 | Current-provider status |
|---|---|---|---|
| 1 | MaskedCapSphereFeetMain | `8608c65090ab120f7a1495581e5c2a7cd57547ae9b15f60325c6712fc6d85f16` | selected exact |
| 2 | MaskedCapSphereFeetTarget | `c9702fb1f94a69f00a21bbfef028451d786ac451f5cdede8a828918c01eb272f` | selected exact |
| 3 | TwoLiftCapSigns | `db38540374fa82f9b71858b07b31a380e94dade5dbdd6f229ee642f71cd87f3d` | selected exact |
| 4 | NativeTubeRoleCoefficientTarget | `5e7c61829a475857863b5467219588d2051cca591897381add0dfa52775335c7` | reference only / mismatch |
| 5 | CapSignTarget | `87aa82f8fa39cc3e38f60b554f9ed7e151fe0be894805cff3492c670d129d257` | selected exact |
| 6 | CapSignGerms | `4695b8eba3f7e970d8393add99041c58c63ad951e0cb9134cf92612666109a5d` | selected exact |
| 7 | ActualIntersectionSignTarget | `a0617253835ca3dba9fdca964eb1c2c417c19e3319c1909f58ef7ba83eb3d064` | selected exact |
| 8 | ActualIntersectionSignDerivative | `307daed5cbede8aa7a8274304e9dd33a8fe299b1c29d984fde41fc53b43a1157` | selected exact |
| 9 | ActualIntersectionSignAlgebra | `a1494fe1e43249d6f1c1e64e2119a171237403645c4577f80e12f1a43097837c` | selected exact |
| 10 | NativeTubeRoleLocalHomology | `f4ac2cd3baa0b8603cf9c9962184bb0cccda36e0308635087b72de05f079b9f5` | reference only / mismatch |
| 11 | NativeTubeRoleNormalDictionary | `96634e1c1694bbf2835ef7b50ec6faec94313875f4ad9e5ea4a101a08ada21bb` | reference only / mismatch |
| 12 | NativeTubeRoleOrientationDictionary | `8c175fa4696476c82d51a37ac746fec5c88f7af3a4f3289e1d12801c1b62c12c` | reference only / mismatch |
| 13 | LocalFamilyNativeOrientationTarget | `38d3fa7dfdddfbe556c1a577ada29d63d699cc861a86124e9f672ad821507423` | selected exact |
| 14 | NativeOrientationTarget | `8763b48f4bd5976883f52e09381ff50bbcfd80d92a91e747f556ff4347c6383c` | selected exact via identical source and selected001 receipt |
| 15 | MixedSourceGeometry | `8a89d2fe9dccd57449c33122cadde8222a01b9a0a727e110a0fd058b7abb811d` | selected exact |
| 16 | SameGMixedHitChart | `ec0782d5028eebb7a28bd6a54d042fd857a815005e40ffabd97128c710ebee16` | selected exact |
| 17 | ActualSheetCoefficientTarget | `4b39324f90b3d47e8b188f57eb958018a55063d879b12313d6a0f1ac8e9f321a` | selected exact |
| 18 | EndpointSignBridgeTarget | `59ad41f5f2ae3f0ea4edadafe97fe8608a9e03652ecac0c263ef9bf058b18ba7` | selected exact |

Remaining genuine constructions are the two stated dictionaries/continuation proofs, not an open mathematical impossibility. No scalar label wrapper, freely compatible frames, global embedding, working-level π₁, group-ring/winding zero, Whitney/DET/Casson or original theorem is supplied. Writer released.
