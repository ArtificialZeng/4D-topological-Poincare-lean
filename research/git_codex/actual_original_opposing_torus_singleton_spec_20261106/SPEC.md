# Original opposing torus singleton: exact next-consumer specification

The SAME original g already has the full torus-coordinate AND opposing-source singleton on `OriginalExpandedDisk`. No new general-position singleton theorem is needed. It cannot be restricted automatically to the SAME arbitrary retained cut `closedBall 0 r`: the original source point has norm **(9/8)R₀**, while the retained cut only promises R₀<r<Rₑ. Preserve r and use the expanded opposing source for Root's noncap ledger; the one substantive new leaf is uniform masked-cap avoidance of the compact exterior annulus, followed by literal lifting of SAME eᵥ.

This is released read-only consumer analysis, not a new proof or compilation. Exactly 18 substantive primary-source files/excerpts were read; mathematical source reading stopped at the quota. Queries and complete first-provider/receipt pins are in SPEC.json. Root alone may create successor proof tasks. No Lean/env/cache/shared/Git/network/model write or compiler invocation occurred. Only SPEC.md and SPEC.json were written. Full original theorem remains unproved.

## 1. Existing exact supplier — use actual g, not F or a homotopy replacement

Fix original T/hT/w, v=(T.children 1 w).1, j=(T.children 1 w).2, neg=T.sign 1 v j, c=ieMarkedChart T v hT j, u=(crossingAngles neg).1 and β=betaPt neg. Set R₀=FiniteKinkPorts.outerRadius(T.kinkCount 2 w), Rₑ=(1+t₁)R₀, Kₑ=OriginalExpandedDisk T w, and y₀=originalDiskGluing T w (originalHit T w).

`OriginalImmersionWitness T hT w F g` explicitly contains:

```lean
OriginalSingleTorusIncidence c (crossingAngles neg).1
  (-(crossingAngles neg).2)
  (fun y : OriginalExpandedDisk T w => g (y:ℂ))
  (originalDiskGluing T w (originalHit T w))
```

This is the actual endpoint g field after the ALL-time homotopy-incidence fields, not an inference from homotopy alone. `OriginalImmersionCapPairMain.originalImmersionCapPairTarget_holds` already projects this field from the same full witness and applies:

```lean
ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing
  (s : Bool) : betaPt s = -(crossingAngles s).2
```

The underlying definition is exact:

```lean
OriginalSingleTorusIncidence c u β f y0 :=
  f y0 = c.toPartialEquiv ((u:ℂ),-(β:ℂ)) ∧
  ∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 → ∀ y,
    c.toPartialEquiv z=f y →
      z=((u:ℂ),-(β:ℂ)) ∧ y=y0
```

Thus the existing field rules out duplicate g preimages of the whole marked torus on Kₑ and supplies chart coordinates, including the two minus signs when β=−(crossingAngles neg).2. It does not assert global injectivity of g away from the torus. The `g=ᶠ[𝓝 z₀]F` germ and off-compact germs alone would not rule out extra middle-region preimages. The complete witness has the stronger ALL-time `H(t,z)∈E ↔ z=z₀`, ALL-time full incidence and explicit endpoint incidence as actual outputs of the original producer. Original F remains the original third-core extension; it is not a cap sphere and is never substituted for g here.

The full `originalMixedHitPairTarget` retains that SAME full witness and all Ready fields. The incidence projection is an existing-field consumer; it need not re-run the old original producer, change F/g or choose a favorable new cap/radius. Continuity on Kₑ is `g`'s retained continuity composed with subtype inclusion. CompactSpace Kₑ is the actual complex closed ball. y₀ already has type Kₑ, so its membership is literal and needs no new choice.

## 2. Exact retained-cut obstruction

`OriginalC3AssemblyTarget.originalHit` is literally the cylinder point at time 1/8. `OriginalDiskSourceCore.diskGluing_inr_norm` says:

```lean
‖(originalDiskGluing T w (Sum.inr p) : ℂ)‖ =
  (1+(p.1.1:ℝ))*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
```

Consequently ‖(y₀:ℂ)‖=(9/8)R₀. For the CLOSED cut C=closedBall 0 r, membership is equivalent to (9/8)R₀≤r; strict inequality is only needed if interior membership is desired. The old full Ready gives R₀<r<Rₑ, not that threshold. Its actual source `OriginalRadiusCutCore` calls `finiteRadiusSelectionTarget_holds b R A B ...` with b=R₀, retaining only b<r<R and all mixed feet strictly below r. No claim about a stronger unexposed property of that selector's implementation is made: its body was not read beyond the 18-source quota.

If r<(9/8)R₀, expanded singleton uniqueness implies there are NO torus preimages in C, so a nonempty same-C incidence with the original y₀ cannot be fabricated. Restriction is valid only if genuine y₀∈C is separately available, via the literal inclusion C→Kₑ and Subtype.ext; this is a useful conditional lemma, not a new original assumption that has been eliminated. Do not force the threshold into the already retained r, and do not rebuild the old tuple just to change r.

## 3. Executable route preserving the ENTIRE old tuple

1. Project SAME F/g/fullWitness/Ready once. Obtain the expanded incidence above with β converted by the real Circle lemma. Keep old r, Q/Qc, Pcap/final G′/E, source markings, SAME χ and original parameter-family eᵥ.
2. Feed Root's `selectedTwoCapNoncapLedgerTarget` with Y=Kₑ, f=fun y=>g(y:ℂ), actual y₀, continuity and full incidence. This current raw explicitly accepts arbitrary compact Y and internally chooses a transition-collar radius BEFORE ALL ε/δ/a/b/dl/du. Its chosen radius is a separate σ, not old cut r. It applies to the already selected two caps/profiles and does not select an old filling/sphere. Root's ongoing noncap supplier is not accepted as completed by this spec.
3. Define Aᵣ=Kₑ\ball(0,r). This includes the boundary ‖y‖=r. It is compact: Kₑ is the actual closed ball, and the complement of ball(0,r) is closed. D=closedBall(0,1) is compact too.
4. The full Ready already retains `∀ p : MixedPairs cap g D Kₑ, ‖p.val.2‖<r`. Therefore every zero-parameter cap/opposing hit is strictly inside C, so cap(D) misses g(Aᵣ). Alternatively use the literal old mixed-pair SET equality between expanded Kₑ and C, form the corresponding Qc pair, evaluate its whole closed-foot-in-interior field at its actual center, and use r>0 to obtain ‖y‖<r. This proves avoidance EVEN at ‖y‖=r. Set equality with ≤r alone would not suffice without the strict-foot field.
5. The SAME masked family has a genuine jointly continuous cap map F(v,z) on the old parameter ball×ℂ (native joint smoothness in the retained generic output, with product order changed). At v=0 it is the old cap literally. The new compact-avoidance leaf below shrinks only the parameter radius to η>0, proving F(v,D) misses g(Aᵣ) uniformly. It does not choose a different χ or modify G′/g/r.
6. Restrict the existing eᵥ to v in the smaller ball, then include every opposing foot C→Kₑ by r<Rₑ. The inclusion is literal on BOTH complex source coordinates. Uniform annulus avoidance makes this lift surjective on all new expanded hits; injectivity follows from the same eᵥ and literal subtype values. Thus full-source exhaustion, zero identities, continuous source labels, physical separation and foot bounds are inherited by restriction/lift, not re-proved by selecting another source family. Empty old index sets remain valid; no eligible hit is selected.
7. The same η works for ±v; t·v remains inside it for t∈unitInterval. The existing literal H(t,z)=maskedParallel G′ χ(t·v)z therefore has the same annulus exclusion. Combine the cap-core ledger lifted to Kₑ with the noncap singleton against Kₑ to obtain the full sphere×expanded residual source ledger and the reserved original unit. This still needs the real hemisphere/source-coordinate interfaces in the separate ongoing producer; this spec does not claim that full assembled ledger has been proved.

All original old Ready and normalization callbacks stay on the same old objects. Nothing here assigns changed caps a new complete Ready, assumes new count zero, or claims the whole sphere lies inside old cap support U.

## 4. One genuine bounded successor leaf

Suggested new NONCONFLICTING scope name, for Root to lease (not created/claimed here): `actual_expanded_opposing_annulus`. Proposed module `ExpandedOpposingAnnulusTarget` then actual producer `ExpandedOpposingAnnulusCore`. Parent should be an exact new own-two-path prefix plus the ENTIRE existing noncap environment; no provider replacement, shadowing or alias changes. Import the existing `OriginalMixedHitApplicationMain` for the real caller interface; the generic raw below only needs ordinary topology/metric/subtype/equivalence data. Do not import or duplicate the moving masked/noncap proof bodies.

The following is a typed contract DESIGN, not a compiled new theorem or proof. It combines uniform compact-annulus avoidance and exact lift of the existing cut equivalences. Its hstrict and e are genuine old completed-family/Ready inputs, internally supplied by the original caller, not new outer original success premises.

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (r R η0 : ℝ) (hr : 0<r) (hrR : r<R) (hη0 : 0<η0)
    (g : ℂ → X) (hg : Continuous g)
    (F : C(ball (0:ℂ) η0 × ℂ, X))
    (hstrict : ∀ z∈closedBall (0:ℂ) 1, ∀ y∈closedBall (0:ℂ) R,
      F (⟨0,mem_ball_self hη0⟩,z)=g y → ‖y‖<r)
    (I : Type)
    (e : ∀ v : ball (0:ℂ) η0,
      I ≃ {p : ℂ × ℂ // p.1∈closedBall (0:ℂ) 1 ∧
        p.2∈closedBall (0:ℂ) r ∧ F (v,p.1)=g p.2}),
  ∃ (η : ℝ) (hη : 0<η) (hηη0 : η<η0),
    let oldv : ball (0:ℂ) η → ball (0:ℂ) η0 :=
      fun v => ⟨v.val,ball_subset_ball hηη0.le v.property⟩
    (∀ (v : ball (0:ℂ) η) z, z∈closedBall (0:ℂ) 1 →
      ∀ y∈closedBall (0:ℂ) R \ ball (0:ℂ) r,
        F (oldv v,z) ≠ g y) ∧
    ∃ E : ∀ v : ball (0:ℂ) η,
      I ≃ {p : ℂ × ℂ // p.1∈closedBall (0:ℂ) 1 ∧
        p.2∈closedBall (0:ℂ) R ∧ F (oldv v,p.1)=g p.2},
      ∀ v i,(E v i).val=(e (oldv v) i).val
```

Proof DAG: compact D×Aᵣ → open unequal-image condition at parameter zero (T2 target) → product/tube neighborhood uniform over D×Aᵣ → positive η<η₀ → literal cut-to-expanded hit subtype inclusion → equivalence using unchanged e and annulus exclusion. The parameter center is 0 in the existing open ball, so the continuity premise is real joint continuity and no compactness of the open parameter ball is assumed.

Real consumer: Root's current selected noncap ledger plus SAME old original masked-family/cap-core ledger, yielding expanded opposing-source coverage. Official command AFTER Root grants the lease, installs the exact inherited environment and freezes the raw, never run by this spec:

```sh
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_expanded_opposing_annulus/environment/build.py ExpandedOpposingAnnulusTarget
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_expanded_opposing_annulus/environment/build.py ExpandedOpposingAnnulusCore
```

The reused official driver accepts exactly one module argument and pins 240s/8GiB/8M; raw-first/Root freeze precedes the supplier. No second new geometric theorem is needed for the singleton itself: the endpoint expanded incidence and beta conversion already exist. Root alone selects actual next-task names and may split avoidance/lift within that one bounded scope.

## Provenance and stopping boundary

Observed 2026-11-05T16:48:22.957980+00:00. Contract TASK SHA `d5113e7acbe62bc2bdab97f303d7f4ee380740a343b6d8c1ff476ccd06ebf177`, task.json SHA `05eca06ad7120148987270cb611fe34e884309088f81dd1ae451bfbd33fee54a`. Current noncap environment SHA `c5a8822011080a5641e79cda96d46265cbc4833ebb690b5778408e6822582376`, parent two-cap environment `c4956c2b1cd8fc24b442e70211018da31945362c93081bd0cfbaa1e30c519558`; official driver SHA `cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557`. All 18 read sources below match named successful historical source/object receipt digests and the actual first objects in that environment; full paths/hashes/receipt limits are in SPEC.json. This is read-only provenance inspection, not a fresh compiler run or independent whole dependency-chain acceptance. Existing compatibility aliases and nested historical limitations remain inherited, not silently repaired.

| Read | Primary source module | Source SHA256 |
|---|---|---|
| 1 | SelectedTwoCapNoncapTarget | `5d502c0a8bb7f486bf55e9614a464f43bb14934978ffcd706363b87cd8bc24d7` |
| 2 | OriginalImmersionCapPairTarget | `fcd5a864da877711632247e45610e069003ab43ab345fd87017435f669f75d07` |
| 3 | TwoLiftOpposingLedgerTarget | `d249f8d0db6bac087cdba05ffa5a3df0babc83724df4cb46a287a95a726e5a8a` |
| 4 | OriginalCapPairProbe | `005ababb6209f56d180f2e1c3433c23baca480de7a165e0b30a47c69ddc85a04` |
| 5 | OriginalMixedHitApplicationTarget | `4e547292dc48ee50b7607b083e45190e00d2e34ec9edff45c670b06d9dce9d33` |
| 6 | OriginalNativeImmersionMain | `9dd544b7ba4005eee1b28ef7f6e1b58e8c1e874c6aaf5c947621868c6aad760b` |
| 7 | OriginalImmersionCapPairMain | `ed29a1654b196b54b7ce70c2a0c5718163690a3b9fb0a910be4ccf1f7adb76ee` |
| 8 | OrigTorusIncTarget | `f24d44afd1b7222ccd7321507ee86edc3c768fbeea18baacb6811218e208ed25` |
| 9 | OriginalNativeGermTarget | `e05a23a4f3cacbac5c300c00ed3214e4db0863405eedbbc3ef560ca85a486377` |
| 10 | ImmersedOpposingCapMain | `e773f120ab6b76e70b7ffba9fa78400bbd92a855ad8d11c3c1490bad42018fb5` |
| 11 | OriginalDiskIncidenceTarget | `f0be8ab0613f929a2f477b3d1081d3660f2365d5ba9c3432a0ede03dcfc86ab8` |
| 12 | OriginalDiskSourceMain | `99bcfd3cd6e7ce5c30e5b5f9ce432b1e3b4ee654f66ca23958f5cf518d0eeccb` |
| 13 | OriginalDiskSourceTarget | `db3b38d636a60c86ecd8a5bc61e91d9fd4eea942f95c454d05d6d30e5a7d84f5` |
| 14 | ImmersedOpposingCapAngles | `efc96ccbc57068fae755a27509abea224c09812cc894a69f1345be0ba906ef94` |
| 15 | OriginalDiskSourceCore | `e99777e3269da9a34a187cfcd7443d9500606b12b674205818b765d4abefdfbb` |
| 16 | OriginalSourceCollarTarget | `8f2ff708f92b4e0440451793b437d42c3afcddfeb0bb5c366f897cf574b83329` |
| 17 | OriginalC3AssemblyTarget | `a517d8fb119d9b28c6d1148d2dff47da291aee4cb4158d44bf6eaac8f4121315` |
| 18 | OriginalRadiusCutCore | `baf12acd4e8c090aa8650dc1a9b7ee3f11796af54d8a240cd0f5d67637448e1a` |

Stopped at 18 substantive primary reads. No more mathematical source search is needed for this handoff. The remaining genuine proof is the stated compact-annulus/lift leaf and its real assembly into the original residual ledger. No embedding/Whitney/DET/Casson/full theorem or actual sign/count/winding vanishing is claimed. Writer released.
