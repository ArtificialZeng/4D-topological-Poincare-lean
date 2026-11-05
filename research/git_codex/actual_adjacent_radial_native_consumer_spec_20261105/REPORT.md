# Exact adjacent-stage → SAME radial collapse / native3 class consumer

The next consumer needs no new radial geometry and no new atlas-identity theorem. Existing fixed-A source and collapse APIs suffice on SAME W2/A2/S2/a2/R2. The new mathematical work is a bounded witness-preserving composition and the all-working-source induced-map equality. This source specification adds no proof, compilation or environment change.

Task Root-reported integration `78c0919946875b8b3abd4f3834b466a93d570b40`. Outputs only REPORT.md/SPEC.json; no Lean/Git/shared/parent/cache edits, compiler, network or new model.

## Exact fixed-stage source

StageWitness carries ρ,A,S,E,e,a,C and full StageFacts. Its 24 right-associated facts are, in order: 1:hρ, 2:hρη, 3:hE, 4:hevalue, 5:hefix, 6:heifix, 7:heends, 8:heiends, 9:hdeep, 10:ha, 11:halower, 12:halowerdeep, 13:hacell, 14:haends, 15:hreg, 16:hcommon, 17:hnorm, 18:htrace, 19:hcanonical, 20:hreads, 21:hretained, 22:hsameband, 23:hthree, 24:hnative. Therefore hE is field3, hevalue field4, ha field10, constructedCellLevelTrace htrace field18. Complete `rcases W.facts with ⟨hρ,hρη,hE,hevalue,hefix,heifix,heends,heiends,hdeep,ha,halower,halowerdeep,hacell,haends,hreg,hcommon,hnorm,htrace,hcanonical,hreads,hretained,hsameband,hthree,hnative⟩` avoids brittle hand-written projection chains; preserve all fields when returning the packet.

`FixedRoundingRadialComparisonCore.fixedRoundingRadialSourceProperty_holds:78–100` is the exact needed producer:

```lean
fixedRoundingRadialSourceProperty_holds F W.A hg hsub
  W.S W.E hE W.e hevalue W.a ha p hk
```

It returns one T plus `fixedRoundingRadialData` and the ENTIRE adjunction source formula on the same W.A/W.S/W.a. `FixedRoundingRadialProducer.exists_fixed_radial_suspension:59` internally supplies T using the current S's H_smooth, normalized field and `actualCompactStrip:43`; no A/H/S is reselected. The original wrapper obtains `hsub` from `A₀.sublevels`, already an actual OriginalMorseData field. Never call `actual_original_radial_read_collapse` or another full-original constructor to solve this fixed-stage consumer: that would choose a new A/S/a unrelated to W2.

The existing `actual_radial_read_collapse` generic call then supplies complete L/Rrad/V/Vr/e/er/d, original physical/inverse/angular parameters, whole-collapse identity and all-alpha-source homology equality for the SAME chosen R2. Its true hR is `ChosenStageRead...R2` field1. Final three-stratum regularity comes internally from SAME W2.S through `actual_normalized_final_regularity`; no new original success input.

## Two precise raw designs

The complete executable-style DESIGN definitions (not compiled here) are in SPEC.json. `sameBandRadialCollapseProperty` copies the ENTIRE current `radialReadCollapseProperty` body, preserves all existential witnesses and the all-alpha-source equality, and appends under the SAME Vr/d:

```lean
∀ (X : Type) [TopologicalSpace X] (f : C(X,FullLevel U g t)) (n : ℕ),
  integralSingularHomologyMap n
    ((radialCollapseRead Vr d).comp
      ((⟨(B.maps α hα t ht).symm,(B.maps α hα t ht).symm.continuous⟩ :
        C(FullLevel U g t,FullLevel U g α)).comp f)) =
  integralSingularHomologyMap n (Rt.comp f)
```

The generic raw has only the real existing stage/read/band data and the actual SAME-B point formula as inputs; T, regularity and the whole radial-collapse packet remain outputs:

```lean
def sameStageRadialBandReadTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (_hsub : ∀d : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (W : StageWitness F c η hg)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk : F.interior.k p.val=2)
    (R₂ : C(upperCarrier F W.A,OnePoint OpenCore))
    (_hR : ChosenStageRead F W.A W.a hg p hk R₂)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c+W.A.b/4∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (Rt : C(FullLevel U g t,OnePoint OpenCore))
    (_hpoint : ∀x,Rt x=R₂ (upperLevelInclusion F W.A ((B.maps (c+W.A.b/4) hα t ht).symm x))),
      sameStageRadialBandReadProperty F c η hg W p hk R₂ lo hi Rband hα B t ht Rt
```

The second raw keeps the EXACT original-adjacent universal interface, with the full old `adjacentStageClassReadProperty` body copied verbatim. Replace only its terminal native working-read field by:

```lean
(nativeThreeWorkingReadProperty F W₃.A W₃.a hg p₃ hk₃ α β Rband hOld₃ B t ht readβ Rt ∧
 sameStageRadialBandReadProperty F c₂ η hg W₂ p₂ hk₂ R₂ α β Rband hα B t ht Rt)
```

The old native3 property remains unchanged and precedes the new tail. Its Hlower/Rtilde/K/hK/ℓ/n/bOld/bNative/radialH/trajectory/transportedH/LES/class subtree is therefore retained as one intact conjunct. SPEC.json includes the complete copied strong property and second raw, not just this notation. A forget projection removes only the new conjunct. Original construction calls the old original-adjacent class producer once and appends the generic result under exactly its W2/W3/R2/B/Rt witnesses.

## Read square and true native3 class

`OriginalAdjacentStageClassReadCore:105–118` already supplies the exact point formula `Rt x = R2 (upperLevelInclusion ... ((B.maps α hα t ht).symm x))`; its proof uses the actual retraction formula and B.inverse_flow, not an assumed class equality. For arbitrary working f set `fα = invB.comp f`. Specialize collapse's all-alpha-source map identity to fα, and rewrite `(R2.comp upperLevelInclusion).comp invB = Rt` by ContinuousMap.ext and that point formula. This directly supplies the new all-f/all-n clause without any normal/degree/frame success premise.

For the real source `f3t = originalAttachingFamily D3 hOld3 B t ht`, use exactly `f3α=invB.comp f3t`. At n=2 evaluate the map equality on integralCanonicalSphereClass and chain with the **existing** final working-read equality of `nativeThreeWorkingReadProperty`. The original K/hK/n/LES class is unchanged. This is the actual read class, not an asserted algebraic zero or unit.

For the later role comparison there is an exact pointwise upgrade, but it need not be a first-task raw obligation. `ActualBandAttachingFraming:51–52` defines the original attaching sphere as B.maps old→t after attachingSphereAt. `OriginalSphereIdentificationTarget:46–50` merely precomposes this with the fixed cellBoundary3Sphere.symm. Thus

```lean
(B.maps α hα t ht).symm (originalAttachingFamily D3 hOld3 B t ht z)
  = originalAttachingFamily D3 hOld3 B α hα z
```

follows from B.cocycle old→α→t (`ActualSmoothLevelTransport:40–41`) and symm_apply_apply, pointwise at the SAME source z. This is stronger than a homotopic replacement. `ActualBandAttachingTube:29–38` is the genuine same-B transported old tube; :52–64 proves its whole zero-section; :82–95 retains the real original normal inverse after first undoing B. No ambient-W simply-connectedness is used to infer level π1 or a new source3 tube.

## Atlas compatibility is definitional

`CanonicalBandLevels:53–57` defines the reducible bandLevelChartedSpace as exactly actualFullLevelSmoothChartedSpace with the three band regularity proofs. `ActualFullLevelSmoothStructure:62–65` is the same canonical atlas used by the radial d. All varying hg/hrI/hrB/hrT arguments are proofs of identical Props, hence proof irrelevance removes their difference. The expected equality proof is `rfl` after unfolding the band wrapper; this helper does not claim a compiled rfl proof. There is no genuine new identity-diffeomorphism geometry to construct. If local typeclass elaboration needs help, use change/show/unfold; actualFullLevel_contMDiff_iff:92–96 and actual native inclusion smoothness would also construct a true identity map, but that fallback is unnecessary here.

## Bounded dependency / preservation plan

1. Call actual_original_adjacent_stage_class_read once and destructure its existing W2/W3/Rband/B/R2/Sret/readbeta/Rt and hworking. Retain all old facts and native3 packet in the output.
2. Destructure all 24 W2.facts fields, in the recorded order. Only hE(3),hevalue(4),ha(10),htrace(18) are consumed to supply new geometry; none is removed from W2.
3. Use fixedRoundingRadialSourceProperty_holds F W2.A hg hsub W2.S W2.E hE W2.e hevalue W2.a ha p2 hk2. It internally constructs one T on SAME A/H/epsilon, using actualCompactStrip W2.S. Do not call a fulloriginal radial producer.
4. Supply hsub from A0.sublevels in the original wrapper. Supply final three-stratum regularity from actual_normalized_final_regularity on SAME W2.S, or its equivalent band proofs; there is no new original regularity success input.
5. Call actual_radial_read_collapse with retained chosen R2 and hchoice.1; obtain the complete real L/Rrad/V/Vr/e/er/d collapse packet and all-alpha-source homology identity.
6. For arbitrary working-level f, define invB as the continuous map of (B.maps alpha hAlpha t ht).symm and use fAlpha=invB.comp f. Specialize the already-proved all-alpha-source identity to fAlpha.
7. Pointwise hpoint makes (R2.comp upperLevelInclusion).comp invB = Rt by ContinuousMap.ext. Rewrite the induced map; no degree, class or orientation hypothesis.
8. For actual native3 f=originalAttachingFamily D3 hOld B t ht and n=2, evaluate the same linear-map equality on integralCanonicalSphereClass. Chain with the retained hworking final class equality, leaving K/hK/n/radialH/trajectory/LES/Rtilde unchanged.
9. Full original wrapper copies exact old adjacentStageClassReadProperty body, replacing only terminal nativeThreeWorkingReadProperty by (old nativeThreeWorkingReadProperty AND new sameW2/read/B property). Its forget projection returns the old packet under the identical witnesses.
10. Before future role use, the atlas is definitionally the same up to proof irrelevance, and sameB cocycle supplies the optional literal native3-alpha point identity. Canonical-degree and global-one-unit orientation workers remain separate pending consumers.

The two current environments do not contain both public suites. Collapse's current env is missing the stage7, NativeThreeLowerRead3 and RefinedAdjacentCountBandMain providers; stage's current env is missing collapse/radial/fixedA. Append exact required existing nonshadowing scope object paths in the NEW consumer environment and pin their existing receipts. This helper changes neither parent and follows no large overlay tree.

## Source and existing provider evidence

Full exact source/first-object/resolved-object/object hashes and successful receipts are in SPEC.json. Legacy source/exit receipts lacking historical object digest, driver hash or immutable environment snapshot remain explicitly limited; no fresh compile/rebuild or historical source-object identity is invented.

| Actual module | Source SHA256 | Existing successful receipt | Object-history boundary |
|---|---|---|---|
| AdjacentStageWitness | `6f8dc022996856379d6394de67ee9e2222e3e973b0d7c955cdcc3556cbf7b10b` | AdjacentStageWitness-003.json | recorded digest matches |
| OriginalAdjacentStageReadTarget | `5a4af7f98b1560511a6a1d18334cd4e525eebb56ad370576f48ca4b8cfa3769a` | OriginalAdjacentStageReadTarget-003.json | recorded digest matches |
| OriginalAdjacentStageClassReadTarget | `0c5d1637a4d6bf3799da95e1ee10d8fc1834a72ef2adbfb66825ba9825374513` | OriginalAdjacentStageClassReadTarget-002.json | recorded digest matches |
| OriginalAdjacentStageClassReadCore | `a261abf45166f69fd521090d8b6f0febd9845fa2dc2ef2d1c8aa38728288a788` | OriginalAdjacentStageClassReadCore-002.json | recorded digest matches |
| OriginalAdjacentStageClassReadMain | `b8c9dcadcf326e24e2b660df2672b9acb85acb88ea4452743ef42673cf5e910c` | OriginalAdjacentStageClassReadMain-001.json | recorded digest matches |
| FixedRoundingRadialComparisonTarget | `32d855af8bef4e64f9bc76084279a510c7174b36bc36d91a2ac2ada9c4fe582c` | FixedRoundingRadialComparisonTarget-002.json | recorded digest matches |
| FixedRoundingRadialProducer | `a4cc5f147bfde5883bf67e9d75e214fcc015e7d1c7867fdeccd3ceb850a86100` | FixedRoundingRadialProducer-002.json | recorded digest matches |
| FixedRoundingRadialComparisonCore | `24f4ed85dbad53c7898ab9b60fea3db74e11b50fa905f828517a6c7f1821d2a5` | FixedRoundingRadialComparisonCore-001.json | recorded digest matches |
| RadialReadCollapseTarget | `eaa8dde1a32ad6d0a8b6624ee12fb09162cf36a37df3bf42be31b5e7022b8296` | RadialReadCollapseTarget-002.json | recorded digest matches |
| RadialReadCollapseCore | `c662d32e4235e0b76d40fcabef3910a8760826ebeacec479051b064e2a254b57` | RadialReadCollapseCore-002.json | recorded digest matches |
| RadialReadCollapseMain | `d5f993e18348a35413f2284b64d559f73b3f8cafe7b9c264d3b70d7568f9c216` | RadialReadCollapseMain-001.json | recorded digest matches |
| RadialReadNormalProductMain | `eeab3d15ba7c653d4195147dd1df8dfccfbfc18983c887a9ff96c06440c7a137` | RadialReadNormalProductMain-001.json | recorded digest matches |
| CanonicalBandLevels | `5e3491835c93df173438fa2bf3098910d05bb7e39e763909e621336264758687` | CanonicalBandLevels-004.json | legacy source/exit only |
| ActualSmoothLevelTransport | `74d0071584e130785a6a8a78c3e675aeba572b2ef57b6eadd62a5f7eeb67b8aa` | ActualSmoothLevelTransport-004.json | legacy source/exit only |
| ActualFullLevelSmoothStructure | `21ebc0288f024cccaa9c9860af0c37887ace12888a7a94a3fefbb43c1a824777` | ActualFullLevelSmoothStructure-003.json | legacy source/exit only |
| ActualFullLevelSmoothFactor | `d63928e6abd27bd5e642c40deec97cc48b788b7812b4834e8aa9d601d1ab0afd` | ActualFullLevelSmoothFactor-002.json | legacy source/exit only |
| OriginalSphereIdentificationTarget | `8f7e7311b1b503cb002dcf3f3706ab22f9ca2fd824321f69f9c4e3aa3c17ba72` | OriginalSphereIdentificationTarget-003.json | recorded digest matches |
| ActualBandAttachingFraming | `d352c7a81868ad4ce4daccddd57596e101e34c459f976fc763f4ce73d8d00089` | ActualBandAttachingFraming-002.json | legacy source/exit only |
| ActualBandAttachingTube | `c5d193d3d058adfa1d8b72659741df7450f33975b20436de6f0d17773137c3a8` | ActualBandAttachingTube-003.json | legacy source/exit only |

Canonical-degree and global-one-unit orientation are separate active workers and remain pending consumers of these actual interfaces. No C2 basis, coefficient zero/unit, prescribed Whitney zero, DET/Casson/cancellation or full original theorem is claimed. The bounded spec is complete and lease released to Root.
