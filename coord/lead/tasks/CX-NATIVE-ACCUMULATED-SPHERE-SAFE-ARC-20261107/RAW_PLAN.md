# Exact B1 raw plan: one sphere-safe arc from the actual cumulative finite finger state

Read-only proposal for root. Immediate B1 consumer of `CX-ORIGINAL-FINGER-ACCUMULATED-ROOM-20261107/TASK.md` and a later actual stage transition C. Suggested declaration `nativeAccumulatedSphereSafePipingArcTarget`, with a separately expanded full literal; proposed fresh scope `actual_native_piping_accumulated_sphere_safe_arc`. This proof should work for arbitrary finite `Removed`, including `∅`; it consumes an actually selected residual pair and chooses one arc. It uses neither an already chosen arc nor an already successful next geometry. The selected historical `g/S/E/D/C`, original source `K`, current `βcur/f`, both moving images and the exact cumulative puncture are literal.

## Exact raw telescope and output

Use the existing namespaces `ActualOriginalQtCapFingerSphereQtWindow`, `ActualOriginalImmersionCapPair`, `ActualNativeWhitneyPipingCellAvoidance`, `ActualImmersionSelfPairs`, `ActualExpandedSphereResidualLedger`, `ActualNativeWhitneySignedBoundaryProtectedRoom`, `ActualNativeWhitneyTwistCorrectPrescribed`, `ActualNativeWhitneyGlobalIntegerTwist`, `ActualWholeWhitneyBoundarySection`, `ActualCollarImmersionBridge`, `WholeWhitneyCollar`, `ActualNativeWhitneyOriginalPairCollarJets`, and `ManifoldRelativeImmersion` as in the pinned ArcAux. The exact set telescope can be frozen as follows, with each named local let expanded in the full literal and the final `pipingArcAvoidanceRead` expanded exactly once using its 16 actual fields.

```lean
∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
  (E : ι ≃ expandedSphereHits S g R) (i j : ι)
  (D : ProtectedOriginalSignedBoundaryData S g R E i j)
  (C : CorrectedOriginalWhitneyData D)
  (β₀ βcur f : ℂ → X) (Ocur Pacc : Set ℂ)
  (Removed : Set (ℂ × ℂ)) (p y : ℂ) (t₀ : ℝ),
  let K := closedBall (0 : ℂ) R
  let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
  let M₀ := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ β₀ a.1 = g a.2}
  let Mcur := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ βcur a.1 = f a.2}
  let Z := Prod.fst '' Removed
  let Bacc := g '' Pacc ∪ f '' Pacc
  let Wacc := Baccᶜ
  let Sfeet := {z : ℂ | z ∈ interior complexLens ∧ βcur z ∈ range S}
  let Fs := Z ∪ Sfeet
  closure Ocur ⊆ interior complexLens → EqOn βcur d (closure Ocur)ᶜ →
  ContMDiff IPlane JFour ∞ βcur →
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour βcur z)) →
  (∀ z ∈ complexLens, ∀ x ∈ complexLens, βcur z = βcur x ↔ β₀ z = β₀ x) →
  (∀ z ∈ frontier complexLens, ∀ x ∈ complexLens, β₀ z = β₀ x → z = x) →
  (selfPairs β₀ complexLens).Finite → M₀.Finite →
  (∀ z ∈ interior complexLens, ∀ x ∈ K, β₀ z = g x →
    x ∈ ball (0 : ℂ) R ∧
    (∀ x' ∈ K, g x' = g x → x' = x) ∧
    (∀ z' ∈ complexLens, β₀ z' = β₀ z → z' = z)) →
  (∀ z ∈ interior complexLens, ∀ x ∈ K, ∀ h : g x = β₀ z,
    IsCompl (mfderiv IPlane JFour β₀ z).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range)) →
  {z : ℂ | z ∈ interior complexLens ∧ β₀ z ∈ range S}.Finite →
  Disjoint (β₀ '' interior complexLens) (range S ∩ (g '' K)) →
  (∀ z q, q ∈ g '' K ∪ range S → (βcur z = q ↔ β₀ z = q)) →
  (∀ z, β₀ z ∈ g '' K → βcur =ᶠ[𝓝 z] β₀) →
  IsCompact Pacc → EqOn f g Paccᶜ →
  Removed ⊆ M₀ → Removed.Finite → Mcur = M₀ \ Removed → (p,y) ∈ Mcur →
  complexLens ∩ βcur ⁻¹' Wacc = complexLens \ Z →
  t₀ ∈ Ioo (originalJetLower D.η) (originalJetUpper D.η) →
  D.Δ t₀ ∈ ball (0 : ℂ) R →
  (∀ x ∈ K, g x = g (D.Δ t₀) → x = D.Δ t₀) →
  y ∈ ball (0 : ℂ) R ∧ y ≠ D.Δ t₀ ∧ y ∉ Pacc ∧ D.Δ t₀ ∉ Pacc ∧
  Z ⊆ interior complexLens ∧
  Sfeet = {z : ℂ | z ∈ interior complexLens ∧ β₀ z ∈ range S} ∧ Fs.Finite ∧
  p ∉ Fs ∧ planeCoordinates.symm (upper t₀) ∉ Fs ∧
  {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ βcur a.1 = g a.2} = M₀ ∧
  g '' K ⊆ f '' K ∪ Bacc ∧
  (∀ q ∈ Wacc, ∀ x : ℂ, f x = q ↔ g x = q) ∧
  (∀ q ∈ Wacc, ∀ x : ℂ, g x = q → f =ᶠ[𝓝 x] g) ∧
  ∃ γ : ℝ → ℂ,
    let Γ := βcur ∘ γ
    pipingArcAvoidanceRead D βcur p y t₀ Fs γ ∧
    Γ '' Icc (0 : ℝ) 1 ⊆ Wacc ∧ Disjoint (Γ '' Icc (0 : ℝ) 1) (range S) ∧
    βcur (γ 0) = f y ∧ βcur (γ 1) = f (D.Δ t₀) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, βcur (γ t) ∈ f '' K ↔ t = 0 ∨ t = 1) ∧
    (Γ '' Icc (0 : ℝ) 1) ∩ (f '' K) = {f y, f (D.Δ t₀)} ∧
    K ∩ f ⁻¹' {βcur (γ 0)} = {y} ∧ K ∩ f ⁻¹' {βcur (γ 1)} = {D.Δ t₀} ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, f x = βcur (γ t) ↔ g x = βcur (γ t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, g x = βcur (γ t) → f =ᶠ[𝓝 x] g) ∧
    (∀ h : f y = βcur p, IsCompl (mfderiv IPlane JFour βcur p).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range))
```

The genuine hypotheses are solely historical fields, the current actual state, a remaining ledger element and the fixed original exit data. The generic ArcAux proof does not need smoothness or continuity of `f` or `g`, `Continuous S`, `Pacc ⊆ ball 0 R`, a current successful manifold chart, or a joint cap homotopy. The later ambient step derives compactness of `Bacc ∪ range S` separately from the state and actual `S` continuity. In particular the output germ is `f ~ g`, never an invented all-time cap family. A harmless actual `IsOpen Ocur` or compact closure belongs to state C for the later detour, not as an extra B1 premise. Keep actual `X` with boundary; no global boundaryless/proper assumptions.

## Exact proof route and supplier boundaries

1. **Historical pair and finite sets.** From `Mcur = M₀ \ Removed` and the selected pair obtain both `(p,y) ∈ M₀` and `(p,y) ∉ Removed`. The raw state supplies `p ∈ interior complexLens`, `y ∈ K` and `βcur p=f y`; the old pair gives `β₀ p=g y`. From `Removed ⊆ M₀`, each first coordinate of Removed lies in the actual lens interior. If `p ∈ Z`, take `(p',y') ∈ Removed` with `p'=p`. Old membership gives `g y'=g y` and `y'∈K`; use the whole **historical cap** fibre uniqueness at the selected old hit to obtain `y'=y`. Then the actual removed ordered pair equals `(p,y)`, contradiction. A remaining ordered pair alone does not show that its first coordinate was never removed. Excluding `p ∈ Sfeet` uses pointwise original sphere preservation to show old sphere membership, then the original `Disjoint (β₀ '' int L) (range S ∩ g '' K)` and old hit. `Sfeet` equals the old feet by both directions of the pointwise value read restricted to `range S`. `Z` is finite by `Removed.Finite.image Prod.fst`; union with historical finite S feet. The current mixed **against g** set equals `M₀` pointwise, since each actual `g x` for `x∈K` is a protected value. It is not the current mixed-against-f ledger.
2. **One actual finite-obstacle solver.** Derive whole current lens uniqueness at p from the old `β₀` fibre and `hCollision`; both points are in the lens. Derive current clean frontier using `compact_complexLens.isClosed.frontier_subset` and `hCollision`. Unfold `selfPairs` once, rewrite only the same full-source collision iff and inherit its finiteness from old `β₀`. Use the original jet inequalities to show `t₀∈Ioo 0 1`; the exact upper point `q=planeCoordinates.symm (upper t₀)` belongs to `frontier complexLens` by `lens_frontier_iff` / `lensUpper` and the plane-coordinate preimage frontier lemma. Therefore `q ∉ Z ∪ Sfeet`, including `Removed=∅`. Get `(p,y)` in the current-against-g set via the exact equality already proved. Call `nativeWhitneyPipingArcFiniteAvoidanceTarget_holds X ι S g R E i j D C βcur Ocur ... p y t₀ ... Fs ...` exactly once. Return its actual chosen γ and full enhanced read. No separate arc selection or compact closed added-cell avoidance theorem is needed.
3. **Real whole sphere and Wacc.** For each `t<1` the read gives interior source. If the physical point lay on the sphere its source would belong to Sfeet, contradicted by the actual finite avoidance. At `t=1`, the whole **physical** sphere is avoided by exactly the original upper proof in SphereQtWindow ArcAux: `hBand : (t₀,0) ∈ edgeBand ...`, `D.upperJet.target_and_sheet ...` yields `D.Q (t₀,0) ∈ D.ΦD.target`, and `D.upperRegular.axis` identifies this point with `g(D.Δ t₀)`, the actual terminal arc value. `D.wholeSheetProtection.2` excludes `range S` on that whole chart target. The endpoint is not inside the interior feet set; using only finite avoidance at `t=1` would be insufficient. Every γ-source lies in `complexLens` (use actual `q` frontier membership for `t=1`) and avoids `Z`; apply exact `complexLens ∩ βcur ⁻¹' Wacc = complexLens \ Z` to obtain the closed physical trace in Wacc.
4. **Current cap, all sources, and the actual exit condition.** For `q∈Wacc`, any `g x=q` excludes `x∈Pacc` by the first image and any `f x=q` excludes it by the second; `EqOn` gives both directions and compact closed Pacc gives the exact source germ. The same split on `x∈Pacc` proves `g '' K ⊆ f '' K ∪ Bacc` without requiring every g-image outside the cap to be excluded. Use both actual endpoints on Wacc and the historical cap read to obtain `y∉Pacc`, `D.Δ t₀∉Pacc`, pointwise current endpoints, and full K fibre equalities. The latter use the historical whole-K uniqueness at y and at `D.Δ t₀`. The exact cap image and iff transfer by the **whole** f/g fibre law, not merely setwise matching of some chart branches. The two endpoint physical points are distinct from injectivity of the actual closed physical arc (or its exact whole-source lens fibre with p interior and q on frontier), hence `y≠D.Δ t₀`. The old β-left germ at p and actual f-right germ at y transport the old two tangent ranges through `complementary_of_cap_hit_germ` and `nativeCapFingerSurvivorRightTangentTarget_holds`. This is native complementary tangent data, without any claim about prescribed ambient orientation or Whitney framing.

## Exact historical original adapter and source pins

The old `jointFramedPairOutput` already supplies the caller data from the exact same selected D/C and historical β₀. Its target `OriginalWhitneyJointFramedFamilyTarget.lean:76–78` gives original exit in ball and whole K uniqueness; :94–107 gives β₀ O/regularity/clean frontier/finite self pairs; :117–129 gives historic complementarity, M₀ finiteness, whole cap/lens singleton source implication, finite Sfeet and no sphere mixed triple. The raw uses these quantified uniqueness outputs literally, with no need to restate as success-shaped set equalities. At the final original C adapter choose t₀=1/2 once. From originalJetLower = 31η/8, originalJetUpper = 1−31η/8 and `D.etaSmall ≤ 1/8` get the strict jet interval. The fields involving βcur/f/Ocur/Pacc/Removed are actual finite-state invariants or literal base reflexivity with Pacc=Removed=∅; the current generic accumulated-room result supplies the actual support union and puncture update. No input A/γ/selected successful stage transition is introduced into the ultimate original terminal theorem. If the remaining set is empty the terminal induction selects no pair and never invokes B1.

| Supplier | Actual source and frozen integration pin |
|---|---|
| Exact one-pair ArcAux geometric pattern | `actual_original_qt_cap_finger_sphere_qt_window/source/OriginalQtCapFingerSphereQtWindowArcAux.lean:32–248`, I `92ca03e575a4aac508fa8521eac28f82a09b51b7`; reuse its mathematical proof, not its hard-coded one-pair target as a substitute |
| `nativeWhitneyPipingArcFiniteAvoidanceTarget_holds` and expanded `pipingArcAvoidanceRead` | `actual_native_whitney_piping_cell_avoidance/source/NativeWhitneyPipingArcFiniteAvoidanceCore.lean` and Target :29–71, I `a0c8080c675e1923db5dbeab7ddd842222339b84` |
| `complementary_of_cap_hit_germ` | `actual_original_qt_protected_cap_finger/source/OriginalQtProtectedCapFingerComplementary.lean:14–42`, I `c2eef2bc41373bbaedbb59b479b1253481e0b001` |
| `nativeCapFingerSurvivorRightTangentTarget_holds` | `actual_native_cap_finger_survivor_room/source/NativeCapFingerSurvivorRoomCore.lean:82–108`, I `2c2fe008b3e4c2b9716441c9bd52e72ecda05d90` |
| `compact_complexLens`, `lens_frontier_iff` | Exact inherited `ExteriorIsolation` and `LensBoundaryFacts` providers already bound in SphereQtWindow `VERIFICATION.json`, V `3b584bca351d65b03a446cb8a61d374776a785b29ea6c427a62c9ee0662d3a49` |
| Original joint historical selected family | `actual_original_whitney_joint_framed_family/source/OriginalWhitneyJointFramedFamilyTarget.lean:67–131`; raw I `188a44b130d6824f2d70bf0944a0fdd5e9d864e5`, accepted producer I `9a841a99d9aac4b6d098a7b81f5d02b9950514a8` |

New proofs are arbitrary finite removed-source exclusion via the whole historical cap fibre, transport of current historical mixed and self ledgers from actual state, and full f/g fibre/germ transfer for cumulative compact Pacc. Native finite arc construction, actual upper physical avoidance, and derivative transport are direct previously proved suppliers. This packet supplies one actual γ for an arbitrary remaining pair. Ambient torus avoidance, old arbitrary Q or whole added-cell avoidance, matched tube, cap move, iteration and original theorem remain separate. Preserve exact inherited provider order/aliases, finite 240s/8GiB/8M and failed history, and compile official raw plus expanded literal before any authorized Core.
