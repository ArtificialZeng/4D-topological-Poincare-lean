# CX-ORIGINAL-QT-CAP-FINGER-CURRENT-MATCHED-WINDOW-20261107

Prove one substantial exact original consumer from the accepted FreshArc producer. Preserve the full predecessor inputs and output and strengthen its per-surviving-pair `∃ γNext` with the following conjunct, using the same selected `γNext`. Use the same historical `D C β g`, initial `aCap` and `Pmove`, terminal lens `B 1`, terminal cap `G 1`, `O₁ = O ∪ U` and canonical `W`. Add no hypotheses. Keep all existing fresh-arc fields, including terminal starting tangent and old-vs-current pointwise and germ fields.

## Literal additional data and relations

Here `X = ieSet T v`, `K = closedBall (0 : ℂ) R`, and `D` always means the historical protected signed boundary datum. Use a different identifier for the final physical chart, such as `Ewin`.

```lean
let βc := B 1
let f := G 1
let Γ := βc ∘ γNext
let Qw := g '' Pmove ∪ f '' Pmove
let y₀ := yNext
let y₁ := D.Δ t₀
IsCompact Qw ∧ Disjoint Qw (Γ '' Icc (0 : ℝ) 1) ∧ y₀ ≠ y₁ ∧
∃ (Tarc : PartialDiffeomorph ArcModel JFour ArcParameters X ∞) (rArc : ℝ),
  nativeWholeArcTubeRead Γ Qw Tarc rArc ∧
  ∃ Aw : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞,
    let Araw := arcSplit.toPartialDiffeomorph.trans Tarc
    (Aw : (ℂ × ℂ) → X) = Araw ∧ (Aw.symm : X → (ℂ × ℂ)) = Araw.symm ∧
    Aw.source = Araw.source ∩ Araw ⁻¹' W ∧ Aw.target = Araw.target ∩ W ∧ Aw.target ⊆ W ∧
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Aw.source ∧ Aw (axis t) = Γ t ∧
      Γ t ∈ Aw.target ∧ Aw.symm (Γ t) = axis t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => Aw (axis s)) =ᶠ[𝓝 t] Γ) ∧
    ∃ (c : ℝ) (σ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞) (V : Set ℂ)
      (dLens : OpenPartialHomeomorph complexLens {z : ℂ // z.re ≤ 1}),
      c ≠ 0 ∧ ContDiff ℝ ∞ (σ : ℂ → ℂ) ∧
      IsOpen V ∧ V ⊆ σ.source ∧ Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ V ∧
      (∀ t : ℝ, σ (t : ℂ) = γNext t) ∧
      ((fun u : ℝ => σ (1 + (u : ℂ) * Complex.I)) =ᶠ[𝓝 0]
        fun u => planeCoordinates.symm (upper (t₀ + c*u))) ∧
      (∀ z ∈ V, σ z ∈ complexLens ↔ z.re ≤ 1) ∧
      dLens.source = Subtype.val ⁻¹' (σ '' V) ∧ dLens.target = Subtype.val ⁻¹' V ∧
      (∀ x ∈ dLens.source, (dLens x).val = σ.symm x.val ∧ σ (dLens x).val = x.val) ∧
      (∀ z ∈ dLens.target, (dLens.symm z).val = σ z.val ∧ σ.symm (dLens.symm z).val = z.val) ∧
      let ψ : ℂ → ℂ := fun z => D.Δ (t₀ + c*z.re) + z.im • (Complex.I * deriv D.Δ t₀)
      let βs := βc ∘ σ
      let f₀ := fun z : ℂ => f (y₀ + z)
      let f₁ := f ∘ ψ
      ∃ Ψ : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
        (0 : ℂ) ∈ Ψ.source ∧ Ψ 0 = y₁ ∧ Ψ.symm y₁ = 0 ∧
        Ψ.target ⊆ D.WD ∩ (ball (0 : ℂ) R ∩ Pmoveᶜ) ∧ EqOn Ψ ψ Ψ.source ∧
        EqOn (f ∘ ψ) (g ∘ ψ) Ψ.source ∧ ContMDiffOn IPlane JFour ∞ f₁ Ψ.source ∧
        (∀ x ∈ Ψ.target, f₁ (Ψ.symm x) = f x) ∧ f₁ 0 = βs 1 ∧
        f₁ =ᶠ[𝓝 0] (g ∘ ψ) ∧ mfderiv IPlane JFour f₁ 0 = mfderiv IPlane JFour (g ∘ ψ) 0 ∧
        (∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = βs (1 + (u : ℂ)*Complex.I)) ∧
        mfderiv IPlane JFour f₁ 0 Complex.I ∉ (mfderiv IPlane JFour βs 1).toLinearMap.range ∧
        ∃ (L : ℂ ≃L[ℝ] ℂ) (M : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞) (δM : ℝ),
          0 < δM ∧ M.target ⊆ Aw.target ∧
          ((fun z : ℂ => M (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ M.source ∧ M (axis t) = Γ t ∧
            Γ t ∈ M.target ∧ M.symm (Γ t) = axis t) ∧
          cthickening δM (axis '' Icc (0 : ℝ) 1) ⊆ M.source ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, ∀ w : ℂ,
            max |u| ‖w‖ ≤ δM → ((⟨t,u⟩ : ℂ),w) ∈ M.source) ∧
          (∀ᶠ w : ℂ in 𝓝 0, startAxis w ∈ M.source ∧ M (startAxis w) = f₀ (L w)) ∧
          (∀ᶠ z : ℂ in 𝓝 0, exitAxis z ∈ M.source ∧ M (exitAxis z) = f₁ z) ∧
          ∃ (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
            (Ewin : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞),
            Ewin.source ⊆ M.source ∧ Ewin.target ⊆ M.target ∧ Ewin.target ⊆ W ∧
            (Ewin : (ℂ × ℂ) → X) = M ∧ (Ewin.symm : X → (ℂ × ℂ)) = M.symm ∧
            (0 : ℂ) ∈ a.target ∧ (0 : ℂ) ∈ b.target ∧ a.symm 0 = y₀ ∧ b.symm 0 = y₁ ∧
            a.source ⊆ ball (0 : ℂ) R ∧ b.source ⊆ ball (0 : ℂ) R ∧ Disjoint a.source b.source ∧
            Disjoint a.source (f ⁻¹' (βc '' frontier complexLens)) ∧
            (∀ x ∈ a.source, a x = L.symm (x - y₀)) ∧
            (∀ z : ℂ, a.symm z = y₀ + L z) ∧
            (∀ x ∈ b.source, b x = Ψ.symm x) ∧ (∀ z : ℂ, b.symm z = Ψ z) ∧
            (∀ z ∈ interior complexLens, ∀ x ∈ a.source ∩ K, βc z = f x → z = pNext ∧ x = y₀) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ Ewin.source ∧ Ewin (axis t) = Γ t ∧
              Γ t ∈ Ewin.target ∧ Ewin.symm (Γ t) = axis t) ∧
            K ∩ f ⁻¹' Ewin.target ⊆ a.source ∪ b.source ∧
            (∀ x ∈ a.source, startAxis (a x) ∈ Ewin.source ∧ f x = Ewin (startAxis (a x))) ∧
            (∀ x ∈ b.source, exitAxis (b x) ∈ Ewin.source ∧ f x = Ewin (exitAxis (b x))) ∧
            ((fun z : ℂ => Ewin (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs) ∧
            ∀ z ∈ complexLens, βc z ∈ Ewin.target →
              z ∈ σ '' V ∧ ∃ v ∈ V, v.re ≤ 1 ∧ σ v = z ∧
                (v,0) ∈ Ewin.source ∧ βc z = Ewin (v,0)
```

The matched radius `δM` belongs to `M`, and the simultaneous-window theorem shrinks the chart. If a positive radius for `Ewin` is desired, introduce a new `δE` via `IsCompact.exists_cthickening_subset_open` applied to `axis '' Icc 0 1 ⊆ Ewin.source`. The existing `NativePipingMatchedPhysicalStripCore.lean:38–58` proves the same axis compactness and max-box conversion. Never carry `δM` through the restriction unchanged. The next `CompactCapClearance` already chooses its own move radius from the exact window.

## Exact supplier order

1. `nativeWhitneyPipingWholeArcTubeTarget_holds` (`2126def01`) takes the same historical `D`, `βc`, `pNext`, `yNext`, `t₀`, forbidden singleton and fresh `γNext`, actual `pipingArcAvoidanceRead` and `∀ z∈complexLens, JFour.IsInteriorPoint (βc z)`. The fresh arc subset of `W` supplies `Disjoint Qw (Γ '' Icc 0 1)`. Compactness of `Qw` follows from `hMoveCompact` and continuity of `g` (old witness) and `f` (`hSmooth` at time 1). `NativeWhitneyPipingSphereSafeWindowCore.lean:117–150` is the exact `Aw` construction with `arcSplit_axis`, `ClosedArcTubeDomain` zero section and `manifoldAmbientWindow Araw W hRoomOpen`; use it without reselecting the arc.
2. `nativePipingSelectedCapRoomsTarget_holds` (`ca38cdbb2`) at `X R βc f pNext y₀ y₁`. Current ledger finite by `hMixedOriginal` and `hMixed.sdiff`; at start use `hγ₀` and exact fresh current endpoint equality and whole-lens fibre from `pipingArcAvoidanceRead`. For `y₀ ≠ y₁`, equality would identify `Γ 0 = Γ 1` by fresh endpoints, contradicting actual `IsClosedEmbedding` on `Icc 0 1`. Both sources lie in `ball 0 R` by fresh `hyNextBall` and the old retained `hExit`. The resulting disjoint rooms `U₀ U₁` also give the exact current frontier avoidance and singleton incidence on `U₀ ∩ K`.
3. `nativePipingLensHalfPlaneStripTarget_holds` (`54bab49cc`) applied to the same `γNext`. Use exact γ1, γ injectivity, global source smoothness/regularity, interior Ico and positive upper-height derivative from the actual fresh `pipingArcAvoidanceRead`. Convert `ht₀` to `Ioo 0 1` via `D.etaPos` and the explicit Jet lower/upper. Retain its `c,σ,V,dLens` once.
4. `nativePipingCurrentCapExitTarget_holds` (`e80cc4488`) with `X ι S g R E i j D C βc f (O ∪ U) Pmove aCap`, using parent `hOUI hEq₁ hB₁S hMoveCompact hMoveSource haFront (hFixed 1)`. `haFront` is precisely `Disjoint aCap.source (g ⁻¹' (βc '' frontier complexLens))`. Use same γ and same `c,σ`; pass current exit room `U₁`. Its start input is complementarity of **old** `g` versus **current lens** `βc` at `γNext 0`, not the already proved new-cap complementarity. Obtain `(pNext,yNext)` in the original ledger via `hMixedOriginal`; raw old family gives `hOldTangent` quantified over all `g yNext = β pNext`. Apply `hCapGerm pNext ⟨yNext, hyNextK, hOldEq.symm⟩` and `complementary_of_cap_hit_germ`, then rewrite the source `γNext 0 = pNext` in a dependent helper as in `NativeWhitneySelectedCapFingerCore.lean:63–75`. `g yNext = βc (γNext 0)` is the historical start field of the fresh arc. No extra old-start or upper source assumption. The supplier returns an actual exit `Ψ` with target in `D.WD ∩ (U₁ ∩ Pmoveᶜ)` and all current germ/normal/range/edge reads. Since `U₁ ⊆ ball 0 R`, the displayed weaker target subset follows. The formula `ψ` is the one generated from the same `c` and historical `D.Δ`.
5. `nativePipingStripDifferentialInputsTarget_holds` (`1f7629867`) for `βc, f, σ, pNext, yNext`. Use global `ContMDiff f` from `hSmooth.comp (contMDiff_const.prodMk contMDiff_id)`, `hRankG 1` for rank at `yNext∈K`, `hB₁Rank`, `σ0=pNext`, literal lens-side/axis from `σ,V`, and the actual fresh **current-cap** starting tangent. This supplies smooth `βs`, `f₀`, full-axis βs rank and current start tangent-range disjointness.
6. `nativePipingMatchedPhysicalStripTarget_holds` (`92d2bd3d1`) with `Aw, βs, f₀, f₁, univ, univ, Ψ.source`, and exact Aw-axis read, differential inputs, `hf₁Smooth/hf₁Edge/hf₁Trans` from Step 4. Retain actual `L,M,δM`, full-axis forward/inverse, physical plane germ and both endpoint germs.
7. `nativePipingEndpointSourceChartsTarget_holds` (`0a008ab24`) on `y₀,L,Ψ,U₀,U₁`; get `a₀,b₀` with exact unchanged coordinate functions and inverses. `f x = (f₀ ∘ L)(a₀ x)` from exact source translation and `f x = f₁ (b₀ x)` from `hf₁Read` on `Ψ.target`. Simultaneous windows (`cee1191b1`) takes those cap source charts, same physical M, same `βc,γ,σ,V,dLens`, full lens singleton from the actual fresh historical arc and full **current** endpoint fibres plus current open-arc avoidance from the fresh target. It yields a literal restriction `a,b,Ewin` with all coordinate functions/inverses unchanged, exact whole-K source cover and full-lens half-plane read. Derive current start frontier avoidance and singleton incidence by `a.source ⊆ a₀.source ⊆ U₀`. `Ewin.target ⊆ W` follows by `Ewin.target ⊆ M.target ⊆ Aw.target ⊆ W`. The old comparison application `NativeWhitneySelectedCapFingerCore.lean:41–144` is the exact assembly template, with Steps 1 and 4 as the new parts.

FreshArc's environment has 1,720 paths and already supplies every direct module above except `NativePipingCurrentCapExitCore` and its own target/literal. Preserve the entire path sequence, prepend the new packet's two paths and append only `actual_native_piping_current_cap_exit/{objects,source}`. Read-only lookup verified that all direct imports of the current-exit packet resolve to the same objects as its accepted environment with this addition. Keep existing explicit aliases and finite 240s/8GiB/8M guards.

The achieved `W` is exactly the complement of the old and terminal moving images. It implies no exclusion of the old arbitrary `Q`, marked torus `Qt`, or whole sphere. The fixed fresh arc is used as given. A second pure local cap move protecting `Qw` can consume this matched window and its exact current start isolation. A second move protecting the original `Q ∪ Qt` needs genuinely new avoidance/detour evidence. No finite repetition or full theorem follows from the window.

## Actual dispatch and exclusive ownership

Root desktop Codex is the actual raw/full-literal/Core author in /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_qt_cap_finger_current_matched_window. This is the next exact original consumer, not a historical READY revival. Parent fresh-arc is actually compiled/gated and source-integrated: Cb516417667a3536da58d56cd667ae9698015e0e2 / I745431f55fb5eacea50193691199663f20671be3, V a26a259054295e6e14e1bbaf76e6db5ba199d5b9aff8afdefe7148268e452984. Six final zero modules, scoped independent source review PASS; no independent rebuild. Do not rewrite parent.

Freeze OriginalQtCapFingerCurrentMatchedWindowTarget and independently expanded OriginalQtCapFingerCurrentMatchedWindowLiteral, exact originalQtCapFingerCurrentMatchedWindowTarget. Raw may use the existing nativeWholeArcTubeRead; full literal must expand that accepted read, retaining the entire prior original raw/full literal byte-equivalent apart from the new per-SAME-gamma appendage. No new input. Both official builds and independent raw source review before Core. Commands from codex-desk: python3 research/git_codex/actual_original_qt_cap_finger_current_matched_window/environment/build.py MODULE. Preserve all parent environment provider order; new own objects/source then full predecessor list, append only accepted CurrentCapExit objects/source. No shadowing same-name existing module. Root sole Git committer; no public push.

Actual author/gate helper leases must be registered before writing their disjoint files. No old CLI/Claude/DeepSeek queue revival. All checkpoints and WIP immutable/preserved. Every official attempt retained with finite240s8GiB8M; all-owned standard3/safety/actual dependency closure/exact target and fully expanded original consumer/supplier provenance/source-snapshot-env-object-log bindings. No sorry/admit/sorryAx/new mathematical axiom/unsafe. Do not infer original theorem completion from local gate. Independent source review is distinct from independent compilation.
