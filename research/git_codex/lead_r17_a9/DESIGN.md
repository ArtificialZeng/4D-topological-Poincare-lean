# LEAD-R17-A9 — T1 Design: `A9Y.SeamRead` and R2 Supplier

## 1. What `smoothStageTarget_holds_nov18` actually constructs

Tracing `Poincare4D.ParentCollarLead.smoothStageTarget_holds_nov18`
(`lead_a2_nov18_smooth_stage/source/Nov18SmoothStageClosed.lean:30`):

1. `pcollA2CertifiedTargetR2_holds_nov18 : pcollA2CertifiedTargetR2` supplies, for every parent block `(n, sign, k, N)`
   and width bound `ε₀ > 0`, a certified extended parent collar `P : ParentCollarR2 sign k N` with:
   - `0 < P.ε < s.delta`, `s.delta + P.ε ≤ 1/16`,
   - `0 < P.η₀ ≤ 1/32`,
   - profile `P.lam` satisfying `P.lam r = 0` for all `r ≤ s.delta`,
   - explicit parent-side map `P.G : ℂ × ℂ → FiniteKinkPlumbing.Space sign` pinned by `P.trace` (depth 0),
     `P.outside_formula` (`1/2 ≤ τ ≤ 1`), `P.local_formula` (`η₀ ≤ τ ≤ 1/2 - η₀`), and `P.cone_formula`
     (`0 ≤ jSide j * (τ - jTau j) < η₀`), plus periodicity `P.periodic`.
2. `SBA5.R4.parentCompatibilityTargetR4_holds : ParentCompatibilityTargetR4` (`SBA5R4Close3.lean:17`) builds the
   compatible parent piece charts against `B := SBA5.baseOfA1Certified T m SBase.a1_holds : StageBase T m`.
3. `SBA5.R4.stageBase_of_A2certified_and_parentR4` (`SBA5R4Assembly.lean:8`) assembles, for every seam
   `s : SmoothStageLead.SeamIndex T m`, a `SeamCollar B s` via `SBA5.assembleCollarR2 B s (SBA5.R3.concreteHalves s P) …`
   whose collar map is `C.Γ = SBA5.R2.glued s (SBA5.R3.concreteHalves s P)`.
4. `SSRimRounding.roundedSeam C : RoundedSeam B s` (`SSRimRounding.lean:171`) covers the closed seam `s` by:
   - interior crossing charts `(SSLeafCrossing.crossingPatch C τ).half` (`τ : ℝ`), with open domain
     `crossingSrc C τ = {q : ℂ × ℂ | |q.1.im| < P.ε ∧ ‖q.2‖ < s.delta ∧ |q.1.re - τ| < 1/4}` and map `q ↦ C.Γ q`,
   - rim charts `rimChart C τ θ` for `‖q.2‖ = s.delta`.
5. `SmoothStageLead.smoothStageOf B R : SmoothStage T m` (`SmoothStageReduction.lean:116`) forms the manifold atlas as
   the union of canonical block charts, `B.chart`, and `(R s).chart`. Every `(crossingPatch C τ).half` lies in this atlas
   as `atlasChart B R (Sum.inr (Sum.inr ⟨s, Sum.inl τ⟩))`, so `AmbientPatch.diffeoOf` yields a genuine
   `PartialDiffeomorph 𝓘(ℝ, FourSpace) (𝓡∂ 4) FourSpace (Stage T m) ∞` into `S` whose source is `crossingSrc C τ` and
   whose application is `q ↦ C.Γ q`.

Because `‖q.2‖ < s.delta` throughout `crossingSrc C τ`, we have `P.lam ‖q.2‖ = 0` everywhere on `crossingSrc C τ`.
Hence for `q.1.im < 0`, `regDepth P.lam (-q.1.im) q.2 = -q.1.im`:
- `collarRealR (sign k) P.lam (toCollar q) = ThreeStageSmoothAtlas.collarReal (sign k) ((q.1.re, q.2), -q.1.im)`
- `jPolarR2 (sign k) j P.lam P.η₀ q = ThreeStageSmoothAtlas.jPolar (sign k) j q`.
No choice of `P.lam` enters the crossing-chart read at all.

## 2. The certificate `A9Y.SeamRead`

For arbitrary `T : LevelTree`, `m : ℕ` (both signs of every kink, every depth `d < m`, every vertex `w` and port index):

```lean
def crossingDomain (δ ε τ : ℝ) : Set FourSpace :=
  {q : FourSpace | |q.1.im| < ε ∧ ‖q.2‖ < δ ∧ |q.1.re - τ| < 1 / 4}

def SeamRead {T : LevelTree} {m : ℕ} (S : SmoothStage T m) : Prop :=
  letI := S.charts
  ∀ s : SmoothStageLead.SeamIndex T m,
    ∃ (ε η₀ : ℝ) (Γ : FourSpace → Stage T m),
      0 < ε ∧ ε < s.delta ∧ 0 < η₀ ∧ η₀ ≤ 1 / 32 ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → Γ (q.1 + 1, q.2) = Γ q) ∧
      (∀ τ : ℝ, ∃ φ : PartialDiffeomorph 𝓘(ℝ, FourSpace) (𝓡∂ 4) FourSpace (Stage T m) ∞,
        φ.source = crossingDomain s.delta ε τ ∧ ∀ q ∈ φ.source, φ q = Γ q) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im = 0 →
        ∃ a : FiniteKinkPorts.OuterTorus s.count,
          a.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm (q.1.re : loopCircle) ∧
          (a.2 : ℂ) = (normalRadius / s.delta) • q.2 ∧ Γ q = s.childMark a) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → 0 < q.1.im →
        ∃ o : FiniteKinkPorts.Outside s.count,
          ((o.1 : ℂ), (o.2 : ℂ)) = SmoothStageLead.childCoord s.count s.twist s.delta q ∧
          Γ q = blockIn T m (s.d + 1) s.hd s.w (FiniteKinkPlumbing.outsideInclusion (T.sign (s.d + 1) s.w) o)) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im < 0 → 1 / 2 ≤ q.1.re → q.1.re ≤ 1 →
        ∃ o : FiniteKinkPorts.Outside (T.kinkCount s.d s.parent),
          ((o.1 : ℂ), (o.2 : ℂ)) = ThreeStageSmoothAtlas.parentCoord (T.sign s.d s.parent) s.port q ∧
          Γ q = blockIn T m s.d (le_of_lt s.hd) s.parent
            (FiniteKinkPlumbing.outsideInclusion (T.sign s.d s.parent) o)) ∧
      (∀ q : FourSpace, |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im < 0 → η₀ ≤ q.1.re → q.1.re ≤ 1 / 2 - η₀ →
        ∃ h : ThreeStageSmoothAtlas.collarReal (T.sign s.d s.parent s.port) ((q.1.re, q.2), -q.1.im) ∈
            KinkyPlumbing.closedCrossSet normalRadius portRadius,
          Γ q = blockIn T m s.d (le_of_lt s.hd) s.parent
            (FiniteKinkPlumbing.localInclusion (T.sign s.d s.parent) s.port
              ((KinkyPlumbing.closedPlumbingHomeomorph (T.sign s.d s.parent s.port)
                (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩))) ∧
      (∀ (j : Bool) (q : FourSpace), |q.1.im| < ε → ‖q.2‖ < s.delta → q.1.im < 0 →
        0 ≤ ThreeStageSmoothAtlas.jSide j * (q.1.re - ThreeStageSmoothAtlas.jTau j) →
        ThreeStageSmoothAtlas.jSide j * (q.1.re - ThreeStageSmoothAtlas.jTau j) < η₀ →
        ∃ h : ThreeStageSmoothAtlas.jDisk (T.sign s.d s.parent s.port)
            (FiniteKinkPorts.center (s.port, j))
            (ThreeStageSmoothAtlas.jPolar (T.sign s.d s.parent s.port) j q) ∈
            ThreeStageSmoothAtlas.cReg ((s.port, j) : FiniteKinkPorts.Label (T.kinkCount s.d s.parent)),
          Γ q = blockIn T m s.d (le_of_lt s.hd) s.parent
            (ThreeStageSmoothAtlas.cdisk (T.sign s.d s.parent) (s.port, j) ⟨_, h⟩))
```

Why every field is needed:
- The `PartialDiffeomorph` `φ` with `φ.source = crossingDomain s.delta ε τ` and `φ = Γ` supplies the actual
  two-sided smooth chart of `S` at every attaching-circle point (where `joinedCore_attaching_not_blockChart` showed no
  block chart covers).
- The seam + child clauses identify `‖z‖ ≤ r` with `q = (τ + (r - ‖z‖) i, 0)`.
- The three parent clauses (outside arc, local middle, junction cones) plus periodicity cover all `q.1.re ∈ ℝ` with
  `q.1.im < 0`, matching the exact parent-side geometry of `ParentCollarR2` with zero dependence on `P.lam`.

## 3. R2 Supplier (T2)

`A9Y.smoothStageWithSeamRead (T : LevelTree) (m : ℕ) : ∃ S : SmoothStage T m, SeamRead S`
has the exact binders of `SmoothStageLead.smoothStageTarget` and is proved directly from
`pcollA2CertifiedTargetR2_holds_nov18`, `SBA5.R4.parentCompatibilityTargetR4_holds`, `SBA5.R3.concreteHalves`,
`SBA5.assembleCollarR2`, `SSRimRounding.roundedSeam`, and `SmoothStageLead.smoothStageOf`.
It is the non-vacuity fact of `SeamRead` on every `LevelTree` and stage depth `m`.

## 4. Truth attack before T3/T4 (Rule 3.1)

Evaluating `actualExtendedCore` in the crossing chart `φ` from `SeamRead S` immediately reveals two decisive facts:

1. **Negative pin (`negativeUnaryTower`, `B = joinSupport`) — `Row3GeometryR32` is UNSATISFIABLE (`IsEmpty`).**
   Take `ℓ₀ = 3π/4` (`τ₀ ≈ 0.1342 ∈ (1/32, 1/2 - 1/32)`), `z₀ = r · eArg τ₀` on the attaching circle `‖z₀‖ = r`.
   - `z₀ ∉ joinSupport negativeUnaryPort`, so every `E : Row3GeometryR32 negativeUnaryTower S joinSupport` satisfies
     `E.core negativeUnaryPort = actualExtendedCore negativeUnaryTower negativeUnaryPort` on a neighbourhood of `z₀`.
   - For `‖z‖ ≤ r`, `φ.symm (actualExtendedCore z) = (τ + (r - ‖z‖) i, 0)` has `q.1.im ≥ 0` and `q.2 = 0`.
   - For `‖z‖ > r` (`u = r/‖z‖ < 1`, `ℓ ∈ [2π/3, 5π/6]`), `negativeMiddle_flow` gives `((u·N)·e^{iℓ}, (u·N)·e^{iℓ})`,
     which inverts `collarReal true` EXACTLY at `D = 2(1-u)N > 0`, `q.1.im = -D < 0`, `q.2.im = 0`, and
     `q.2.re = ℓ - smoothGraph D ℓ = D² · ((√((3π/2-ℓ)²+D²)+(3π/2-ℓ))⁻¹ - (√((ℓ-π/2)²+D²)+(ℓ-π/2))⁻¹)`.
     Uniformly on `ℓ ∈ [2π/3, 5π/6]` and `0 < D ≤ π/6`, `-D² ≤ q.2.re ≤ -(1/10) D²`.
   - Any `C²` (hence any `C^∞`) immersion `N = φ.symm ∘ E.core ∘ s.symm` with rank 2 at `s z₀` has `D(N.2) = 0`,
     hence `D(N.1)` bijective, hence a line `t ↦ p₀ + t v` with `d/dt (N.1.im) = 1`; then `g(t) = (N(p₀+tv)).2.re`
     vanishes for `t ≥ 0` (forcing `g'(0) = g''(0) = 0`) while `g(t) ≤ -(1/40) t²` for small `t < 0`, contradicting
     Taylor's theorem.
   - Note also: `JoinedCoreAttachingRegular` fails on both signs even on the outside arc (radial slope `-1` vs
     `-normalRadius / r` in standard coordinates).
   - Per the brief, we compile `negativePinnedR2_geometry_empty` and stop T3 for the negative sign.

2. **Positive pin (`unaryTower`, `B = joinSupport`) — NO obstruction off `joinSupport`.**
   - `collarBase false` is linear and independent of `D`, so off `joinSupport` on the attaching circle (both outside
     arc and local arc, including `ℓ = 0`, using `jWeight = 0` for `0 < D < 2 min(τ, 1/2 - τ)`), the image of
     `actualExtendedCore` in `φ` lies identically in the flat 2-plane `{q.2 = 0}`.
   - Inside `joinSupport`, `τ = 0, 1/2` at `‖z‖ = r` lie in `interior (joinSupport)` (where `Row3GeometryR32` allows
     modifying `core_track`!). Note that `joinedCore` (cont5) alone has `joinTaperWidth u = u(1-u)·joinBandWidth`,
     which is narrower than the junction cone `D/2`, so T4 will investigate whether a positive track / recharting
     closes `positivePinnedGeometryR2` in the remaining time.
