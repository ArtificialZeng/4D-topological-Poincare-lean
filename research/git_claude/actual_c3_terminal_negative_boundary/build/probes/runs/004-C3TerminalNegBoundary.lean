import C3TerminalNegBoundaryTarget

/-! # CL-RESUME-C3-TERMINAL-NEGATIVE-BOUNDARY: the proof

1. **Membership.** At `t₁ = 1/4` the first coordinate of `negativePhysical (t₁, r)` has norm `3/32`. The second has norm
   in `[3/32, 101/1024]` on `Ioo (31/256) (33/256)`. Both are nonzero and `< normalRadius = 1/8`, so root's
   `leftPortOffSpineTarget_holds` puts the shifted point in the off-spine source `wSrc` of `readoutIndex`. There is no
   membership premise, and the old `readout_explicit` (`t < 3/16`) is NOT used.
2. **Readout.** My all-`t` `negativeCornerTarget_holds` at `t = t₁` gives the ORIGINAL track as `localInclusion p`, with
   the ambient value of `p`. Root's disk-chart pattern (`diskPoint`, `diskChart_diskPoint`) then identifies the chart
   value. The chart inverse is `left_inv` of the SAME `lChartDiffeo`.
3. **One-sided derivatives.** On `Iic (1/8)` the curve is `ρ e^{i(3π/2 + r - 1/8)}` in both coordinates. On `Ici (1/8)`
   it is `(ρ e^{i3π/2}, (ρ + (1 + t₁)(r - 1/8)) e^{i3π/2})`; the two branches agree at `1/8`. With `e^{i3π/2} = -i` the
   derivatives are `(3/32, 3/32)` and `(0, -(5/4) i)`. Unique one-sided derivatives (`uniqueDiffWithinAt_Iic/Ici`) then
   exclude `DifferentiableAt`.
4. **Native curve.** If `terminalBoundary` were `MDifferentiableAt`, then so would be `φ.invFun ∘ terminalBoundary` for the
   ACTUAL chart `φ = lChartDiffeo … readoutIndex`. That composite equals `negativePhysical (t₁, ·) + readoutShift` on
   `Ioo (31/256) (33/256)`, a neighbourhood of `1/8`, which contradicts 3.
5. **Gluing.** The identity applied at `terminalSource r`. The baseline `f` is root's `originalDiskSourceTarget_holds`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3TerminalNegativeBoundary
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ActualThirdCoreTrack (thirdCoreTrack radialSource)
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold lChartDiffeo)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)
open ManifoldRelativeImmersion (JFour ICoord)
open ActualC3NegativeNativeReadout (negativePhysical readoutIndex readoutShift)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing)
open ActualC3CornerFormula (norm_real_smul_circle)

theorem t₁_eq : t₁ = 1/4 := rfl

theorem normalRadius_eq : (normalRadius : ℝ) = 1/8 := rfl

/-! ### Membership and readout -/

theorem physical_fst_norm (r : ℝ) : ‖(negativePhysical (t₁, r)).1‖ = 3/32 := by
  by_cases hr : r ≤ 1/8
  · simp only [negativePhysical, hr, ↓reduceIte]
    rw [norm_real_smul_circle _ _ (by norm_num [t₁])]
    norm_num [t₁]
  · simp only [negativePhysical, hr, ↓reduceIte]
    rw [norm_real_smul_circle _ _ (by norm_num [t₁])]
    norm_num [t₁]

theorem physical_snd_norm {r : ℝ} (hr : r ∈ Ioo (31/256 : ℝ) (33/256)) :
    3/32 ≤ ‖(negativePhysical (t₁, r)).2‖ ∧ ‖(negativePhysical (t₁, r)).2‖ ≤ 101/1024 := by
  by_cases h : r ≤ 1/8
  · simp only [negativePhysical, h, ↓reduceIte]
    rw [norm_real_smul_circle _ _ (by norm_num [t₁])]
    norm_num [t₁]
  · have h' : 1/8 < r := lt_of_not_ge h
    simp only [negativePhysical, h, ↓reduceIte]
    rw [norm_real_smul_circle _ _ (by rw [t₁_eq]; linarith)]
    rw [t₁_eq]
    constructor <;> linarith [hr.2]

/-- **Membership, with no premise**: root's off-spine criterion. -/
theorem terminal_mem (T : LevelTree) (w : Vertex T 2) (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    {r : ℝ} (hr : r ∈ Ioo (31/256 : ℝ) (33/256)) :
    negativePhysical (t₁, r) + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk) := by
  have h1 := physical_fst_norm r
  have h2 := physical_snd_norm hr
  exact ActualC3RoundingNative.leftPortOffSpineTarget_holds T (T.children 1 w).1 (T.children 1 w).2
    (negativePhysical (t₁, r))
    (norm_ne_zero_iff.mp (by rw [h1]; norm_num))
    (norm_ne_zero_iff.mp (ne_of_gt (by linarith [h2.1])))
    (by rw [h1, normalRadius_eq]; norm_num)
    (by rw [normalRadius_eq]; linarith [h2.2])

/-- The parent left-port disk chart reads the ORIGINAL track at the terminal time `t₁`. -/
theorem terminal_reads_track (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) {r : ℝ} (hr : r ∈ Ioo (31/256 : ℝ) (33/256))
    (hq : negativePhysical (t₁, r) + readoutShift T w ∈
      ThreeStageSmoothAtlas.blockSrc (some ((T.children 1 w).2, false))) :
    ThreeStageSmoothAtlas.gMap T (T.children 1 w).1 (some ((T.children 1 w).2, false)) ⟨_, hq⟩ =
      thirdCoreTrack T w ⟨t₁, t₁_mem⟩
        (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) := by
  let v := (T.children 1 w).1
  let a : Label (T.kinkCount 1 v) := ((T.children 1 w).2, false)
  obtain ⟨p, htr, hre⟩ := ActualC3NegativeCornerFormula.negativeCornerTarget_holds T w hk ⟨t₁, t₁_mem⟩ r
    (by linarith [hr.1]) (by linarith [hr.2])
  have hdp : ThreeStageSmoothAtlas.diskPoint (T.sign 1 v) a p = negativePhysical (t₁, r) + readoutShift T w := by
    unfold ThreeStageSmoothAtlas.diskPoint
    change ThreeStageSmoothAtlas.portMap (T.sign 1 v) a
        (KinkyPlumbing.closedRealization (T.sign 1 v a.1) (by norm_num : normalRadius ≤ portRadius) p) +
          (center a, 0) = _
    rw [hre]
    rfl
  have key : ∀ q : ThreeStageSmoothAtlas.diskSource a,
      (q : Ambient) = ThreeStageSmoothAtlas.diskPoint (T.sign 1 v) a p →
      ThreeStageSmoothAtlas.diskChart (T.sign 1 v) a q = FiniteKinkPlumbing.localInclusion (T.sign 1 v) a.1 p := by
    rintro ⟨q, hq'⟩ hqp
    change q = _ at hqp
    subst hqp
    exact ThreeStageSmoothAtlas.diskChart_diskPoint (T.sign 1 v) a p hq'
  change blockIn T 1 v (ThreeStageSmoothAtlas.diskChart (T.sign 1 v) a
    ⟨negativePhysical (t₁, r) + readoutShift T w, hq⟩) = _
  rw [key ⟨negativePhysical (t₁, r) + readoutShift T w, hq⟩ hdp.symm, htr]

/-- **The exact native readout and the actual chart inverse.** -/
theorem terminal_readout (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) {r : ℝ} (hr : r ∈ Ioo (31/256 : ℝ) (33/256)) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ h : negativePhysical (t₁, r) + readoutShift T w ∈ fSrc T (T.children 1 w).1 (readoutIndex T w hk),
      terminalBoundary T w r =
        fMap T (T.children 1 w).1 (readoutIndex T w hk) ⟨negativePhysical (t₁, r) + readoutShift T w, h⟩ ∧
      (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv.symm
        (terminalBoundary T w r) = negativePhysical (t₁, r) + readoutShift T w := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  have h := terminal_mem T w hk hr
  have he : terminalBoundary T w r =
      fMap T (T.children 1 w).1 (readoutIndex T w hk) ⟨negativePhysical (t₁, r) + readoutShift T w, h⟩ := by
    have hrad : radialSource (T.kinkCount 2 w) true r =
        radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r := by
      rw [hk]
    apply Subtype.ext
    apply Subtype.ext
    change thirdCoreTrack T w ⟨t₁, t₁_mem⟩ (radialSource (T.kinkCount 2 w) true r) =
      ThreeStageSmoothAtlas.gMap T (T.children 1 w).1 (some ((T.children 1 w).2, false)) ⟨_, _⟩
    rw [hrad]
    exact (terminal_reads_track T w hk hr _).symm
  refine ⟨h, he, ?_⟩
  have happ := ThreeStageSmoothAtlas.lChartDiffeo_apply (ieFamily T (T.children 1 w).1) (readoutIndex T w hk) _ h
  have hsrc : negativePhysical (t₁, r) + readoutShift T w ∈
      (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv.source := by
    rw [ThreeStageSmoothAtlas.lChartDiffeo_source]
    exact h
  rw [he, ← happ]
  exact (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv.left_inv hsrc

/-! ### One-sided derivatives -/

/-- `e^{i 3π/2} = -i`. -/
theorem exp_three_pi_div_two : ((Circle.exp (3 * Real.pi / 2) : Circle) : ℂ) = -Complex.I := by
  rw [Circle.coe_exp]
  have h : ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I + Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

theorem hasDerivAt_circle (a r : ℝ) :
    HasDerivAt (fun r : ℝ => ((Circle.exp (a + r - 1/8) : Circle) : ℂ))
      (((Circle.exp (a + r - 1/8) : Circle) : ℂ) * Complex.I) r := by
  simp only [Circle.coe_exp]
  have h : HasDerivAt (fun r : ℝ => ((a + r - 1/8 : ℝ) : ℂ) * Complex.I) (((1 : ℝ) : ℂ) * Complex.I) r :=
    (((hasDerivAt_id' r).const_add a).sub_const (1/8)).ofReal_comp.mul_const Complex.I
  convert h.cexp using 1
  push_cast
  ring

/-- The left branch, as a map defined everywhere. -/
def leftBranch (r : ℝ) : ℂ × ℂ :=
  (((1 - t₁) / 8 : ℝ) • ((Circle.exp (3 * Real.pi / 2 + r - 1/8) : Circle) : ℂ),
    ((1 - t₁) / 8 : ℝ) • ((Circle.exp (3 * Real.pi / 2 + r - 1/8) : Circle) : ℂ))

/-- The right branch, as a map defined everywhere. -/
def rightBranch (r : ℝ) : ℂ × ℂ :=
  (((1 - t₁) / 8 : ℝ) • ((Circle.exp (3 * Real.pi / 2) : Circle) : ℂ),
    ((1 - t₁) / 8 + (1 + t₁) * (r - 1/8) : ℝ) • ((Circle.exp (3 * Real.pi / 2) : Circle) : ℂ))

theorem eqOn_left : EqOn (fun r : ℝ => negativePhysical (t₁, r)) leftBranch (Iic (1/8)) := by
  intro r hr
  have hr' : r ≤ 1/8 := hr
  simp only [negativePhysical, leftBranch, hr', ↓reduceIte]

theorem eqOn_right : EqOn (fun r : ℝ => negativePhysical (t₁, r)) rightBranch (Ici (1/8)) := by
  intro r hr
  have hr' : 1/8 ≤ r := hr
  rcases hr'.eq_or_lt with h | h
  · subst h
    simp only [negativePhysical, rightBranch, le_refl, ↓reduceIte, add_sub_cancel_right, sub_self, mul_zero,
      add_zero]
  · have hn : ¬ r ≤ 1/8 := not_le.mpr h
    simp only [negativePhysical, rightBranch, hn, ↓reduceIte]

theorem leftBranch_hasDerivAt : HasDerivAt leftBranch ((3/32 : ℂ), (3/32 : ℂ)) (1/8) := by
  have hc := (hasDerivAt_circle (3 * Real.pi / 2) (1/8)).const_smul ((1 - t₁) / 8 : ℝ)
  have hv : ((1 - t₁) / 8 : ℝ) • (((Circle.exp (3 * Real.pi / 2 + 1/8 - 1/8) : Circle) : ℂ) * Complex.I) =
      (3/32 : ℂ) := by
    rw [add_sub_cancel_right, exp_three_pi_div_two, Complex.real_smul, t₁_eq, neg_mul, Complex.I_mul_I, neg_neg]
    push_cast
    norm_num
  exact (hc.prodMk hc).congr_deriv (by rw [hv])

theorem rightBranch_hasDerivAt : HasDerivAt rightBranch ((0 : ℂ), -(5/4 : ℂ) * Complex.I) (1/8) := by
  have h2 := ((((hasDerivAt_id' (1/8 : ℝ)).sub_const (1/8)).const_mul (1 + t₁)).const_add ((1 - t₁) / 8)).smul_const
    ((Circle.exp (3 * Real.pi / 2) : Circle) : ℂ)
  have h1 := hasDerivAt_const (1/8 : ℝ) (((1 - t₁) / 8 : ℝ) • ((Circle.exp (3 * Real.pi / 2) : Circle) : ℂ))
  have hv : ((1 + t₁) * 1 : ℝ) • ((Circle.exp (3 * Real.pi / 2) : Circle) : ℂ) = -(5/4 : ℂ) * Complex.I := by
    rw [exp_three_pi_div_two, Complex.real_smul, t₁_eq]
    push_cast
    ring
  exact (h1.prodMk h2).congr_deriv (by rw [hv])

/-- **Left derivative** `(3/32, 3/32)`. -/
theorem hasDerivWithinAt_left :
    HasDerivWithinAt (fun r : ℝ => negativePhysical (t₁, r)) ((3/32 : ℂ), (3/32 : ℂ)) (Iic (1/8)) (1/8) :=
  leftBranch_hasDerivAt.hasDerivWithinAt.congr_of_mem eqOn_left (mem_Iic.mpr le_rfl)

/-- **Right derivative** `(0, -(5/4) i)`. -/
theorem hasDerivWithinAt_right :
    HasDerivWithinAt (fun r : ℝ => negativePhysical (t₁, r)) ((0 : ℂ), -(5/4 : ℂ) * Complex.I) (Ici (1/8)) (1/8) :=
  rightBranch_hasDerivAt.hasDerivWithinAt.congr_of_mem eqOn_right (mem_Ici.mpr le_rfl)

/-- **The physical curve is NOT differentiable at `1/8`.** -/
theorem not_differentiableAt : ¬ DifferentiableAt ℝ (fun r : ℝ => negativePhysical (t₁, r)) (1/8) := by
  intro hd
  have e1 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic (1/8 : ℝ))
    hd.hasDerivAt.hasDerivWithinAt hasDerivWithinAt_left
  have e2 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici (1/8 : ℝ))
    hd.hasDerivAt.hasDerivWithinAt hasDerivWithinAt_right
  have h := congrArg Prod.fst (e1.symm.trans e2)
  norm_num at h

/-! ### The ORIGINAL native boundary curve -/

/-- **The ORIGINAL native boundary curve is NOT `MDifferentiableAt` at `1/8`**, through the ACTUAL chart inverse. -/
theorem boundary_not_mdifferentiableAt (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ¬ MDifferentiableAt 𝓘(ℝ, ℝ) JFour (terminalBoundary T w) (1/8) := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro hγ
  let φ := lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)
  have hr0 : (1/8 : ℝ) ∈ Ioo (31/256 : ℝ) (33/256) := ⟨by norm_num, by norm_num⟩
  obtain ⟨h0, he0, hi0⟩ := terminal_readout T w hk hr0
  have hs0 : negativePhysical (t₁, 1/8) + readoutShift T w ∈ φ.toPartialEquiv.source := by
    rw [ThreeStageSmoothAtlas.lChartDiffeo_source]
    exact h0
  have ht0 : terminalBoundary T w (1/8) ∈ φ.toPartialEquiv.target := by
    have hm := φ.toPartialEquiv.map_source hs0
    rw [ThreeStageSmoothAtlas.lChartDiffeo_apply (ieFamily T (T.children 1 w).1) (readoutIndex T w hk) _ h0,
      ← he0] at hm
    exact hm
  have hinv : MDifferentiableAt JFour ICoord φ.invFun (terminalBoundary T w (1/8)) :=
    (φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds ht0)).mdifferentiableAt (by simp)
  have hc : DifferentiableAt ℝ (φ.invFun ∘ terminalBoundary T w) (1/8) :=
    mdifferentiableAt_iff_differentiableAt.mp (hinv.comp (1/8) hγ)
  have hev : (fun r : ℝ => negativePhysical (t₁, r)) =ᶠ[𝓝 (1/8)]
      fun r => (φ.invFun ∘ terminalBoundary T w) r - readoutShift T w := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (31/256 : ℝ) < 1/8) (by norm_num : (1/8 : ℝ) < 33/256)] with r hr
    obtain ⟨-, -, hi⟩ := terminal_readout T w hk hr
    change _ = φ.toPartialEquiv.symm (terminalBoundary T w r) - readoutShift T w
    rw [hi, add_sub_cancel_right]
  exact not_differentiableAt ((hc.sub_const (readoutShift T w)).congr_of_eventuallyEq hev)

/-! ### Gluing -/

/-- **The original full gluing identity forces this boundary**, for ANY `f`. -/
theorem gluing_forces (T : LevelTree) (w : Vertex T 2) (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
    (hf : ∀ x, f (originalDiskGluing T w x) = truncC3Map T w x) (r : ℝ) :
    f (originalDiskGluing T w (terminalSource T w r)) = terminalBoundary T w r :=
  hf _

/-- **The frozen target holds.** -/
theorem terminalNegativeBoundaryTarget_holds : terminalNegativeBoundaryTarget := by
  refine ⟨fun T w hk r hr => terminal_readout T w hk hr, hasDerivWithinAt_left, hasDerivWithinAt_right,
    not_differentiableAt, fun T w hk => boundary_not_mdifferentiableAt T w hk, fun T w => ⟨?_, ?_⟩⟩
  · obtain ⟨-, -, -, f, hcont, hf, -⟩ := ActualOriginalC3TransverseAssembly.originalDiskSourceTarget_holds T w
    exact ⟨f, hcont, hf⟩
  · intro f hf
    refine ⟨gluing_forces T w f hf, fun hk => ?_⟩
    have hcomp : (fun r : ℝ => f (originalDiskGluing T w (terminalSource T w r))) = terminalBoundary T w :=
      funext (gluing_forces T w f hf)
    rw [hcomp]
    exact boundary_not_mdifferentiableAt T w hk

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem terminalNegativeBoundary_exact : terminalNegativeBoundaryTarget :=
  terminalNegativeBoundaryExactRaw terminalNegativeBoundaryTarget_holds

end Poincare4D.ActualC3TerminalNegativeBoundary
#print axioms Poincare4D.ActualC3TerminalNegativeBoundary.terminalNegativeBoundaryTarget_holds
