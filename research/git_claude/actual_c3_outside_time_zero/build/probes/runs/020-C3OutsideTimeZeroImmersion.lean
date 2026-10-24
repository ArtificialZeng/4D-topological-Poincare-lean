import C3OutsideTimeZeroReadout
import ThirdCoreNativeTransverse

/-! # Second target proof: the native smooth immersion of the plane parameter, retaining both original pieces

- **The map.** `g = (lChartDiffeo (ieFamily T v) outsideSeamIndex) ∘ seamQ`, where `lChartDiffeo` is the SAME original
  chart as a genuine `PartialDiffeomorph`.
- **Smoothness.** `seamQ (d, τ) = (τ + d i, 0)` is real-linear, hence `C^∞`. The chart is smooth on its open source,
  which contains `seamQ (box)` (`seamQ_mem`).
- **Rank.** The `mfderiv` of the chart is injective by root's `chart_derivative_injective`. The derivative of `seamQ`
  is injective because the real-linear `P (z, w) = (Im z, Re z)` satisfies `P ∘ seamQ = id`.
- **Both ORIGINAL pieces are retained.** `lChartDiffeo_apply` turns `g x` into the literal chart value
  `fMap ⟨seamQ x, _⟩`, so the first target's child and parent equalities hold for the SAME `g`. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3OutsideTimeZero
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (normalRadius)
open ManifoldRelativeImmersion (JFour ICoord)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (eArg)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

theorem seamQ_contDiff : ContDiff ℝ ∞ seamQ := by
  have h : seamQ = fun x : ℝ × ℝ => ((x.2 : ℂ) + (x.1 : ℂ) * Complex.I, (0 : ℂ)) := by
    funext x
    apply Prod.ext
    · apply Complex.ext <;> simp [seamQ]
    · rfl
  rw [h]
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).prodMk contDiff_const

/-- The real-linear left inverse of `seamQ`. -/
def seamP : (ℂ × ℂ) →L[ℝ] (ℝ × ℝ) :=
  (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

theorem seamP_seamQ : (seamP ∘ seamQ) = id := by
  funext x
  rfl

theorem fderiv_seamQ_injective (x : ℝ × ℝ) : Injective (fderiv ℝ seamQ x) := by
  have hQd : DifferentiableAt ℝ seamQ x := seamQ_contDiff.differentiable (by simp) x
  have hcomp : seamP.comp (fderiv ℝ seamQ x) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [← seamP.fderiv, ← fderiv_comp x seamP.differentiableAt hQd, seamP_seamQ, fderiv_id]
  intro a b hab
  have ha := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L a) hcomp
  have hb := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L b) hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
  rw [← ha, ← hb, hab]

/-- **The second target holds.** -/
theorem outsideSeamImmersionTarget_holds : outsideSeamImmersionTarget := by
  intro T w
  letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := ThreeStageSmoothAtlas.lIsManifold (ieFamily T (T.children 1 w).1)
  let φ := ThreeStageSmoothAtlas.lChartDiffeo (ieFamily T (T.children 1 w).1) (outsideSeamIndex T w)
  have hsrc : φ.source = fSrc T (T.children 1 w).1 (outsideSeamIndex T w) :=
    ThreeStageSmoothAtlas.lChartDiffeo_source (ieFamily T (T.children 1 w).1) (outsideSeamIndex T w)
  have happly : ∀ x (hm : seamQ x ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w)),
      φ.toPartialEquiv (seamQ x) = fMap T (T.children 1 w).1 (outsideSeamIndex T w) ⟨seamQ x, hm⟩ :=
    fun x hm => ThreeStageSmoothAtlas.lChartDiffeo_apply (ieFamily T (T.children 1 w).1) (outsideSeamIndex T w) _ hm
  refine ⟨φ.toPartialEquiv ∘ seamQ, fun x _ => rfl, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : seamQ x ∈ φ.source := by rw [hsrc]; exact seamQ_mem T w hx
    have hφ : ContMDiffAt ICoord JFour ∞ φ.toPartialEquiv (seamQ x) :=
      φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hx0)
    have hQ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ICoord ∞ seamQ x := seamQ_contDiff.contMDiff.contMDiffAt
    have hφd := hφ.mdifferentiableAt (by simp)
    have hQd := hQ.mdifferentiableAt (by simp)
    refine ⟨hφ.comp x hQ, hφd.comp x hQd, ?_⟩
    rw [mfderiv_comp x hφd hQd, mfderiv_eq_fderiv]
    exact (ActualThirdCoreTrack.chart_derivative_injective φ hx0).comp (fderiv_seamQ_injective x)
  · intro x hx hd
    obtain ⟨hm, hc, -⟩ := outsideSeamReadoutTarget_holds T w x hx
    obtain ⟨hz, he⟩ := hc hd
    exact ⟨hz, (happly x hm).trans he⟩
  · intro x hx hd
    obtain ⟨hm, -, hp⟩ := outsideSeamReadoutTarget_holds T w x hx
    obtain ⟨h0, h1, he⟩ := hp hd
    exact ⟨h0, h1, (happly x hm).trans he⟩

/-- **The zero branch keeps the actual `track_zero_seam`.** At `d = 0` the chart value is the time-zero ORIGINAL
track, which by the original `track_zero_seam` IS the ORIGINAL child core on its boundary circle. -/
theorem zero_branch_track_zero_seam (T : LevelTree) (w : Vertex T 2) {x : ℝ × ℝ} (hx : x ∈ outsideBox) (hd : x.1 = 0)
    (hm : seamQ x ∈ fSrc T (T.children 1 w).1 (outsideSeamIndex T w)) :
    ThreeStageSmoothAtlas.Incoming.fVal T (T.children 1 w).1 (fMap T (T.children 1 w).1 (outsideSeamIndex T w) ⟨seamQ x, hm⟩) =
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w)
        ⟨(FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
            ((x.2 : ℝ) : DifferentialGeometry.Topology.loopCircle),
          sphere_subset_closedBall ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
            ((x.2 : ℝ) : DifferentialGeometry.Topology.loopCircle)).2⟩) := by
  obtain ⟨h0, h1, he⟩ := parent_readout T w hx hm hd.le
  rw [he, ActualTruncatedThirdCoreIncidence.truncC3Map_inr]
  have ht : (⟨-x.1 / normalRadius, h0⟩ : I) = 0 := Subtype.ext (by
    change -x.1 / normalRadius = 0
    rw [hd, neg_zero, zero_div])
  change ActualThirdCoreTrack.thirdCoreTrack T w ⟨-x.1 / normalRadius, h0⟩
    ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm
      ((x.2 : ℝ) : DifferentialGeometry.Topology.loopCircle)) = _
  rw [ht]
  exact ActualTruncatedThirdCoreIncidence.track_zero_seam T w _

theorem outsideSeamImmersion_exact : outsideSeamImmersionTarget :=
  outsideSeamImmersionExactRaw outsideSeamImmersionTarget_holds

end Poincare4D.ActualC3OutsideTimeZero
#print axioms Poincare4D.ActualC3OutsideTimeZero.outsideSeamImmersionTarget_holds
#print axioms Poincare4D.ActualC3OutsideTimeZero.zero_branch_track_zero_seam
