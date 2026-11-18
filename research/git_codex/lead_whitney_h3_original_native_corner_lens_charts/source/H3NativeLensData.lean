import H3NativeLensChartRestriction

noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualSmoothMorseNormalProducts (E2)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamTime)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open Poincare4D.H3.OriginalCorner (IFour Four)

namespace Poincare4D.H3.OriginalNativeLens

def realAxis : ℝ →L[ℝ] E2 :=
  realPlaneCoordinates.toContinuousLinearMap.comp Complex.ofRealCLM

theorem realAxis_ne (h : realAxis 1 = 0) : False := by
  have h' : realPlaneCoordinates (1 : ℂ) = realPlaneCoordinates 0 := by
    simpa [realAxis] using h
  exact one_ne_zero (realPlaneCoordinates.injective h')

theorem real_square_to_polydisk {r : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r) :
    ((p.1 : ℂ), (p.2 : ℂ)) ∈ polydisk r := by
  exact ⟨by simpa [mem_ball, dist_zero_right, Complex.norm_real] using hp.1,
    by simpa [mem_ball, dist_zero_right, Complex.norm_real] using hp.2⟩

/-- The supplier's corner data from the actual inverse chart on the restricted
polydisk. Both axes use signed parameters. -/
def nativeCornerOfPolydisk {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (old : PartialDiffeomorph IFour JFour Four X ∞) {oldRadius r : ℝ}
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ} {rev : Bool}
    (hr : 0 < r) (hsmall : r ≤ 1/8) (hle : r ≤ oldRadius)
    (hsub : polydisk r ⊆ old.source)
    (hAxes : ∀ z ∈ polydisk r,
      (old z ∈ range S ↔ z.2 = 0) ∧
      (old z ∈ g '' closedBall (0 : ℂ) R ↔ z.1 = 0))
    (hd : ∀ t ∈ ball (0 : ℝ) r, S (Γ (seamTime rev t)) = old ((t : ℂ), 0))
    (ha : ∀ t ∈ ball (0 : ℝ) r, g (Δ (seamTime rev t)) = old (0, (t : ℂ))) :
    NativeCorner old oldRadius S g R Γ Δ rev := by
  let c := lensChart old hsub
  let α := originalPairCornerAlpha S Γ rev c
  let β := originalPairCornerBeta g Δ rev c
  let H := originalPairCornerMap S g Γ Δ rev c
  have hs := lensChart_source old hsub
  have hrw {z : Four} (hz : z ∈ polydisk r) := lensChart_read old hsub hz
  have hα : EqOn α realAxis (ball (0 : ℝ) r) := by
    intro t ht
    have hz := real_square_to_polydisk
      (show (t,0) ∈ ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r from ⟨ht,mem_ball_self hr⟩)
    change (c (S (Γ (seamTime rev t)))).2 = realAxis t
    rw [hd t ht, show c ((old ((t : ℂ), 0))) = _ from hrw (by simpa using hz)]
    rfl
  have hβ : EqOn β realAxis (ball (0 : ℝ) r) := by
    intro t ht
    have hz := real_square_to_polydisk
      (show (0,t) ∈ ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r from ⟨mem_ball_self hr,ht⟩)
    change (c (g (Δ (seamTime rev t)))).1 = realAxis t
    rw [ha t ht, show c ((old (0, (t : ℂ)))) = _ from hrw (by simpa using hz)]
    rfl
  have hMap : EqOn H (fun p : ℝ × ℝ => old ((p.1 : ℂ), (p.2 : ℂ)))
      (ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r) := by
    intro p hp
    change c.symm (β p.2, α p.1) = _
    rw [hβ hp.2, hα hp.1, lensChart_inv]
    exact congrArg old (swappedCoordinates.symm_apply_apply ((p.1 : ℂ), (p.2 : ℂ)))
  refine ⟨⟨c,r,hr,hsmall,?_,?_,?_,?_,?_,?_,?_⟩,hle,hs,lensChart_target old hsub,
    lensChart_apply old hsub,lensChart_inv old hsub,hMap⟩
  · intro x hx
    change x ∈ (lensChart old hsub).source at hx
    rw [hs] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    change (old z ∈ range S ↔ (lensChart old hsub (old z)).1 = 0) ∧
      (old z ∈ g '' closedBall (0 : ℂ) R ↔ (lensChart old hsub (old z)).2 = 0)
    rw [hrw hz, (hAxes z hz).1, (hAxes z hz).2]
    change (z.2 = 0 ↔ realPlaneCoordinates z.2 = 0) ∧
      (z.1 = 0 ↔ realPlaneCoordinates z.1 = 0)
    simp
  · exact realAxis.contDiff.contDiffOn.congr hα
  · exact realAxis.contDiff.contDiffOn.congr hβ
  · intro t ht
    have hm := isOpen_ball.mem_nhds ht
    change fderiv ℝ α t 1 ≠ 0 ∧ fderiv ℝ β t 1 ≠ 0
    rw [(hα.eventuallyEq_of_mem hm).fderiv_eq, (hβ.eventuallyEq_of_mem hm).fderiv_eq,
      realAxis.fderiv]
    exact ⟨realAxis_ne,realAxis_ne⟩
  · intro t ht
    have ht₀ : (t,0) ∈ ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r := ⟨ht,mem_ball_self hr⟩
    have ht₁ : (0,t) ∈ ball (0 : ℝ) r ×ˢ ball (0 : ℝ) r := ⟨mem_ball_self hr,ht⟩
    exact ⟨(hMap ht₀).trans (by simpa using (hd t ht).symm),
      (hMap ht₁).trans (by simpa using (ha t ht).symm)⟩
  · have hlin : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1 : ℂ), (p.2 : ℂ))) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)
    exact (old.contMDiffOn.comp hlin.contMDiff.contMDiffOn
      (fun _ hp => hsub (real_square_to_polydisk hp))).congr hMap
  · intro p hp
    have hz := real_square_to_polydisk hp
    change H p ∈ (lensChart old hsub).source ∧
      lensChart old hsub (H p) = (β p.2, α p.1)
    rw [hMap hp, hs, hrw hz, hβ hp.2, hα hp.1]
    exact ⟨⟨_,hz,rfl⟩,rfl⟩

end Poincare4D.H3.OriginalNativeLens
