import PositiveCylinderOutside
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPositiveTimeCylinderCover
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane ICoord JFour)

def paramRect (ε a b : ℝ) : Set ℂ := {z | z.re ∈ Icc ε t₁ ∧ z.im ∈ Icc a b}

theorem paramRect_compact (ε a b : ℝ) : IsCompact (paramRect ε a b) :=
  isCompact_Icc.reProdIm isCompact_Icc

theorem paramRect_time {ε a b : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ paramRect ε a b) :
    0 < z.re ∧ z.re < 1 ∧ z.re ∈ I ∧ z.re ≤ t₁ := by
  have h0 := hε.trans_le hz.1.1
  have h1 : z.re < 1 := by have := hz.1.2; norm_num [t₁] at this; linarith
  exact ⟨h0,h1,⟨h0.le,h1.le⟩,hz.1.2⟩

/-- Actual original outside CLOSED half-circle, with port endpoints included. -/
theorem outside_compact_cover (T : LevelTree) (w : Vertex T 2) (ε : ℝ) (hε : 0 < ε) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ n : ℕ, ∃ e : Fin n → ℂ → ieSet T (T.children 1 w).1, ∃ L : Fin n → Set ℂ,
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      ∀ x ∈ paramRect ε (1/2) 1, paramTrack T w x ∈ ⋃ i, e i '' L i := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  apply finite_of_charts (ieSet T (T.children 1 w).1) (paramTrack T w)
    (outsideCoord T w) (outsideCoord_smooth T w) _ (paramRect_compact ε (1/2) 1)
  intro x hx
  obtain ⟨ht0,ht1,ht,hc⟩ := paramRect_time hε hx
  obtain ⟨o,ho,hq⟩ := outside_realization T w ⟨x.re,ht⟩ x.im hx.2
  have hb := outside_bounds T w ⟨x.re,ht⟩ x.im hx.2 ht0
  change ‖(outsideCoord T w x).1‖ < _ ∧ ‖(outsideCoord T w x).2‖ < _ at hb
  have hq' : ((o.1 : ℂ),(o.2 : ℂ)) = outsideCoord T w x := hq
  obtain ⟨j,hj⟩ := outside_has_block_chart (T.sign 1 (T.children 1 w).1) o
    (hq' ▸ hb).1 (hq' ▸ hb).2
  have hj' : outsideCoord T w x ∈ blockSrc j := hq' ▸ hj
  have hm : outsideCoord T w x ∈ wSrc T (T.children 1 w).1 j :=
    (outside_wSrc T w ⟨x.re,ht⟩ x.im hx.2 ht1 j hj').1
  let idx : FIndex T (T.children 1 w).1 :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨j,⟨outsideCoord T w x,hm⟩⟩)))
  let φ := lChartDiffeo (ieFamily T (T.children 1 w).1) idx
  refine ⟨φ,?_,?_⟩
  · rw [lChartDiffeo_source]
    exact hm
  · intro y hy hys
    have hym : outsideCoord T w y ∈ wSrc T (T.children 1 w).1 j := by
      rwa [lChartDiffeo_source] at hys
    obtain ⟨hy0,hy1,hyt,hyc⟩ := paramRect_time hε hy
    rw [paramTrack_eq T w y hyt hyc]
    rw [lChartDiffeo_apply (ieFamily T (T.children 1 w).1) idx _ hym]
    apply Subtype.ext
    apply Subtype.ext
    exact (outside_wSrc T w ⟨y.re,hyt⟩ y.im hy.2 hy1 j (wSrc_sub T _ j hym)).2
end Poincare4D.ActualPositiveTimeCylinderCover
#print axioms Poincare4D.ActualPositiveTimeCylinderCover.outside_compact_cover
