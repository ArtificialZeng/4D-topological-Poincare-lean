import ARCActualConnectorAxial

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {A : ArcRequest X}

/-- A smooth real parameter with values in the prescribed open set and
with the identity germ at every point of the closed interval. -/
theorem smooth_clip_interval {L : ℝ} (hL : 0 < L) {V : Set ℝ} (hV : IsOpen V)
    (hIV : Icc 0 L ⊆ V) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s, σ s ∈ V) ∧
      ∀ s ∈ Icc 0 L, σ =ᶠ[𝓝 s] id := by
  obtain ⟨r₀,hr₀,h₀⟩ := Metric.isOpen_iff.mp hV 0 (hIV ⟨le_rfl,hL.le⟩)
  obtain ⟨r₁,hr₁,h₁⟩ := Metric.isOpen_iff.mp hV L (hIV ⟨hL.le,le_rfl⟩)
  let η := min r₀ r₁ / 2
  have hη : 0 < η := half_pos (lt_min hr₀ hr₁)
  have hη₀ : η < r₀ := by dsimp [η]; linarith [min_le_left r₀ r₁]
  have hη₁ : η < r₁ := by dsimp [η]; linarith [min_le_right r₀ r₁]
  have hwide : Ioo (-η) (L+η) ⊆ V := by
    intro s hs
    by_cases hlo : s < 0
    · apply h₀
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_neg hlo]
      linarith [hs.1]
    by_cases hhi : L < s
    · apply h₁
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hhi)]
      linarith [hs.2]
    exact hIV ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩
  let b : ContDiffBump (L/2) :=
    ⟨L/2+η/4,L/2+η/2,by linarith,by linarith⟩
  let σ (s : ℝ) := L/2 + b s * (s-L/2)
  refine ⟨σ,contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro s
    apply hwide
    have hclose : |σ s - L/2| < L/2+η/2 := by
      by_cases hs : |s-L/2| < L/2+η/2
      · have hb := mul_le_mul_of_nonneg_right (b.le_one (x := s)) (abs_nonneg (s-L/2))
        rw [one_mul] at hb
        dsimp [σ]
        rw [add_sub_cancel_left,abs_mul,abs_of_nonneg b.nonneg]
        exact hb.trans_lt hs
      · have hz : b s = 0 := b.zero_of_le_dist (by simpa [b,Real.dist_eq] using le_of_not_gt hs)
        simp [σ,hz,show 0 < L/2+η/2 by linarith]
    exact ⟨by linarith [(abs_lt.mp hclose).1],by linarith [(abs_lt.mp hclose).2]⟩
  · intro s hs
    have hb : s ∈ ball (L/2) b.rIn := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by dsimp [b]; linarith [hs.1],by dsimp [b]; linarith [hs.2]⟩
    filter_upwards [isOpen_ball.mem_nhds hb] with t ht
    have ho : b t = 1 := b.one_of_mem_closedBall (ball_subset_closedBall ht)
    simp [σ,ho]

def connectorDepth (L : ℝ) (x : Disk 1) : ℝ :=
  L/2 + (-L/2) * connectorCoord x

theorem connectorDepth_formula (L : ℝ) (x : Disk 1) :
    connectorDepth L x = L*(1-connectorCoord x)/2 := by
  unfold connectorDepth
  ring

theorem connectorDepth_hasFDerivAt (L : ℝ) (x : Disk 1) :
    HasFDerivAt (connectorDepth L) ((-L/2) • connectorCoord) x :=
  (connectorCoord.hasFDerivAt.const_smul (-L/2)).const_add (L/2)

theorem connectorDepth_contDiff (L : ℝ) : ContDiff ℝ ∞ (connectorDepth L) :=
  contDiff_const.add (contDiff_const.mul connectorCoord.contDiff)

theorem connectorDepth_injective {L : ℝ} (hL : 0 < L) : Injective (connectorDepth L) := by
  intro x y h
  apply connectorCoord_injective
  apply mul_left_cancel₀ (show -L/2 ≠ 0 by linarith)
  exact add_left_cancel h

theorem connectorDepth_mem_Icc (A : ArcRequest X) {L : ℝ} (hL : 0 < L)
    {x : Disk 1} (hx : x ∈ coreDom A.placement 1) : connectorDepth L x ∈ Icc 0 L := by
  rw [connectorDepth_formula]
  have h := connectorCoord_mem_Icc A hx
  constructor
  · exact div_nonneg (mul_nonneg hL.le (sub_nonneg.mpr h.2)) (by norm_num)
  · have hle := mul_le_mul_of_nonneg_left (show 1-connectorCoord x ≤ 2 by linarith [h.1]) hL.le
    linarith

theorem connectorDepth_left (L : ℝ) : connectorDepth L left = L := by
  rw [connectorDepth_formula]
  change L * (1-connectorCoord (EuclideanSpace.single 0 (-1))) / 2 = L
  rw [connectorCoord_single]
  ring

theorem connectorDepth_right (L : ℝ) : connectorDepth L right = 0 := by
  rw [connectorDepth_formula]
  change L * (1-connectorCoord (EuclideanSpace.single 0 1)) / 2 = 0
  simp

theorem connectorDepth_straight (L t : ℝ) :
    connectorDepth L (EuclideanSpace.single 0 t) = L-L/2*(t+1) := by
  rw [connectorDepth_formula,connectorCoord_single]
  ring

end Poincare4D.H1.Handle.H1I2.ARCTransport
