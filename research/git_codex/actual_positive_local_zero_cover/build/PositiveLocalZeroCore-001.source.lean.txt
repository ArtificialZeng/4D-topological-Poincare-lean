import PositiveLocalZeroReadout

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPositiveLocalZeroCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualChildBoundaryPieceCover (crossIndex)

/-- The compact actual chart-coordinate image supplies finite globally smooth planes.
No smoothness of `coord`, `Q`, or the original track is an assumption. -/
theorem positiveLocalZeroCoverTarget_holds : positiveLocalZeroCoverTarget := by
  intro T _hT w hk τ₀ hτ₀
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let c : LCentre T w := ⟨(τ₀,0), hτ₀, by simpa using seamDelta_pos T w⟩
  let idx := crossIndex T w c
  have ho : IsOpen (Q ⁻¹' fSrc T (T.children 1 w).1 idx) :=
    ((ieFamily T (T.children 1 w).1).isOpen_src idx).preimage continuous_Q
  have hc : Q (0,τ₀) ∈ fSrc T (T.children 1 w).1 idx := by
    rw [Q_zero]
    exact centre_mem c
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho (0,τ₀) hc
  let δ : ℝ := min (ε/2) (min (1/8) (min (τ₀/2) ((1/2-τ₀)/2)))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by norm_num) (lt_min (by linarith [hτ₀.1]) (by linarith [hτ₀.2])))
  have hδε : δ ≤ ε/2 := min_le_left _ _
  have hδ8 : δ ≤ 1/8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδa : δ ≤ τ₀/2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδb : δ ≤ (1/2-τ₀)/2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδt : δ < t₁ := by norm_num [t₁]; linarith
  have hδτ : δ < τ₀ := by linarith [hτ₀.1]
  have hτδ : τ₀+δ < 1/2 := by linarith [hτ₀.2]
  let C : Set (ℝ × ℝ) := Icc (0 : ℝ) δ ×ˢ Icc (τ₀-δ) (τ₀+δ)
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hrect (x : ℝ × ℝ) (hx : x ∈ C) : Q x ∈ fSrc T (T.children 1 w).1 idx := by
    apply hball
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    apply max_lt
    · rw [sub_zero, abs_of_nonneg hx.1.1]
      linarith [hx.1.2]
    · have hangle : |x.2-τ₀| ≤ δ := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
      linarith
  let K : Set ℂ := coord '' C
  have hK : IsCompact K := hC.image continuous_coord
  let g : ℂ → Ambient := fun z => (z,0)
  have hg : ContDiff ℝ ∞ g := contDiff_id.prodMk contDiff_const
  have hKg (z : ℂ) (hz : z ∈ K) : g z ∈ fSrc T (T.children 1 w).1 idx := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact hrect x hx
  obtain ⟨n,e,L,he,hL,hcover,_⟩ :=
    ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds T (T.children 1 w).1 idx g hg K hK hKg
  refine ⟨δ,hδ,hδt,hδτ,hτδ,n,e,L,he,hL,?_⟩
  intro t htδ τ hτδ ht
  have ha := abs_le.mp hτδ
  have hτ : τ ∈ Ioo (0 : ℝ) (1/2) := ⟨by linarith, by linarith⟩
  have hx : ((t : ℝ),τ) ∈ C := ⟨⟨t.2.1,htδ⟩, by constructor <;> linarith⟩
  have hq : coord ((t : ℝ),τ) ∈ K := ⟨_,hx,rfl⟩
  have hm : Q ((t : ℝ),τ) ∈ fSrc T (T.children 1 w).1 idx := hrect _ hx
  obtain ⟨i,hi,hei⟩ := hcover (coord ((t : ℝ),τ)) hq hm
  refine mem_iUnion.mpr ⟨i,coord ((t : ℝ),τ),hi,?_⟩
  exact hei.trans (original_readout T w hk c t τ hτ ht hm)
end Poincare4D.ActualPositiveLocalZeroCover
