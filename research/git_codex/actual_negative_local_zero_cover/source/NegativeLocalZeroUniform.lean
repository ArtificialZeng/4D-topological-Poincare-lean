import NegativeLocalZeroPieces
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false
namespace Poincare4D.ActualNegativeLocalZeroCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap)
open ActualChildBoundaryPieceCover (crossIndex complexClamp complexClamp_mem complexClamp_eq complexClamp_contDiff)
open ActualNegativeCornerBlowup
open ActualTruncatedThirdCoreIncidence (t₁)
open ManifoldRelativeImmersion (IPlane JFour)

theorem rectangle_in_open (τ₀ : ℝ) (hτ₀ : τ₀∈Ioo (0:ℝ) (1/2))
    (U : Set (ℝ×ℝ)) (ho : IsOpen U) (hc : (0,τ₀)∈U) :
    ∃ δ:ℝ,0<δ ∧ δ<t₁ ∧ δ<τ₀ ∧ τ₀+δ<1/2 ∧
      ∀t τ:ℝ,0≤t→t≤δ→|τ-τ₀|≤δ→(t,τ)∈U := by
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp ho (0,τ₀) hc
  let δ:=min (ε/2) (min (1/8) (min (τ₀/2) ((1/2-τ₀)/2)))
  have hδ:0<δ := lt_min (by linarith) (lt_min (by norm_num)
    (lt_min (by linarith[hτ₀.1]) (by linarith[hτ₀.2])))
  have hδε:δ≤ε/2:=min_le_left _ _
  have hδ8:δ≤1/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hδτ:δ≤τ₀/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδτ':δ≤(1/2-τ₀)/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,hδ,by dsimp[t₁];linarith,by linarith,by linarith,?_⟩
  intro t τ ht ht' hτ
  apply hball
  rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ht]
  exact max_lt (by linarith) (by linarith)

/-- Smoothness on an actual open parameter region suffices for a global native
plane through a small compact ball. The clamp stays inside that region and chart. -/
theorem local_native_piece (T:LevelTree) (w:Vertex T 2) (idx:FIndex T (T.children 1 w).1)
    (g : ℂ → ℂ × ℂ) (hg:Continuous g) (U:Set ℂ) (hU:IsOpen U)
    (hs:∀z∈U,ContDiffAt ℝ ∞ g z) (z₀:ℂ) (hz:z₀∈U)
    (hc:g z₀∈fSrc T (T.children 1 w).1 idx) :
    letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃r:ℝ,0<r ∧ ∃e:ℂ→ieSet T (T.children 1 w).1,
      ContMDiff IPlane JFour ∞ e ∧
      ∀z∈closedBall z₀ r, ∃hm:g z∈fSrc T (T.children 1 w).1 idx,
        e z=fMap T (T.children 1 w).1 idx ⟨g z,hm⟩ := by
  letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
  letI:=lIsManifold (ieFamily T (T.children 1 w).1)
  have ho:IsOpen (U∩g ⁻¹' fSrc T (T.children 1 w).1 idx):=
    hU.inter (((ieFamily T (T.children 1 w).1).isOpen_src idx).preimage hg)
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp ho z₀ ⟨hz,hc⟩
  let G : ℂ → ℂ × ℂ:=g∘complexClamp z₀ ε hε
  have hG:ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hs _ (hball (complexClamp_mem _ _ _ z)).1).comp z (complexClamp_contDiff _ _ _).contDiffAt
  have hmem (z:ℂ):G z∈fSrc T (T.children 1 w).1 idx:=
    (hball (complexClamp_mem _ _ _ z)).2
  let φ:=lChartDiffeo (ieFamily T (T.children 1 w).1) idx
  let e:ℂ→ieSet T (T.children 1 w).1:=φ.toPartialEquiv∘G
  have he:ContMDiff IPlane JFour ∞ e := by
    intro z
    have hp:G z∈φ.toPartialEquiv.source:=by rw[lChartDiffeo_source];exact hmem z
    exact (φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hp)).comp z hG.contMDiff.contMDiffAt
  refine ⟨ε/2,by linarith,e,he,?_⟩
  intro z hz'
  have hEq:G z=g z:=by dsimp[G];rw[complexClamp_eq _ _ _ hz']
  have hm:g z∈fSrc T (T.children 1 w).1 idx:=hEq ▸ hmem z
  refine ⟨hm,?_⟩
  change φ.toPartialEquiv (G z)=_
  rw[hEq]
  exact lChartDiffeo_apply _ _ _ hm

/-- Compact angle control is essential at R=0: every quadrant angle has the
same actual seam value, so one positive radial width works for the full interval. -/
theorem corner_uniform_source (T:LevelTree) (w:Vertex T 2) (c:LCentre T w)
    (inner right:Bool)
    (hz:∀A:ℝ,blowupPlane inner right (⟨0,A⟩:ℂ)=((c.1.1:ℂ),c.1.2)) :
    ∃r:ℝ,0<r ∧ r≤Real.pi/8 ∧
      ∀R A:ℝ,0≤R→R≤r→A∈Icc (0:ℝ) (Real.pi/2)→
        blowupPlane inner right (⟨R,A⟩:ℂ)∈fSrc T (T.children 1 w).1 (crossIndex T w c) := by
  let K:Set ℂ:=(fun A:ℝ=>(⟨0,A⟩:ℂ)) '' Icc 0 (Real.pi/2)
  have hK:IsCompact K:=isCompact_Icc.image
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have ho:IsOpen ((blowupPlane inner right) ⁻¹' fSrc T (T.children 1 w).1 (crossIndex T w c)):=
    ((ieFamily T (T.children 1 w).1).isOpen_src _).preimage (blowupPlane_smooth inner right).continuous
  have hsub:K⊆(blowupPlane inner right) ⁻¹' fSrc T (T.children 1 w).1 (crossIndex T w c):=by
    rintro _ ⟨A,_,rfl⟩
    change blowupPlane inner right (⟨0,A⟩:ℂ)∈fSrc T (T.children 1 w).1 (crossIndex T w c)
    rw[hz]
    exact centre_mem c
  obtain ⟨ε,hε,he⟩:=hK.exists_thickening_subset_open ho hsub
  let r:=min (ε/2) (Real.pi/8)
  refine ⟨r,lt_min (by linarith) (by positivity),min_le_right _ _,?_⟩
  intro R A hR hR' hA
  apply he
  rw[Metric.mem_thickening_iff]
  refine ⟨(⟨0,A⟩:ℂ),⟨A,hA,rfl⟩,?_⟩
  have hd:dist (⟨R,A⟩:ℂ) (⟨0,A⟩:ℂ)=R:=by
    rw[dist_eq_norm]
    rw [show (⟨R,A⟩:ℂ)-(⟨0,A⟩:ℂ)=(R:ℂ) by apply Complex.ext <;> simp]
    change ‖(R:ℂ)‖=R
    rw[Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]
  rw[hd]
  have hr:r≤ε/2:=min_le_left _ _
  linarith
end Poincare4D.ActualNegativeLocalZeroCover
