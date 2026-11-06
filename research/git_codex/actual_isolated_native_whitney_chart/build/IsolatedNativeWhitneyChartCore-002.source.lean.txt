import IsolatedNativeWhitneyChartLiteral
import NativeWhitneyMixedChartCore
import SphereMixedUniqueFiberCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualIsolatedNativeWhitneyChart
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeWhitneyMixedChart (nativeWhitneyMixedChartTarget_holds)
open ActualSphereMixedProtectedNeighborhoods (actual_sphere_mixed_unique_fiber)

private abbrev W := E2 × E2
private abbrev IW := 𝓘(ℝ,W)

/-- Restrict the proved simultaneous chart by compact-image exclusion.
The two original source maps and the coordinate maps are unchanged. -/
theorem isolatedNativeWhitneyChartTarget_holds : isolatedNativeWhitneyChartTarget := by
  intro X ι _ _ _ _ S g R E i hPhys hS hg p y hint hMix hy κ
  let q := S p
  let Q := sphereComplexCoordinates
  let a : E2 → ℂ := fun u => y + Q u
  let b : E2 → CellBoundary 3 := fun v => κ.symm (κ p + v)
  have hqg : q = g y := (E i).property
  obtain ⟨c₀,hq₀,hc₀,r₀,hr₀,hAxisD,hAxisS⟩ :=
    nativeWhitneyMixedChartTarget_holds X S g p y hS hg hqg hint hMix
  have hUnique := actual_sphere_mixed_unique_fiber X ι S g R E hPhys i
  let U : Set (CellBoundary 3) :=
    κ.source ∩ (fun z => κ z - κ p) ⁻¹' ball (0 : E2) r₀
  let V : Set ℂ := (fun z => Q.symm (z-y)) ⁻¹' ball (0 : E2) r₀
  have hU : IsOpen U :=
    (κ.contMDiffOn.continuousOn.sub continuousOn_const).isOpen_inter_preimage
      κ.open_source isOpen_ball
  have hV : IsOpen V :=
    isOpen_ball.preimage (Q.symm.continuous.comp (continuous_id.sub continuous_const))
  have hpU : p ∈ U := by
    refine ⟨mem_extChartAt_source p,?_⟩
    change κ p - κ p ∈ ball (0 : E2) r₀
    rw [sub_self]
    exact mem_ball_self hr₀
  have hyV : y ∈ V := by
    change Q.symm (y-y) ∈ ball (0 : E2) r₀
    rw [sub_self,map_zero]
    exact mem_ball_self hr₀
  let BS : Set X := S '' (univ \ U)
  let BD : Set X := g '' (closedBall (0 : ℂ) R \ V)
  have hBS : IsClosed BS := ((isCompact_univ.diff hU).image hS.continuous).isClosed
  have hBD : IsClosed BD := (((isCompact_closedBall (0 : ℂ) R).diff hV).image hg.continuous).isClosed
  have hqBS : q ∉ BS := by
    rintro ⟨z,hz,hzq⟩
    exact hz.2 ((hUnique.1 z hzq).symm ▸ hpU)
  have hqBD : q ∉ BD := by
    rintro ⟨z,hz,hzq⟩
    have hge : g z = g y := hzq.trans hqg
    have hzy : z = y := congrArg Subtype.val (hUnique.2 ⟨z,hz.1⟩ hge)
    exact hz.2 (hzy.symm ▸ hyV)
  let N : Set X := c₀.source ∩ (BS ∪ BD)ᶜ
  have hN : IsOpen N := c₀.open_source.inter (hBS.union hBD).isOpen_compl
  have hqN : q ∈ N := ⟨hq₀,fun hq => hq.elim hqBS hqBD⟩
  let L : Set W := c₀.target ∩ c₀.symm ⁻¹' N
  have hL : IsOpen L := c₀.symm.contMDiffOn.continuousOn.isOpen_inter_preimage c₀.open_target hN
  have hZeroInv : c₀.symm (0 : W) = q := by
    rw [← hc₀]
    exact c₀.left_inv hq₀
  have hL0 : (0 : W) ∈ L := by
    refine ⟨hc₀ ▸ c₀.map_source hq₀,?_⟩
    change c₀.symm (0 : W) ∈ N
    rwa [hZeroInv]
  obtain ⟨δ,hδ,hδBall⟩ := Metric.mem_nhds_iff.mp (hL.mem_nhds hL0)
  have ha : Continuous a := continuous_const.add Q.continuous
  have ha0 : a 0 = y := by simp [a]
  have hy0 : (0 : E2) ∈ a ⁻¹' ball (0 : ℂ) R := by
    change a 0 ∈ ball (0 : ℂ) R
    rwa [ha0]
  obtain ⟨ε,hε,hεBall⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.preimage ha).mem_nhds hy0)
  let r : ℝ := min r₀ (min δ ε) / 2
  have hmin : 0 < min r₀ (min δ ε) := lt_min hr₀ (lt_min hδ hε)
  have hr : 0 < r := half_pos hmin
  have hr₀lt : r < r₀ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hrδ : r < δ := (half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrε : r < ε := (half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hSmall {z : E2} (hz : z ∈ ball (0 : E2) r) : z ∈ ball (0 : E2) r₀ :=
    (mem_ball.mp hz).trans hr₀lt
  have hDisk {u : E2} (hu : u ∈ ball (0 : E2) r) : a u ∈ closedBall (0 : ℂ) R :=
    ball_subset_closedBall (hεBall ((mem_ball.mp hu).trans hrε))
  let Wopen : Set W := ball (0 : E2) r ×ˢ ball (0 : E2) r
  have hWopen : IsOpen Wopen := isOpen_ball.prod isOpen_ball
  have hW0 : (0 : W) ∈ Wopen := ⟨mem_ball_self hr,mem_ball_self hr⟩
  have hWL : Wopen ⊆ L := by
    intro z hz
    apply hδBall
    change max (dist z.1 0) (dist z.2 0) < δ
    exact max_lt ((mem_ball.mp hz.1).trans hrδ) ((mem_ball.mp hz.2).trans hrδ)
  have hWT : Wopen ⊆ c₀.target := fun _ hz => (hWL hz).1
  let c : PartialDiffeomorph JFour IW X W ∞ :=
    { toFun := c₀
      invFun := c₀.symm
      source := c₀.source ∩ c₀ ⁻¹' Wopen
      target := Wopen
      map_source' _ hx := hx.2
      map_target' z hz := by
        refine ⟨c₀.map_target (hWT hz),?_⟩
        change c₀ (c₀.symm z) ∈ Wopen
        have hRight : c₀ (c₀.symm z) = z := c₀.right_inv (hWT hz)
        exact hRight.symm ▸ hz
      left_inv' _ hx := c₀.left_inv hx.1
      right_inv' _ hz := c₀.right_inv (hWT hz)
      open_source := c₀.contMDiffOn.continuousOn.isOpen_inter_preimage c₀.open_source hWopen
      open_target := hWopen
      contMDiffOn_toFun := c₀.contMDiffOn.mono inter_subset_left
      contMDiffOn_invFun := c₀.symm.contMDiffOn.mono hWT }
  have hqc : q ∈ c.source := by
    refine ⟨hq₀,?_⟩
    change c₀ q ∈ Wopen
    rwa [hc₀]
  have hSourceN : c.source ⊆ N := by
    intro x hx
    have hxN := (hWL hx.2).2
    change c₀.symm (c₀ x) ∈ N at hxN
    have hLeft : c₀.symm (c₀ x) = x := c₀.left_inv hx.1
    exact hLeft ▸ hxN
  have hDaxis (u : E2) (hu : u ∈ ball (0 : E2) r) :
      a u ∈ closedBall (0 : ℂ) R ∧ g (a u) ∈ c.source ∧ c (g (a u)) = (u,0) ∧
      (u,0) ∈ c.target ∧ c.symm (u,0) = g (a u) := by
    obtain ⟨hmem,haxis,_,hinv⟩ := hAxisD u (hSmall hu)
    have hW : (u,(0 : E2)) ∈ Wopen := ⟨hu,mem_ball_self hr⟩
    have hm : g (a u) ∈ c.source := by
      refine ⟨hmem,?_⟩
      change c₀ (g (a u)) ∈ Wopen
      rw [haxis]
      exact hW
    exact ⟨hDisk hu,hm,haxis,hW,hinv⟩
  have hSaxis (v : E2) (hv : v ∈ ball (0 : E2) r) :
      κ p + v ∈ κ.target ∧ S (b v) ∈ c.source ∧ c (S (b v)) = (0,v) ∧
      (0,v) ∈ c.target ∧ c.symm (0,v) = S (b v) := by
    obtain ⟨hκ,hmem,haxis,_,hinv⟩ := hAxisS v (hSmall hv)
    have hW : ((0 : E2),v) ∈ Wopen := ⟨mem_ball_self hr,hv⟩
    have hm : S (b v) ∈ c.source := by
      refine ⟨hmem,?_⟩
      change c₀ (S (b v)) ∈ Wopen
      rw [haxis]
      exact hW
    exact ⟨hκ,hm,haxis,hW,hinv⟩
  refine ⟨c₀,c,r,hqc,hc₀,inter_subset_left,hWT,rfl,rfl,hr,rfl,hDaxis,hSaxis,?_⟩
  intro x hx
  have hxN := hSourceN hx
  have hxT : c x ∈ Wopen := c.map_source hx
  constructor
  · constructor
    · rintro ⟨z,hzx⟩
      have hzU : z ∈ U := by
        by_contra hn
        exact hxN.2 (Or.inl ⟨z,⟨mem_univ _,hn⟩,hzx⟩)
      let v := κ z - κ p
      have hv : v ∈ ball (0 : E2) r₀ := hzU.2
      have heq : κ p + v = κ z := by dsimp [v]; abel
      have hRead : c₀ (S z) = (0,v) := by
        have haS := (hAxisS v hv).2.2.1
        change c₀ (S (κ.symm (κ p + v))) = (0,v) at haS
        have hInv : κ.symm (κ z) = z := κ.left_inv hzU.1
        rwa [heq,hInv] at haS
      change (c₀ x).1 = 0
      rw [← hzx,hRead]
    · intro hzero
      let v := (c x).2
      have hv : v ∈ ball (0 : E2) r := hxT.2
      have heq : ((0 : E2),v) = c x := Prod.ext hzero.symm rfl
      refine ⟨b v,?_⟩
      calc
        S (b v) = c.symm (0,v) := (hSaxis v hv).2.2.2.2.symm
        _ = c.symm (c x) := congrArg (fun w : W => c.symm w) heq
        _ = x := c.left_inv hx
  · constructor
    · rintro ⟨z,hz,hzx⟩
      have hzV : z ∈ V := by
        by_contra hn
        exact hxN.2 (Or.inr ⟨z,⟨hz,hn⟩,hzx⟩)
      let u := Q.symm (z-y)
      have hu : u ∈ ball (0 : E2) r₀ := hzV
      have heq : y + Q u = z := by dsimp [u]; rw [Q.apply_symm_apply]; abel
      have hRead : c₀ (g z) = (u,0) := by
        have haD := (hAxisD u hu).2.1
        rwa [heq] at haD
      change (c₀ x).2 = 0
      rw [← hzx,hRead]
    · intro hzero
      let u := (c x).1
      have hu : u ∈ ball (0 : E2) r := hxT.1
      have heq : (u,(0 : E2)) = c x := Prod.ext rfl hzero.symm
      refine ⟨a u,hDisk hu,?_⟩
      calc
        g (a u) = c.symm (u,0) := (hDaxis u hu).2.2.2.2.symm
        _ = c.symm (c x) := congrArg (fun w : W => c.symm w) heq
        _ = x := c.left_inv hx

end Poincare4D.ActualIsolatedNativeWhitneyChart
#print axioms Poincare4D.ActualIsolatedNativeWhitneyChart.isolatedNativeWhitneyChartTarget_holds
