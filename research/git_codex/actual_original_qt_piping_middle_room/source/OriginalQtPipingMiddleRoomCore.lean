import OriginalQtPipingMiddleRoomTarget
import OriginalMarkedTorusSphereCore
import NativePipingSelectedCapRoomsCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtPipingMiddleRoom
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalDiskIsolation (compact_complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualOriginalMarkedTorusSphere (originalMarkedTorusSphereTarget_holds)

/-- The original torus incidence supplies clean short end traces. The SAME
ambient chart then contains a compact middle tube avoiding the entire cap,
lens frontier and given protection; no middle-torus avoidance is assumed. -/
theorem originalQtPipingMiddleRoomTarget_holds : originalQtPipingMiddleRoomTarget := by
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K := closedBall (0 : ℂ) R
  let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
  let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
  dsimp only
  intro F g hWitness S s₀ β γ Q A hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  have hshape := hWitness
  rcases hshape with ⟨_hF,_hFvalues,_hFimage,_hg,_hgRank,_hgInt,hgcont,hrest⟩
  obtain ⟨_r,_hr,_hrsub,_hgerm,_C,_hC,_hCsub,_hfar,H,hEnds,_hFix,_hOut,
    hTorus,_hRest⟩ := hrest
  have hTorusG (z : ℂ) (hz : z ∈ K) : g z ∈ Qt ↔ z = z₀ := by
    rw [←(hEnds z).2]
    exact hTorus 1 z hz
  have hz₀ : z₀ ∈ K := (originalDiskGluing T w (originalHit T w)).property
  have hQtCap : Qt ∩ (g '' K) = {g z₀} := by
    apply Subset.antisymm
    · rintro _ ⟨hqt,z,hz,rfl⟩
      exact mem_singleton_iff.mpr (congrArg g ((hTorusG z hz).mp hqt))
    · intro x hx
      obtain rfl := mem_singleton_iff.mp hx
      exact ⟨(hTorusG z₀ hz₀).mpr rfl, z₀, hz₀, rfl⟩
  have hQtSphere : Qt ∩ (g '' K) ⊆ range S := by
    rw [hQtCap]
    exact singleton_subset_iff.mpr ⟨s₀,hUnit⟩
  obtain ⟨qT,hqSmooth,hqRange⟩ := originalMarkedTorusSphereTarget_holds T hT w
  have hqRangeQt : range qT = Qt := hqRange
  have hQtCompact : IsCompact Qt := by
    rw [←hqRangeQt]
    exact isCompact_range hqSmooth.continuous
  let Γ : ℝ → ieSet T v := β ∘ γ
  have hΓ : Continuous Γ := hβ.comp hγ
  have hΓQ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Γ t ∉ Q := by
    have h := hASafe (A.map_source (hAxis t ht).1)
    rw [(hAxis t ht).2] at h
    exact h
  have hZero : Γ 0 ∉ Qt := by
    intro hqt
    exact hΓQ 0 (by simp) (hSQ (hQtSphere
      ⟨hqt,(hCapHit 0 (by simp)).mpr (Or.inl rfl)⟩))
  have hOne : Γ 1 ∉ Qt := by
    intro hqt
    exact hΓQ 1 (by simp) (hSQ (hQtSphere
      ⟨hqt,(hCapHit 1 (by simp)).mpr (Or.inr rfl)⟩))
  have hFreeOpen : IsOpen (Γ ⁻¹' Qtᶜ) := hQtCompact.isClosed.isOpen_compl.preimage hΓ
  obtain ⟨ε₀,hε₀,hBall₀⟩ := Metric.mem_nhds_iff.mp (hFreeOpen.mem_nhds hZero)
  obtain ⟨ε₁,hε₁,hBall₁⟩ := Metric.mem_nhds_iff.mp (hFreeOpen.mem_nhds hOne)
  let d : ℝ := min ε₀ (min ε₁ (1/4))
  have hd : 0 < d := lt_min hε₀ (lt_min hε₁ (by norm_num))
  have hd₀ : d ≤ ε₀ := min_le_left _ _
  have hd₁ : d ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hdSmall : d ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := d/2
  let b : ℝ := 1-a
  have ha : 0 < a := half_pos hd
  have haε₀ : a < ε₀ := (half_lt_self hd).trans_le hd₀
  have haε₁ : a < ε₁ := (half_lt_self hd).trans_le hd₁
  have haSmall : a ≤ 1/8 := by dsimp [a]; linarith
  have hab : a < b := by dsimp [b]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hEndDisj : Disjoint (Γ '' (Icc 0 a ∪ Icc b 1)) Qt := by
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ hqt
    rcases ht with ht | ht
    · have hdist : dist t 0 < ε₀ := by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
        exact ht.2.trans_lt haε₀
      exact hBall₀ (mem_ball.mpr hdist) hqt
    · have hdist : dist t 1 < ε₁ := by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
        have hbound : 1-t ≤ a := by dsimp [b] at ht; linarith [ht.1]
        linarith
      exact hBall₁ (mem_ball.mpr hdist) hqt
  have hCapCompact : IsCompact (g '' K) := (isCompact_closedBall (0 : ℂ) R).image hgcont
  have hFrontCompact : IsCompact (frontier complexLens) :=
    compact_complexLens.of_isClosed_subset isClosed_frontier
      compact_complexLens.isClosed.frontier_subset
  let Bad := g '' K ∪ β '' frontier complexLens
  have hBadClosed : IsClosed Bad := hCapCompact.isClosed.union (hFrontCompact.image hβ).isClosed
  let U := A.source ∩ A ⁻¹' Badᶜ
  have hUOpen : IsOpen U :=
    A.contMDiffOn.continuousOn.isOpen_inter_preimage A.open_source hBadClosed.isOpen_compl
  have hAxisSub : axis '' Icc a b ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩
    have htInterior : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
    have htClosed : t ∈ Icc (0 : ℝ) 1 := ⟨htInterior.1.le,htInterior.2.le⟩
    refine ⟨(hAxis t htClosed).1,?_⟩
    change A (axis t) ∉ Bad
    rw [(hAxis t htClosed).2]
    rintro (hCap | hFront)
    · rcases (hCapHit t htClosed).mp hCap with hzero | hone
      · exact (ne_of_gt htInterior.1) hzero
      · exact (ne_of_lt htInterior.2) hone
    · obtain ⟨z,hz,hzImage⟩ := hFront
      have hzEq : z = γ t := hFiber t htClosed z
        (compact_complexLens.isClosed.frontier_subset hz) hzImage
      have hFrontAt : γ t ∈ frontier complexLens := hzEq ▸ hz
      exact hFrontAt.2 (hInterior t htInterior)
  have hAxisCont : Continuous axis := by
    change Continuous (fun t : ℝ => ((t : ℂ),(0 : ℂ)))
    exact Complex.continuous_ofReal.prodMk continuous_const
  have hAxisCompact : IsCompact (axis '' Icc a b) := isCompact_Icc.image hAxisCont
  obtain ⟨δ,hδ,hTube⟩ := hAxisCompact.exists_cthickening_subset_open hUOpen hAxisSub
  have hTubeCompact : IsCompact (cthickening δ (axis '' Icc a b)) := hAxisCompact.cthickening
  have hPhysicalCompact : IsCompact (A '' cthickening δ (axis '' Icc a b)) :=
    hTubeCompact.image_of_continuousOn
      (A.contMDiffOn.continuousOn.mono (hTube.trans inter_subset_left))
  have hPhysicalDisj : Disjoint (A '' cthickening δ (axis '' Icc a b))
      (g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hBad
    have hRoom := hTube hx
    have hxQ : A x ∉ Q := hASafe (A.map_source hRoom.1)
    rcases hBad with ((hCap | hFront) | hQ) | hS
    · exact hRoom.2 (Or.inl hCap)
    · exact hRoom.2 (Or.inr hFront)
    · exact hxQ hQ
    · exact hxQ (hSQ hS)
  exact ⟨hWitness,hQtCap,hQtSphere,qT,hqSmooth,hqRange,a,b,δ,ha,hab,hb,hδ,
    hEndDisj,hTube,hPhysicalCompact,hPhysicalDisj⟩

end Poincare4D.ActualOriginalQtPipingMiddleRoom

#print axioms Poincare4D.ActualOriginalQtPipingMiddleRoom.originalQtPipingMiddleRoomTarget_holds
