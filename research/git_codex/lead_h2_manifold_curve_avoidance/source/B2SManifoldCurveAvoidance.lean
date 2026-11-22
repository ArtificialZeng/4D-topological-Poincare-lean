import B2SManifoldCurveIteration

noncomputable section
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.B2S

/-- Compactness bounds the part of the disk that misses the good open set
strictly below the boundary radius. -/
private theorem disk_outer_shell_mapsTo
    {L : Type} [TopologicalSpace L] {f : ℂ → L} (hf : Continuous f)
    {W : Set L} (hW : IsOpen W) (hCircle : MapsTo f (sphere 0 1) W) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      MapsTo f (closedBall (0 : ℂ) 1 \ ball 0 r) W := by
  let bad := closedBall (0 : ℂ) 1 \ f ⁻¹' W
  have hc : IsCompact bad := (isCompact_closedBall 0 1).diff (hW.preimage hf)
  by_cases hbad : bad.Nonempty
  · obtain ⟨a,ha,hmax⟩ := hc.exists_isMaxOn hbad continuous_norm.continuousOn
    have ha1 : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp ha.1
    have hal : ‖a‖ < 1 := lt_of_le_of_ne ha1 (fun he =>
      ha.2 (hCircle (by simpa only [mem_sphere,dist_zero_right] using he)))
    refine ⟨(‖a‖ + 1) / 2,by positivity,by linarith,?_⟩
    intro z hz
    have hn := le_of_not_gt (fun h => hz.2 (mem_ball_zero_iff.mpr h))
    by_contra hgood
    have hnorm : ‖z‖ ≤ ‖a‖ := hmax ⟨hz.1,hgood⟩
    linarith
  · exact ⟨1 / 2,by norm_num,by norm_num,fun _ hz =>
      not_not.mp (fun hgood => hbad ⟨_,hz.1,hgood⟩)⟩

/-- Clear the original curve obstacle on the whole original disk, by finitely
many chart-supported updates in its interior. The original boundary values and
the full smooth germ are fixed on a common open neighbourhood of the circle. -/
theorem manifold_disk_curve_avoidance
    {L : Type} [TopologicalSpace L] [ChartedSpace E4 L] [IsManifold 𝓘(ℝ,E4) ∞ L]
    (D : DiskInput L) (f : ℂ → L)
    (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ f)
    (htrack : f '' closedBall 0 1 ⊆ D.V)
    (hboundary : ∀ z : Circle, f z.val = D.F z.val) :
    ∃ (g : ℂ → L) (C O : Set ℂ),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧ IsCompact C ∧ C ⊆ ball 0 1 ∧
      (∀ z ∉ C, g =ᶠ[𝓝 z] f) ∧ (∀ z : Circle, g z.val = D.F z.val) ∧
      g '' closedBall 0 1 ⊆ D.V \ D.A ∧
      IsOpen O ∧ sphere 0 1 ⊆ O ∧ EqOn g f O ∧
      (∀ z ∈ O, mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) f z) := by
  classical
  have hCircle : MapsTo f (sphere 0 1) (D.V \ D.A) := by
    intro z hz
    refine ⟨htrack (mem_image_of_mem f (sphere_subset_closedBall hz)), ?_⟩
    intro hA
    exact Set.disjoint_left.mp D.boundary_avoids ⟨z,hz,(hboundary ⟨z,hz⟩).symm⟩ hA
  obtain ⟨r,_,hr1,hProtected⟩ :=
    disk_outer_shell_mapsTo hf.continuous (D.open_V.sdiff D.closed) hCircle
  let S := closedBall (0 : ℂ) 1
  let U := ball (0 : ℂ) 1
  let P := S \ ball 0 r
  let I := closedBall (0 : ℂ) r
  let e (x : I) := DifferentialGeometry.Topology.PartialDiffeomorph.extendedChart
    (I := 𝓘(ℝ,E4)) (f x.val)
  have localTile (x : I) :
      ∃ ρ : ℝ, 0 < ρ ∧ closedBall x.val ρ ⊆ U ∩ f ⁻¹' (e x).source := by
    have hOpen : IsOpen (U ∩ f ⁻¹' (e x).source) :=
      isOpen_ball.inter ((e x).open_source.preimage hf.continuous)
    have hxU : x.val ∈ U :=
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp x.property).trans_lt hr1)
    have hxChart : f x.val ∈ (e x).source := mem_extChartAt_source (f x.val)
    obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hOpen x.val ⟨hxU,hxChart⟩
    exact ⟨δ / 2,half_pos hδ,(closedBall_subset_ball (half_lt_self hδ)).trans hBall⟩
  choose ρ hρ hTile using localTile
  have hOpenCover : I ⊆ ⋃ x : I, ball x.val (ρ x) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hρ ⟨z,hz⟩)⟩
  obtain ⟨J,hJ⟩ := (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover
    (fun x : I => ball x.val (ρ x)) (fun _ => isOpen_ball) hOpenCover
  let K (j : J) := closedBall j.val.val (ρ j.val)
  have hCover : S ⊆ P ∪ ⋃ j : J, K j := by
    intro z hz
    by_cases hzr : z ∈ ball (0 : ℂ) r
    · obtain ⟨j,hj,hzj⟩ := mem_iUnion₂.mp (hJ (ball_subset_closedBall hzr))
      exact Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,ball_subset_closedBall hzj⟩)
    · exact Or.inl ⟨hz,hzr⟩
  obtain ⟨g,C,hg,hC,hCU,hGerm,hAvoid⟩ := exists_manifold_curve_clear_finite_tiles
    D f hf S P U (isCompact_closedBall 0 1) ((isCompact_closedBall 0 1).diff isOpen_ball)
    isOpen_ball (fun z hz => htrack (mem_image_of_mem f hz)) hProtected J K
    (fun j => e j.val) (fun _ => isCompact_closedBall _ _) (fun j => (hTile j.val).trans inter_subset_left)
    (fun j => (hTile j.val).trans (inter_subset_left.trans ball_subset_closedBall))
    (fun j _ hz => (hTile j.val hz).2) hCover
  have hSphere : sphere (0 : ℂ) 1 ⊆ Cᶜ := by
    intro z hz hzC
    exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp hz).ge)
      (mem_ball_zero_iff.mp (hCU hzC))
  have hEq : EqOn g f Cᶜ := fun z hz => (hGerm z hz).eq_of_nhds
  refine ⟨g,C,Cᶜ,hg,hC,hCU,hGerm,?_,hAvoid.image_subset,
    hC.isClosed.isOpen_compl,hSphere,hEq,?_⟩
  · intro z
    exact (hEq (hSphere z.property)).trans (hboundary z)
  · intro z hz
    exact (hGerm z hz).mfderiv_eq

end Poincare4D.B2S
