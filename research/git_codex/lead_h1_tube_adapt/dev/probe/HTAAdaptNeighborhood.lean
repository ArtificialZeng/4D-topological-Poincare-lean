import HTAFieldSupply

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
  {G : Set (W U)} (T : HAUnadaptedTube S G)

theorem hta_attach_sphere : attachArc S.placement S.k = sphere (0 : Disk S.k) 1 := by
  cases hp : S.placement with
  | interior => simp [attachArc]
  | half e => simp [attachArc]
  | mixed e => exact False.elim (S.placement_ne_mixed e hp)

theorem hta_attach_coreDom : attachArc S.placement S.k ⊆ coreDom S.placement S.k := by
  cases hp : S.placement with
  | interior => exact sphere_subset_closedBall
  | half e => exact sphere_subset_closedBall
  | mixed e => exact False.elim (S.placement_ne_mixed e hp)

theorem hta_normalScale_region {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    {w : MS S.k} (hw : w ∈ modelRegion S.placement S.k) :
    (w.1, e • w.2) ∈ modelRegion S.placement S.k := by
  refine ⟨?_, hw.2.1, ?_⟩
  · cases hp : S.placement with
    | interior => exact mem_univ _
    | half s =>
      change 0 ≤ fc (e • w.2)
      rw [hta_fc_smul]
      exact mul_nonneg he.le (by simpa [hp, modelDomain] using hw.1)
    | mixed s => exact False.elim (S.placement_ne_mixed s hp)
  · rw [hta_norm_smul he]
    exact (mul_le_mul_of_nonneg_right he1 (norm_nonneg _)).trans (by simpa using hw.2.2)

/-- Uniform normal shrinking into any open neighbourhood of the compact attaching sphere. -/
theorem hta_shrink_normals {O : Set (W U)} (hO : IsOpen O)
    (hKO : S.core '' attachArc S.placement S.k ⊆ O) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 80 ∧ ∀ x ∈ attachArc S.placement S.k,
      ∀ z : Disk (5 - S.k), (x, z) ∈ modelRegion S.placement S.k → T.tube (x, e • z) ∈ O := by
  obtain ⟨A, hA, hpre⟩ := continuousOn_iff'.mp T.smooth.continuousOn O hO
  have hK : IsCompact (attachArc S.placement S.k) := by
    rw [hta_attach_sphere (S := S)]
    exact isCompact_sphere _ _
  have hprod : attachArc S.placement S.k ×ˢ ({0} : Set (Disk (5 - S.k))) ⊆ A := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hz0 : z = 0 := mem_singleton_iff.mp hz
    subst z
    have hn : ‖x‖ = 1 := by simpa [hta_attach_sphere, mem_sphere, dist_zero_right] using hx
    have hr := hta_modelOpen_subset _ _ (hta_plane_modelOpen (S := S) (x := x) (by linarith))
    have hm : (x, (0 : Disk (5 - S.k))) ∈ T.tube ⁻¹' O ∩ modelRegion S.placement S.k :=
      ⟨by change T.tube (x, 0) ∈ O; rw [T.core x (hta_attach_coreDom hx)]; exact hKO ⟨x, hx, rfl⟩, hr⟩
    rw [hpre] at hm
    exact hm.1
  obtain ⟨Ax, Vz, hAx, hVz, hKAx, h0Vz, hAxVz⟩ :=
    generalized_tube_lemma hK (isCompact_singleton (x := (0 : Disk (5 - S.k)))) hA hprod
  have hz0 : (0 : Disk (5 - S.k)) ∈ Vz := h0Vz (mem_singleton 0)
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (hVz.mem_nhds hz0)
  let e : ℝ := min (1 / 80) (d / 80)
  have he : 0 < e := lt_min (by norm_num) (div_pos hd (by norm_num))
  have he80 : e ≤ 1 / 80 := min_le_left _ _
  have hed : e * 40 < d := by
    have hh : e ≤ d / 80 := min_le_right _ _
    linarith
  refine ⟨e, he, he80, ?_⟩
  intro x hx z hw
  have hz : e • z ∈ Vz := hball (by
    rw [mem_ball, dist_zero_right, hta_norm_smul he]
    exact (mul_le_mul_of_nonneg_left hw.2.2 he.le).trans_lt hed)
  have hmem : (x, e • z) ∈ A ∩ modelRegion S.placement S.k :=
    ⟨hAxVz ⟨hKAx hx, hz⟩, hta_normalScale_region he (by linarith) hw⟩
  rw [← hpre] at hmem
  exact hmem.1

end Poincare4D.H1.Handle
