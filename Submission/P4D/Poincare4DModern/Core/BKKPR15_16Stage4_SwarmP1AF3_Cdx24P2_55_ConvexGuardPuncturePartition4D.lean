import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_41_PreSphereGuideStrips4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Select a compact convex enlargement of the exact quarter guard
which still excludes the contraction hit and every exterior puncture
center. Every given puncture center consequently has a positive
radius cap putting its whole closed parameter disk either inside the
open guard or outside the closed guard. -/
theorem cdx24P2_exists_convex_guard_puncture_caps
    (D : EmbeddedDisc2D) (hDsmall : D.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    (x_hit : Euc 2) (hHit : x_hit ∉ D.φ '' cdx24P2ConvexQuarterGuard)
    {g : ℕ} (c : Fin g → Euc 2) :
    ∃ (d : ℝ) (δ : Fin g → ℝ),
      0 < d ∧ d ≤ 1 / 32 ∧
      let S := Metric.cthickening d cdx24P2ConvexQuarterGuard
      let U := D.φ '' Metric.thickening d cdx24P2ConvexQuarterGuard
      let G := D.φ '' S
      IsCompact S ∧ Convex ℝ S ∧ S ⊆ Metric.closedBall (0 : Euc 2) (1 / 2) ∧
      IsOpen U ∧ IsCompact G ∧ D.φ '' cdx24P2ConvexQuarterGuard ⊆ U ∧
      U ⊆ G ∧ G ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧ x_hit ∉ G ∧
      (∀ j, 0 < δ j ∧
        (Metric.closedBall (c j) (δ j) ⊆ U ∨ Disjoint (Metric.closedBall (c j) (δ j)) G)) := by
  classical
  let G₀ := D.φ '' cdx24P2ConvexQuarterGuard
  let Z : Set (Euc 2) := {x_hit} ∪ (Set.range c \ G₀)
  have hZfin : Z.Finite := (Set.finite_singleton _).union
    ((Set.finite_range c).subset Set.sdiff_subset)
  let V := Metric.ball (0 : Euc 2) 1 ∩ D.φ ⁻¹' Zᶜ
  have hV : IsOpen V :=
    (D.cd_φ.continuousOn.mono (Metric.ball_subset_ball (by norm_num))).isOpen_inter_preimage
      Metric.isOpen_ball hZfin.isClosed.isOpen_compl
  have hVsub : cdx24P2ConvexQuarterGuard ⊆ V := by
    intro u hu
    have hu1 : ‖u‖ < 1 := by nlinarith [hu.1,norm_nonneg u]
    refine ⟨mem_ball_zero_iff.mpr hu1,?_⟩
    rintro (hh | he)
    · exact hHit ⟨u,hu,Set.mem_singleton_iff.mp hh⟩
    · exact he.2 ⟨u,hu,rfl⟩
  obtain ⟨d₀,hd₀,hVTh⟩ := cdx24P2_convexQuarterGuard_compact.exists_thickening_subset_open hV hVsub
  let d := min (d₀ / 2) (1 / 32)
  have hd : 0 < d := lt_min (half_pos hd₀) (by norm_num)
  have hd32 : d ≤ 1 / 32 := min_le_right _ _
  have hd₀' : d < d₀ := (min_le_left _ _).trans_lt (half_lt_self hd₀)
  let S := Metric.cthickening d cdx24P2ConvexQuarterGuard
  let T := Metric.thickening d cdx24P2ConvexQuarterGuard
  let U := D.φ '' T
  let G := D.φ '' S
  have hSV : S ⊆ V := (Metric.cthickening_subset_thickening' hd₀ hd₀' _).trans hVTh
  have hSc : IsCompact S := cdx24P2_convexQuarterGuard_compact.cthickening
  have hScv : Convex ℝ S := cdx24P2_convexQuarterGuard_convex.cthickening d
  have hSb : S ⊆ Metric.closedBall (0 : Euc 2) (1 / 2) := by
    intro x hx
    have he := cdx24P2_convexQuarterGuard_compact.cthickening_eq_biUnion_closedBall hd.le
    change x ∈ Metric.cthickening d cdx24P2ConvexQuarterGuard at hx
    rw [he] at hx
    obtain ⟨u,hu,hxu⟩ := Set.mem_iUnion₂.mp hx
    have hu' : ‖u‖ ≤ 15 / 32 := by nlinarith [hu.1,norm_nonneg u]
    have hd' : ‖x-u‖ ≤ d := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hxu
    have htri := norm_add_le (x-u) u
    rw [sub_add_cancel] at htri
    rw [mem_closedBall_zero_iff]
    linarith
  have hSb2 : S ⊆ Metric.ball (0 : Euc 2) 2 :=
    fun _ hz => Metric.closedBall_subset_ball (by norm_num) (hSb hz)
  have hTS : T ⊆ S := Metric.thickening_subset_cthickening _ _
  have hTc2 : T ⊆ Metric.ball (0 : Euc 2) 2 := hTS.trans hSb2
  have hGc : IsCompact G := hSc.image_of_continuousOn (D.cd_φ.continuousOn.mono hSb2)
  have hUo : IsOpen U := by
    have he : U = D.openImg ∩ D.φ_inv ⁻¹' T := by
      ext y
      constructor
      · rintro ⟨u,hu,rfl⟩
        refine ⟨?_,?_⟩
        · rw [← D.maps_to]; exact ⟨u,hTc2 hu,rfl⟩
        · rw [Set.mem_preimage,D.left_inv u (hTc2 hu)]
          exact hu
      · rintro ⟨hy,hy'⟩
        exact ⟨D.φ_inv y,hy',D.right_inv y hy⟩
    rw [he]
    exact D.cd_inv.continuousOn.isOpen_inter_preimage D.isOpen_img Metric.isOpen_thickening
  have hG0U : G₀ ⊆ U := Set.image_mono (Metric.self_subset_thickening hd _)
  have hUG : U ⊆ G := Set.image_mono hTS
  have hGsmall : G ⊆ Metric.ball (0 : Euc 2) (7/16) := by
    apply (Set.image_mono hSb2).trans
    rw [D.maps_to]
    exact hDsmall
  have hGZ : Disjoint G Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ hz
    exact (hSV hu).2 hz
  have hGHit : x_hit ∉ G := fun hx => Set.disjoint_left.mp hGZ hx (Or.inl rfl)
  have hδ (j : Fin g) : ∃ δ : ℝ, 0 < δ ∧
      (Metric.closedBall (c j) δ ⊆ U ∨ Disjoint (Metric.closedBall (c j) δ) G) := by
    by_cases hj : c j ∈ G₀
    · obtain ⟨e,he,hs⟩ := Metric.isOpen_iff.mp hUo _ (hG0U hj)
      exact ⟨e/2,half_pos he,Or.inl ((Metric.closedBall_subset_ball (half_lt_self he)).trans hs)⟩
    · have hjG : c j ∉ G := fun h => Set.disjoint_left.mp hGZ h (Or.inr ⟨⟨j,rfl⟩,hj⟩)
      obtain ⟨e,he,hs⟩ := Metric.isOpen_iff.mp hGc.isClosed.isOpen_compl _ hjG
      exact ⟨e/2,half_pos he,Or.inr
        (Set.disjoint_left.mpr fun y hy hg => hs (Metric.closedBall_subset_ball (half_lt_self he) hy) hg)⟩
  choose δ hδpos hδclass using hδ
  exact ⟨d,δ,hd,hd32,hSc,hScv,hSb,hUo,hGc,hG0U,hUG,hGsmall,hGHit,
    fun j => ⟨hδpos j,hδclass j⟩⟩

#print axioms cdx24P2_exists_convex_guard_puncture_caps
end Poincare4DModern.Core
