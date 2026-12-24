import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_73_CompactGuardPass1Rooms4D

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
theorem cdx24P2_exists_convex_guard_puncture_caps_in_open
    (D : EmbeddedDisc2D) (hDsmall : D.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    (x_hit : Euc 2) (hHit : x_hit ∉ D.φ '' cdx24P2ConvexQuarterGuard)
    (A : Set (Euc 2)) (hA : IsOpen A) (hGA : D.φ '' cdx24P2ConvexQuarterGuard ⊆ A)
    {g : ℕ} (c : Fin g → Euc 2) :
    ∃ (d : ℝ) (δ : Fin g → ℝ),
      0 < d ∧ d ≤ 1 / 32 ∧
      let S := Metric.cthickening d cdx24P2ConvexQuarterGuard
      let U := D.φ '' Metric.thickening d cdx24P2ConvexQuarterGuard
      let G := D.φ '' S
      IsCompact S ∧ Convex ℝ S ∧ S ⊆ Metric.closedBall (0 : Euc 2) (1 / 2) ∧
      IsOpen U ∧ IsCompact G ∧ D.φ '' cdx24P2ConvexQuarterGuard ⊆ U ∧
      U ⊆ G ∧ G ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧ x_hit ∉ G ∧ G ⊆ A ∧
      (∀ j, 0 < δ j ∧
        (Metric.closedBall (c j) (δ j) ⊆ U ∨ Disjoint (Metric.closedBall (c j) (δ j)) G)) := by
  classical
  let G₀ := D.φ '' cdx24P2ConvexQuarterGuard
  let Z : Set (Euc 2) := {x_hit} ∪ (Set.range c \ G₀)
  have hZfin : Z.Finite := (Set.finite_singleton _).union
    ((Set.finite_range c).subset Set.sdiff_subset)
  let V := Metric.ball (0 : Euc 2) 1 ∩ D.φ ⁻¹' (Zᶜ ∩ A)
  have hV : IsOpen V :=
    (D.cd_φ.continuousOn.mono (Metric.ball_subset_ball (by norm_num))).isOpen_inter_preimage
      Metric.isOpen_ball (hZfin.isClosed.isOpen_compl.inter hA)
  have hVsub : cdx24P2ConvexQuarterGuard ⊆ V := by
    intro u hu
    have hu1 : ‖u‖ < 1 := by nlinarith [hu.1,norm_nonneg u]
    refine ⟨mem_ball_zero_iff.mpr hu1,?_,hGA ⟨u,hu,rfl⟩⟩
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
    exact (hSV hu).2.1 hz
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
  exact ⟨d,δ,hd,hd32,hSc,hScv,hSb,hUo,hGc,hG0U,hUG,hGsmall,hGHit,(by rintro _ ⟨u,hu,rfl⟩; exact (hSV hu).2.2),
    fun j => ⟨hδpos j,hδclass j⟩⟩


section
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Strictly positive normal cap for an entire compact parameter guard.
The normal domain has radius two, giving room on both closed faces. -/
theorem cdx24P2_exists_compact_guard_normalCap
    {K : Set M} {b : FramedDiskBoundary M K} (W : CInfFramedDisc b)
    (A : Set (Euc 2)) (hA : IsCompact A)
    (hAsmall : A ⊆ Metric.ball (0:Euc 2) (7/16))
    (V : Set M) (hV : IsOpen V) (hAV : discCoreMap4D W '' A ⊆ V) :
    ∃ ρcap : ℝ, 0 < ρcap ∧
      ∀ (a ρ : ℝ), 7/16 ≤ a → a < 1/2 → 0 < ρ → ρ ≤ ρcap →
        ∀ u ∈ A, ∀ v : Euc 2, ‖v‖ ≤ 2 →
          W.extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u,v))) ∈ V := by
  let g : Euc 2 × Euc 2 → M := W.extMap ∘ euc2ProdToEuc4
  have hg : Continuous g := W.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
  have hSub : A ×ˢ ({0} : Set (Euc 2)) ⊆ g ⁻¹' V := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    rw [Set.mem_singleton_iff] at hv
    change v = 0 at hv
    subst v
    exact hAV ⟨u,hu,rfl⟩
  obtain ⟨U,N,_hU,hN,hAU,h0N,hUN⟩ :=
    generalized_tube_lemma hA isCompact_singleton (hV.preimage hg) hSub
  obtain ⟨ε,hε,hεsub⟩ := Metric.isOpen_iff.mp hN (0:Euc 2) (h0N rfl)
  refine ⟨ε/4,by positivity,?_⟩
  intro a ρ ha ha1 hρ hρcap u hu v hv
  have hu_a : ‖u‖ < a := (mem_ball_zero_iff.mp (hAsmall hu)).trans_le ha
  rw [preparedThinMap_product_eq_v3,
    thinNormalScale_eq_rho (by linarith : 2*a < 1) (by linarith : 2*‖u‖ ≤ 2*a)]
  apply hUN
  refine ⟨hAU hu,hεsub (mem_ball_zero_iff.mpr ?_)⟩
  rw [norm_smul,Real.norm_of_nonneg hρ.le]
  exact ((mul_le_mul_of_nonneg_left hv hρ.le).trans (by linarith : ρ*2 ≤ ε/2)).trans_lt (half_lt_self hε)

end

#print axioms cdx24P2_exists_convex_guard_puncture_caps_in_open
#print axioms cdx24P2_exists_compact_guard_normalCap
end Poincare4DModern.Core
