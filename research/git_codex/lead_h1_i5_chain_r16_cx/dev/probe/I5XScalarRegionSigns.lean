import I5XScalarJordan
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Function Topology TopologicalSpace Metric
open scoped ContDiff

namespace Poincare4D.H1.Handle.I5X

theorem diskTwo_annulus_preconnected {R : ℝ} (hR : 1 < R) :
    IsPreconnected (ball (0 : Disk 2) R \ closedBall 0 1) := by
  let p : ℝ × Disk 2 → Disk 2 := fun w => w.1 • w.2
  have hs : IsConnected (sphere (0 : Disk 2) 1) :=
    ((isPathConnected_iff_pathConnectedSpace).mpr
      (inferInstanceAs (PathConnectedSpace CircleSource))).isConnected
  have hc := ((isConnected_Ioo hR).prod hs).isPreconnected
  have hEq : p '' (Ioo 1 R ×ˢ sphere (0 : Disk 2) 1) = ball 0 R \ closedBall 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨t,z⟩, ⟨ht,hz⟩, rfl⟩
      have hn : ‖p (t,z)‖ = t := by
        change ‖t • z‖ = t
        rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht.1.le),
          mem_sphere_zero_iff_norm.mp hz, mul_one]
      exact ⟨mem_ball_zero_iff.mpr (hn.trans_lt ht.2),
        fun hc => (not_le_of_gt ht.1) (hn ▸ mem_closedBall_zero_iff.mp hc)⟩
    · intro hx
      have h1 : 1 < ‖x‖ := lt_of_not_ge fun h => hx.2 (mem_closedBall_zero_iff.mpr h)
      have hp : 0 < ‖x‖ := zero_lt_one.trans h1
      let z := ‖x‖⁻¹ • x
      refine ⟨(‖x‖,z), ⟨⟨h1, mem_ball_zero_iff.mp hx.1⟩, ?_⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.mpr
        change ‖‖x‖⁻¹ • x‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
      · exact smul_inv_smul₀ hp.ne' x
  rw [← hEq]
  exact hc.image p (continuous_fst.smul continuous_snd).continuousOn

private theorem constant_scalar_sign {s : Set (Disk 2)} (hs : IsPreconnected s)
    {g : Disk 2 → ℝ} (hg : Continuous g) (hn : ∀ x ∈ s, g x ≠ 0) :
    (∀ x ∈ s, 0 < g x) ∨ (∀ x ∈ s, g x < 0) :=
  hs.subset_or_subset (isOpen_lt continuous_const hg) (isOpen_lt hg continuous_const)
    (disjoint_left.mpr (fun x hp hn => lt_asymm (show 0 < g x from hp) (show g x < 0 from hn)))
    (fun x hx => (lt_or_gt_of_ne (hn x hx)).elim Or.inr Or.inl)

/-- The scalar defining function has opposite signs on the inside and in a
small outer collar. This uses regularity only on the selected contour. -/
theorem scalar_innermost_signed_disk (g : Disk 2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : IsCompact (contourLevel g)) (hn : (contourLevel g).Nonempty)
    (hr : ∀ z ∈ contourLevel g, fderiv ℝ g z ≠ 0) :
    ∃ (F : Disk 2 ≃ₜ Disk 2) (W : Set (Disk 2)) (q : Disk 2 → ℝ),
      IsOpen W ∧ W ⊆ ball 0 1 ∧ F '' closedBall 0 1 ⊆ W ∧
      W ∩ contourLevel g = F '' sphere 0 1 ∧ ContDiff ℝ ∞ q ∧
      (∀ x ∈ F '' ball 0 1, q x < 0) ∧ (∀ x ∈ W \ F '' closedBall 0 1, 0 < q x) ∧
      (∀ x ∈ F '' sphere 0 1, q x = 0 ∧ fderiv ℝ q x ≠ 0) := by
  obtain ⟨_, F, V, _, _, hV, hVball, hFV, hVC⟩ := scalar_innermost_jordan_disk g hg hc hn hr
  let K := F '' closedBall (0 : Disk 2) 1
  let C := F '' sphere (0 : Disk 2) 1
  let J := F '' ball (0 : Disk 2) 1
  have hpre : closedBall (0 : Disk 2) 1 ⊆ F ⁻¹' V := fun z hz => hFV (mem_image_of_mem F hz)
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : Disk 2) 1).exists_thickening_subset_open
    (hV.preimage F.continuous) hpre
  rw [thickening_closedBall hδ zero_le_one] at hδV
  let R := δ + 1
  have hR : 1 < R := by dsimp [R]; linarith
  let W := F '' ball 0 R
  have hW : IsOpen W := F.isOpenMap _ isOpen_ball
  have hWV : W ⊆ V := by rintro _ ⟨z,hz,rfl⟩; exact hδV hz
  have hKW : K ⊆ W := image_mono (closedBall_subset_ball hR)
  have hCW : C ⊆ W := (image_mono sphere_subset_closedBall).trans hKW
  have hVC' : V ∩ contourLevel g = C := hVC
  have hCLevel : C ⊆ contourLevel g := by rw [← hVC']; exact inter_subset_right
  have hWC : W ∩ contourLevel g = C := by
    apply subset_antisymm
    · rw [← hVC']; exact inter_subset_inter_left _ hWV
    · exact subset_inter hCW hCLevel
  have hCreg (x : Disk 2) (hx : x ∈ C) : g x = 0 ∧ fderiv ℝ g x ≠ 0 :=
    ⟨(hCLevel hx).2, hr x (hCLevel hx)⟩
  have hJW : J ⊆ W := (image_mono ball_subset_closedBall).trans hKW
  have hJC : Disjoint J C := by
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,hww⟩
    have heq := F.injective hww
    subst w
    exact (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hw)
  have hJpre : IsPreconnected J := (convex_ball (0 : Disk 2) 1).isPreconnected.image _ F.continuous.continuousOn
  have hOutpre : IsPreconnected (W \ K) := by
    rw [show W \ K = F '' (ball (0 : Disk 2) R \ closedBall 0 1) by
      ext y
      constructor
      · rintro ⟨⟨z,hz,rfl⟩, hnot⟩
        exact ⟨z, ⟨hz, fun hz' => hnot (mem_image_of_mem _ hz')⟩, rfl⟩
      · rintro ⟨z,⟨hz,hnot⟩,rfl⟩
        exact ⟨mem_image_of_mem _ hz, fun ⟨w, hw, he⟩ => hnot (F.injective he ▸ hw)⟩]
    exact (diskTwo_annulus_preconnected hR).image _ F.continuous.continuousOn
  have nozero (x : Disk 2) (hx : x ∈ W) (hxC : x ∉ C) : g x ≠ 0 := by
    intro he
    exact hxC (hWC ▸ ⟨hx,hVball (hWV hx),he⟩)
  have hJnz (x : Disk 2) (hx : x ∈ J) : g x ≠ 0 :=
    nozero x (hJW hx) (disjoint_left.mp hJC hx)
  have hOutnz (x : Disk 2) (hx : x ∈ W \ K) : g x ≠ 0 :=
    nozero x hx.1 fun h => hx.2 (image_mono sphere_subset_closedBall h)
  have hCases (x : Disk 2) (hx : x ∈ W) : x ∈ J ∨ x ∈ C ∨ x ∈ W \ K := by
    obtain ⟨z, hz, rfl⟩ := hx
    by_cases h' : ‖z‖ ≤ 1
    · rcases h'.lt_or_eq with hlt | he
      · exact Or.inl (mem_image_of_mem _ (mem_ball_zero_iff.mpr hlt))
      · exact Or.inr (Or.inl (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr he)))
    · exact Or.inr (Or.inr ⟨mem_image_of_mem _ hz, fun ⟨v,hv,hv'⟩ => h' (F.injective hv' ▸ mem_closedBall_zero_iff.mp hv)⟩)
  have hCne : C.Nonempty :=
    ⟨F I5C.circleBase.val, mem_image_of_mem F I5C.circleBase.property⟩
  obtain ⟨z, hz⟩ := hCne
  have hWnhds := hW.mem_nhds (hCW hz)
  have noBothPos (hin : ∀ x ∈ J, 0 < g x) (hout : ∀ x ∈ W \ K, 0 < g x) : False := by
    apply (hCreg z hz).2
    apply IsLocalMin.fderiv_eq_zero
    filter_upwards [hWnhds] with x hx
    rw [(hCreg z hz).1]
    rcases hCases x hx with hj | hC | ho
    · exact (hin x hj).le
    · rw [(hCreg x hC).1]
    · exact (hout x ho).le
  have noBothNeg (hin : ∀ x ∈ J, g x < 0) (hout : ∀ x ∈ W \ K, g x < 0) : False := by
    apply (hCreg z hz).2
    apply IsLocalMax.fderiv_eq_zero
    filter_upwards [hWnhds] with x hx
    rw [(hCreg z hz).1]
    rcases hCases x hx with hj | hC | ho
    · exact (hin x hj).le
    · rw [(hCreg x hC).1]
    · exact (hout x ho).le
  obtain hin | hin := constant_scalar_sign hJpre hg.continuous hJnz
  · obtain hout | hout := constant_scalar_sign hOutpre hg.continuous hOutnz
    · exact (noBothPos hin hout).elim
    · refine ⟨F, W, -g, hW, hWV.trans hVball, hKW, hWC, hg.neg,
        fun x hx => neg_lt_zero.mpr (hin x hx),
        fun x hx => neg_pos.mpr (hout x hx), ?_⟩
      intro x hx
      have hx' := hCreg x hx
      refine ⟨by simp [hx'.1], ?_⟩
      rw [fderiv_neg]
      exact fun h => hx'.2 (neg_eq_zero.mp h)
  · obtain hout | hout := constant_scalar_sign hOutpre hg.continuous hOutnz
    · exact ⟨F,W,g,hW,hWV.trans hVball,hKW,hWC,hg,hin,hout,hCreg⟩
    · exact (noBothNeg hin hout).elim

end Poincare4D.H1.Handle.I5X
