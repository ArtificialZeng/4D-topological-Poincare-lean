import H2PPunchNeat
import H2PGridAvoid
import Mathlib.Topology.UrysohnsLemma

/-! Preservation of H1 invariant `Inv3` (`RelativePi1Zero`) under punching out an
interior 5-ball `B.openBall` from a closed tail `A` (`B.outerOpen ⊆ interior A`). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace ShellChartBall

variable (B : ShellChartBall U)

private theorem relPi1Zero_sdiff_openBall {A V : Set (W U)} (hsub : B.outerOpen ⊆ interior A)
    (hV : V ⊆ cylinderBoundary U) (hrel : RelativePi1Zero (A ∩ V) A inter_subset_left) :
    RelativePi1Zero ((A \ B.openBall) ∩ V) (A \ B.openBall) inter_subset_left := by
  classical
  have hBsub : B.ball ⊆ interior A :=
    (B.ball_subset_midClosed.trans B.midClosed_subset_outerOpen).trans hsub
  have hdisV : Disjoint B.openBall V :=
    B.outerOpen_off_bdry.mono ((B.openBall_subset_ball.trans B.ball_subset_midClosed).trans B.midClosed_subset_outerOpen) hV
  have hAV_eq : (A \ B.openBall) ∩ V = A ∩ V := by
    ext w; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun ho => disjoint_left.1 hdisV ho h.2⟩, h.2⟩⟩
  intro x y γ
  let xA : (A ∩ V : Set (W U)) := ⟨x.val, x.property.1.1, x.property.2⟩
  let yA : (A ∩ V : Set (W U)) := ⟨y.val, y.property.1.1, y.property.2⟩
  let incA : C((A \ B.openBall : Set (W U)), A) := ⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  let γA : Path (inc (A ∩ V) A inter_subset_left xA) (inc (A ∩ V) A inter_subset_left yA) :=
    (γ.map incA.continuous).cast rfl rfl
  obtain ⟨δA, ⟨H⟩⟩ := hrel xA yA γA
  let δ : Path x y :=
    { toFun := fun t => ⟨(δA t).val, ⟨(δA t).property.1, fun ho => disjoint_left.1 hdisV ho (δA t).property.2⟩, (δA t).property.2⟩
      continuous_toFun := (continuous_subtype_val.comp δA.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : (A ∩ V : Set (W U)) => z.val) δA.source)
      target' := Subtype.ext (congrArg (fun z : (A ∩ V : Set (W U)) => z.val) δA.target) }
  refine ⟨δ, ?_⟩
  -- Cutoff χ₁ for extending B.toE5 ∘ H globally on I × I
  let K34 : Set (unitInterval × unitInterval) :=
    (fun p => (H p).val) ⁻¹' (B.toW '' Metric.closedBall B.y0 (3 * B.radius / 4))
  let U78 : Set (unitInterval × unitInterval) :=
    (fun p => (H p).val) ⁻¹' (B.toW '' Metric.ball B.y0 (7 * B.radius / 8))
  let K12 : Set (unitInterval × unitInterval) :=
    (fun p => (H p).val) ⁻¹' (B.toW '' Metric.closedBall B.y0 (B.radius / 2))
  let U34 : Set (unitInterval × unitInterval) :=
    (fun p => (H p).val) ⁻¹' (B.toW '' Metric.ball B.y0 (3 * B.radius / 4))
  have hHval : Continuous (fun p : unitInterval × unitInterval => (H p).val) :=
    continuous_subtype_val.comp H.continuous
  have hK34_cl : IsClosed K34 :=
    ((isCompact_closedBall B.y0 (3 * B.radius / 4)).image_of_continuousOn
      (B.toW_continuousOn.mono (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).isClosed.preimage hHval
  have hU78_op : IsOpen U78 :=
    (B.open_image Metric.isOpen_ball (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).preimage hHval
  have hK12_cl : IsClosed K12 :=
    ((isCompact_closedBall B.y0 (B.radius / 2)).image_of_continuousOn
      (B.toW_continuousOn.mono (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).isClosed.preimage hHval
  have hU34_op : IsOpen U34 :=
    (B.open_image Metric.isOpen_ball (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).preimage hHval
  have hK34_U78 : Disjoint K34 U78ᶜ := disjoint_compl_right_iff_subset.2
    (preimage_mono (image_mono (Metric.closedBall_subset_ball (by linarith [B.r_pos]))))
  have hK12_U34 : Disjoint K12 U34ᶜ := disjoint_compl_right_iff_subset.2
    (preimage_mono (image_mono (Metric.closedBall_subset_ball (by linarith [B.r_pos]))))
  obtain ⟨χ1, hχ1_0, hχ1_1, hχ1_rng⟩ := exists_continuous_zero_one_of_isClosed hU78_op.isClosed_compl hK34_cl hK34_U78.symm
  obtain ⟨χ, hχ_0, hχ_1, hχ_rng⟩ := exists_continuous_zero_one_of_isClosed hU34_op.isClosed_compl hK12_cl hK12_U34.symm
  let g0 : unitInterval × unitInterval → E5 := fun p =>
    if (H p).val ∈ B.openBall then (1 - χ1 p) • B.y0 + χ1 p • B.toE5 (H p).val else B.y0
  have hg0_cont : Continuous g0 := by
    have hUopen : IsOpen ((fun p => (H p).val) ⁻¹' B.openBall) := B.isOpen_openBall.preimage hHval
    have hCcl : IsClosed ((fun p => (H p).val) ⁻¹' (B.toW '' Metric.closedBall B.y0 (7 * B.radius / 8))) :=
      ((isCompact_closedBall B.y0 (7 * B.radius / 8)).image_of_continuousOn
        (B.toW_continuousOn.mono (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).isClosed.preimage hHval
    have hcov : ((fun p => (H p).val) ⁻¹' B.openBall) ∪
        ((fun p => (H p).val) ⁻¹' (B.toW '' Metric.closedBall B.y0 (7 * B.radius / 8)))ᶜ = univ :=
      eq_univ_of_forall fun p => by
        by_cases h : (H p).val ∈ B.openBall
        · exact Or.inl h
        · exact Or.inr fun hc => h (image_mono (Metric.closedBall_subset_ball (by linarith [B.r_pos])) hc)
    have h1 : ContinuousOn g0 ((fun p => (H p).val) ⁻¹' B.openBall) := by
      have htoE5 : ContinuousOn (fun p => B.toE5 (H p).val) ((fun p => (H p).val) ⁻¹' B.openBall) :=
        (shellToE5.continuous.comp_continuousOn (continuousOn_extChartAt B.center)).comp hHval.continuousOn
          fun p hp => ((B.mem_image_iff (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).1 hp).1
      exact (((continuousOn_const.sub χ1.continuous.continuousOn).smul continuousOn_const).add
        (χ1.continuous.continuousOn.smul htoE5)).congr fun p hp => by
          dsimp only [g0]; split_ifs with h; · rfl; · exact absurd hp h
    have h2 : ContinuousOn g0 (((fun p => (H p).val) ⁻¹' (B.toW '' Metric.closedBall B.y0 (7 * B.radius / 8)))ᶜ) :=
      continuousOn_const.congr fun p hp => by
        dsimp only [g0]; split_ifs with h
        · have hnot : p ∈ U78ᶜ := fun hu => hp (image_mono Metric.ball_subset_closedBall hu)
          have h0 : χ1 p = 0 := hχ1_0 hnot
          rw [h0, sub_zero, one_smul, zero_smul, add_zero]
        · rfl
    have hu := h1.union_of_isOpen h2 hUopen hCcl.isOpen_compl
    rw [hcov] at hu; exact continuousOn_univ.1 hu
  have hg0_eq : ∀ p ∈ K34, g0 p = B.toE5 (H p).val := fun p hp => by
    have ho : (H p).val ∈ B.openBall := image_mono (Metric.closedBall_subset_ball (by linarith [B.r_pos])) hp
    have h1 : χ1 p = 1 := hχ1_1 hp
    dsimp only [g0]; simp only [ho, ↓reduceIte, h1, sub_self, zero_smul, zero_add, one_smul]
  have hr : 0 < B.radius := B.r_pos
  obtain ⟨Pmap, hP_cont, hP_approx, q0, hq0_ball, hq0_avoid⟩ :=
    exists_grid_approx_avoid g0 hg0_cont B.y0 (by positivity : 0 < B.radius / 4)
      (by positivity : 0 < B.radius / 8)
  have hq0_in_r : q0 ∈ Metric.ball B.y0 B.radius := Metric.ball_subset_ball (by linarith [B.r_pos]) hq0_ball
  -- Blend H and Pmap on U34, then radially retract off q0 onto B.sphere!
  let blendE5 : unitInterval × unitInterval → E5 := fun p =>
    (1 - χ p) • B.toE5 (H p).val + χ p • Pmap p
  have hblend_in : ∀ p ∈ U34, blendE5 p ∈ Metric.ball B.y0 B.radius := fun p hp => by
    have hpK : p ∈ K34 := image_mono Metric.ball_subset_closedBall hp
    have hdist_H : dist (B.toE5 (H p).val) B.y0 < 3 * B.radius / 4 :=
      ((B.mem_image_iff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).1 hp).2
    have hP_near : ‖Pmap p - B.toE5 (H p).val‖ < B.radius / 8 := by rw [← hg0_eq p hpK]; exact hP_approx p
    have hχ0 : 0 ≤ χ p := (hχ_rng p).1; have hχ1 : χ p ≤ 1 := (hχ_rng p).2
    have hdiff : blendE5 p - B.toE5 (H p).val = χ p • (Pmap p - B.toE5 (H p).val) := by
      dsimp only [blendE5]; rw [sub_smul, one_smul, smul_sub]; abel
    have hbd : dist (blendE5 p) (B.toE5 (H p).val) ≤ B.radius / 8 := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hχ0]
      nlinarith [norm_nonneg (Pmap p - B.toE5 (H p).val)]
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have hblend_ne : ∀ p ∈ U34, blendE5 p ≠ q0 := fun p hp heq => by
    have hpK : p ∈ K34 := image_mono Metric.ball_subset_closedBall hp
    have hP_near : ‖Pmap p - B.toE5 (H p).val‖ < B.radius / 8 := by rw [← hg0_eq p hpK]; exact hP_approx p
    have hχ0 : 0 ≤ χ p := (hχ_rng p).1; have hχ1 : χ p ≤ 1 := (hχ_rng p).2
    by_cases hp12 : p ∈ K12
    · have h1c : χ p = 1 := hχ_1 hp12
      have h1 : blendE5 p = Pmap p := by dsimp only [blendE5]; rw [h1c, sub_self, zero_smul, zero_add, one_smul]
      exact hq0_avoid ⟨p, h1.symm.trans heq⟩
    · have hsrc : (H p).val ∈ B.chart.source := ((B.mem_image_iff (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).1 hp).1
      have hgt : B.radius / 2 < dist (B.toE5 (H p).val) B.y0 := by
        by_contra hle; push Not at hle
        exact hp12 ((B.mem_image_iff (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]))).2 ⟨hsrc, hle⟩)
      have hdiff : blendE5 p - B.toE5 (H p).val = χ p • (Pmap p - B.toE5 (H p).val) := by
        dsimp only [blendE5]; rw [sub_smul, one_smul, smul_sub]; abel
      have hbd : dist (blendE5 p) (B.toE5 (H p).val) ≤ B.radius / 8 := by
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hχ0]
        nlinarith [norm_nonneg (Pmap p - B.toE5 (H p).val)]
      have hq_dist : dist q0 B.y0 < B.radius / 4 := hq0_ball
      have htri := dist_triangle (B.toE5 (H p).val) (blendE5 p) B.y0
      rw [heq] at htri
      rw [dist_comm (blendE5 p) (B.toE5 (H p).val), heq] at hbd
      linarith
  let H1val : unitInterval × unitInterval → W U := fun p =>
    if (H p).val ∈ B.openBall then B.toW (ballRadialRetract B.y0 q0 hq0_in_r (blendE5 p)) else (H p).val
  have hH1_mem : ∀ p, H1val p ∈ A \ B.openBall := fun p => by
    dsimp only [H1val]; split_ifs with ho
    · have hne : blendE5 p ≠ q0 := by
        by_cases hp34 : p ∈ U34
        · exact hblend_ne p hp34
        · have h0 : χ p = 0 := hχ_0 hp34
          have hbl : blendE5 p = B.toE5 (H p).val := by dsimp only [blendE5]; rw [h0, sub_zero, one_smul, zero_smul, add_zero]
          rw [hbl]; intro heq
          have hsrc := ((B.mem_image_iff (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).1 ho).1
          apply hp34
          exact (B.mem_image_iff (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).2
            ⟨hsrc, by rw [heq]; exact Metric.ball_subset_ball (by linarith [B.r_pos]) hq0_ball⟩
      have hsp : B.toW (ballRadialRetract B.y0 q0 hq0_in_r (blendE5 p)) ∈ B.sphere :=
        ⟨_, ballRadialRetract_mem_sphere B.y0 q0 hq0_in_r hne, rfl⟩
      exact ⟨interior_subset (hBsub (B.ball_sdiff_openBall.symm ▸ hsp).1), (B.ball_sdiff_openBall.symm ▸ hsp).2⟩
    · exact ⟨(H p).property, ho⟩
  have hH1_cont : Continuous H1val := by
    let C₁ : Set (unitInterval × unitInterval) := (fun p => (H p).val) ⁻¹' B.ball
    let C₂ : Set (unitInterval × unitInterval) := ((fun p => (H p).val) ⁻¹' B.openBall)ᶜ
    have hC₁ : IsClosed C₁ := B.isCompact_ball.isClosed.preimage hHval
    have hC₂ : IsClosed C₂ := (B.isOpen_openBall.preimage hHval).isClosed_compl
    have hcov : C₁ ∪ C₂ = univ := eq_univ_of_forall fun p => by
      by_cases h : (H p).val ∈ B.openBall
      · exact Or.inl (B.openBall_subset_ball h)
      · exact Or.inr h
    have hne_on_C1 : ∀ p ∈ C₁, blendE5 p ≠ q0 := fun p hp => by
      by_cases hp34 : p ∈ U34
      · exact hblend_ne p hp34
      · have h0 : χ p = 0 := hχ_0 hp34
        have hbl : blendE5 p = B.toE5 (H p).val := by dsimp only [blendE5]; rw [h0, sub_zero, one_smul, zero_smul, add_zero]
        rw [hbl]; intro heq
        have hsrc := ((B.mem_image_iff (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]))).1 hp).1
        apply hp34
        exact (B.mem_image_iff (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).2
          ⟨hsrc, by rw [heq]; exact Metric.ball_subset_ball (by linarith [B.r_pos]) hq0_ball⟩
    have hc1 : ContinuousOn H1val C₁ := by
      have htoE5 : ContinuousOn (fun p => B.toE5 (H p).val) C₁ :=
        (shellToE5.continuous.comp_continuousOn (continuousOn_extChartAt B.center)).comp hHval.continuousOn
          fun p hp => ((B.mem_image_iff (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]))).1 hp).1
      have hbl_cont : ContinuousOn blendE5 C₁ :=
        ((continuousOn_const.sub χ.continuous.continuousOn).smul htoE5).add
          (χ.continuous.continuousOn.smul hP_cont.continuousOn)
      have hrad : ContinuousOn (fun p => B.toW (ballRadialRetract B.y0 q0 hq0_in_r (blendE5 p))) C₁ :=
        B.toW_continuousOn.comp ((ballRadialRetract_continuousOn B.y0 q0 hq0_in_r).comp hbl_cont fun p hp => hne_on_C1 p hp)
          fun p hp => Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [B.r_pos]))
            (ballRadialRetract_mem_sphere B.y0 q0 hq0_in_r (hne_on_C1 p hp))
      refine hrad.congr fun p hp => ?_
      dsimp only [H1val]; split_ifs with ho
      · rfl
      · have hsp : (H p).val ∈ B.sphere := B.ball_sdiff_openBall ▸ ⟨hp, ho⟩
        have hnot34 : p ∉ U34 := fun h34 => ho (image_mono (Metric.ball_subset_ball (by linarith [B.r_pos])) h34)
        have hbl : blendE5 p = B.toE5 (H p).val := by
          have h0 : χ p = 0 := hχ_0 hnot34
          dsimp only [blendE5]; rw [h0, sub_zero, one_smul, zero_smul, add_zero]
        have hsrc := ((B.mem_image_iff (Metric.sphere_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).1 hsp).1
        have hspE5 : B.toE5 (H p).val ∈ Metric.sphere B.y0 B.radius :=
          ((B.mem_image_iff (Metric.sphere_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith [B.r_pos])))).1 hsp).2
        rw [hbl, ballRadialRetract_fixes_sphere B.y0 q0 hq0_in_r hspE5, B.toW_toE5 hsrc]
    have hc2 : ContinuousOn H1val C₂ := hHval.continuousOn.congr fun p hp => by
      dsimp only [H1val]; split_ifs with h; · exact absurd h hp; · rfl
    have hu := hc1.union_of_isClosed hc2 hC₁ hC₂
    rw [hcov] at hu; exact continuousOn_univ.1 hu
  refine ⟨{
    toFun := fun p => ⟨H1val p, hH1_mem p⟩
    continuous_toFun := hH1_cont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by
      have h0 : (H (0, t)).val = (γ t).val := congrArg (fun z : A => z.val) (H.map_zero_left t)
      have hno : (H (0, t)).val ∉ B.openBall := by rw [h0]; exact (γ t).property.2
      dsimp only [H1val]; split_ifs with h; · exact absurd h hno; · exact h0)
    map_one_left := fun t => Subtype.ext (by
      have h1 : (H (1, t)).val = (δ t).val := congrArg (fun z : A => z.val) (H.map_one_left t)
      have hno : (H (1, t)).val ∉ B.openBall := by rw [h1]; exact (δ t).property.1.2
      dsimp only [H1val]; split_ifs with h; · exact absurd h hno; · exact h1)
    prop' := fun t s hs => by
      rcases hs with rfl | rfl
      · apply Subtype.ext
        have h0 : (H (t, 0)).val = x.val :=
          (congrArg (fun z : A => z.val) (H.prop' t 0 (Or.inl rfl))).trans (congrArg (fun z : A => z.val) γA.source)
        have hno : (H (t, 0)).val ∉ B.openBall := by rw [h0]; exact x.property.1.2
        dsimp only [H1val]; split_ifs with h; · exact absurd h hno; · exact h0
      · apply Subtype.ext
        have h1 : (H (t, 1)).val = y.val :=
          (congrArg (fun z : A => z.val) (H.prop' t 1 (Or.inr rfl))).trans (congrArg (fun z : A => z.val) γA.target)
        have hno : (H (t, 1)).val ∉ B.openBall := by rw [h1]; exact y.property.1.2
        dsimp only [H1val]; split_ifs with h; · exact absurd h hno; · exact h1 }⟩

theorem inv3_sdiff_openBall {A : Set (W U)} (hsub : B.outerOpen ⊆ interior A)
    (h3 : H1.Inv3 A) : H1.Inv3 (A \ B.openBall) :=
  ⟨B.relPi1Zero_sdiff_openBall hsub subset_union_left h3.1,
   B.relPi1Zero_sdiff_openBall hsub subset_union_right h3.2⟩

end ShellChartBall

end Poincare4D.H2N
