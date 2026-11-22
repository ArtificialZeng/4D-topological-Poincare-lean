import I3CUpperLevelExtension

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Move the center while fixing the unit circle pointwise. -/
def recenterDisk (a z : E) : E := z + (1-‖z‖^2) • a

theorem recenterDisk_smooth (a : E) : ContDiff ℝ ∞ (recenterDisk a) :=
  contDiff_id.add ((contDiff_const.sub (contDiff_norm_sq ℝ)).smul contDiff_const)

theorem recenterDisk_circle (a : E) {z : E} (hz : ‖z‖ = 1) : recenterDisk a z = z := by
  simp [recenterDisk,hz]

theorem recenterDisk_inside {a z : E} (ha : ‖a‖ < 1/2) (hz : ‖z‖ < 1) :
    ‖recenterDisk a z‖ < 1 := by
  have hp : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hBound := norm_add_le z ((1-‖z‖^2) • a)
  rw [norm_smul,Real.norm_of_nonneg hp.le] at hBound
  have h₁ := mul_lt_mul_of_pos_left ha hp
  have h₂ : ‖z‖ + (1-‖z‖^2)*(1/2) ≤ 1 := by nlinarith [sq_nonneg (1-‖z‖)]
  exact hBound.trans_lt ((add_lt_add_right h₁ _).trans_le h₂)

theorem recenterDisk_maps {a : E} (ha : ‖a‖ < 1/2) :
    MapsTo (recenterDisk a) (closedBall 0 1) (closedBall 0 1) := by
  intro z hz
  have h := mem_closedBall_zero_iff.mp hz
  rcases lt_or_eq_of_le h with hlt | he
  · exact mem_closedBall_zero_iff.mpr (recenterDisk_inside ha hlt).le
  · rwa [recenterDisk_circle a he]

theorem normSq_difference_bound {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |‖x‖^2-‖y‖^2| ≤ 2*‖x-y‖ := by
  have e : ‖x‖^2-‖y‖^2 = (‖x‖-‖y‖)*(‖x‖+‖y‖) := by ring
  rw [e,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h := abs_norm_sub_norm_le x y
  calc
    _ ≤ ‖x-y‖*(‖x‖+‖y‖) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ 2*‖x-y‖ := by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

theorem recenterDisk_injOn {a : E} (ha : ‖a‖ < 1/2) :
    InjOn (recenterDisk a) (closedBall 0 1) := by
  intro x hx y hy h
  by_contra hn
  have hxy : x-y = (‖x‖^2-‖y‖^2) • a := by
    have hh : x + (1-‖x‖^2) • a = y + (1-‖y‖^2) • a := h
    calc
      x-y = (x + (1-‖x‖^2) • a) - (y + (1-‖x‖^2) • a) := by abel
      _ = (1-‖y‖^2) • a - (1-‖x‖^2) • a := by rw [hh]; abel
      _ = _ := by rw [← sub_smul]; congr 1 <;> ring
  have e := congrArg norm hxy
  rw [norm_smul,Real.norm_eq_abs] at e
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hB := mul_le_mul_of_nonneg_right
    (normSq_difference_bound (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy))
    (norm_nonneg a)
  rw [← e] at hB
  nlinarith [mul_lt_mul_of_pos_left ha hp]

theorem recenterDisk_fderiv (a z v : E) :
    fderiv ℝ (recenterDisk a) z v = v - (2*inner ℝ z v) • a := by
  have hD := (hasFDerivAt_id z).add
    (((hasFDerivAt_const (1:ℝ) z).sub (hasStrictFDerivAt_norm_sq z).hasFDerivAt).smul_const a)
  have hh : HasFDerivAt (recenterDisk a) _ z := hD
  rw [hh.fderiv]
  simp [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    sub_eq_add_neg,neg_smul]

theorem recenterDisk_rank {a z : E} (ha : ‖a‖ < 1/2) (hz : ‖z‖ ≤ 1) :
    Injective (fderiv ℝ (recenterDisk a) z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [recenterDisk_fderiv] at hv
  have heq := congrArg norm (sub_eq_zero.mp hv)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at heq
  have hb : |inner ℝ z v| ≤ ‖v‖ :=
    (abs_real_inner_le_norm z v).trans (by nlinarith [norm_nonneg v])
  by_contra hne
  have hpos := norm_pos_iff.mpr hne
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
    (norm_nonneg a)
  rw [← heq] at hle
  nlinarith [mul_lt_mul_of_pos_left ha hpos]

theorem recenterDisk_surjOn {a : E} (ha : ‖a‖ < 1/2) :
    SurjOn (recenterDisk a) (closedBall 0 1) (closedBall 0 1) := by
  let V := recenterDisk a '' ball 0 1
  have hVB : V ⊆ ball 0 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact mem_ball_zero_iff.mpr (recenterDisk_inside ha (mem_ball_zero_iff.mp hz))
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    let L := fderiv ℝ (recenterDisk a) z
    have hi := recenterDisk_rank ha (mem_ball_zero_iff.mp hz).le
    let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
    have hF : HasStrictFDerivAt (recenterDisk a) (e : E →L[ℝ] E) z :=
      (recenterDisk_smooth a).contDiffAt.hasStrictFDerivAt (by simp)
    let H := hF.toOpenPartialHomeomorph (recenterDisk a)
    have hzH : z ∈ H.source := hF.mem_toOpenPartialHomeomorph_source
    apply mem_of_superset ((H.isOpen_image_of_subset_source (isOpen_ball.inter H.open_source)
      inter_subset_right).mem_nhds (mem_image_of_mem H ⟨hz,hzH⟩))
    exact image_mono inter_subset_left
  have hCompact : IsCompact (recenterDisk a '' closedBall 0 1) :=
    (isCompact_closedBall (0:E) 1).image (recenterDisk_smooth a).continuous
  have hVeq : V = ball 0 1 ∩ (recenterDisk a '' closedBall 0 1) := by
    apply Subset.antisymm
    · exact subset_inter hVB (image_mono ball_subset_closedBall)
    · rintro _ ⟨h, z,hz,rfl⟩
      have hzn := mem_closedBall_zero_iff.mp hz
      rcases lt_or_eq_of_le hzn with hl | he
      · exact ⟨z,mem_ball_zero_iff.mpr hl,rfl⟩
      · rw [recenterDisk_circle a he] at h
        exact ((mem_ball_zero_iff.mp h).ne he).elim
  have hNe : ((ball 0 1 : Set E) ∩ V).Nonempty := by
    have h0 := mem_ball_self (x := (0 : E)) one_pos
    let x := recenterDisk a 0
    have hx : x ∈ V := ⟨0,h0,rfl⟩
    exact ⟨x,hVB hx,hx⟩
  have hAll : (ball (0:E) 1) ⊆ V := by
    have hPre := (convex_ball (0:E) (1:ℝ)).isPreconnected
    intro z hz
    by_contra hn
    obtain ⟨w,hw,hwV,hwo⟩ := hPre V (recenterDisk a '' closedBall 0 1)ᶜ hV
      hCompact.isClosed.isOpen_compl (fun x hx => by
        by_cases he : x ∈ recenterDisk a '' closedBall 0 1
        · exact Or.inl (hVeq.symm ▸ ⟨hx,he⟩)
        · exact Or.inr he) hNe ⟨z,hz,fun h => hn (hVeq.symm ▸ ⟨hz,h⟩)⟩
    exact hwo ((hVeq ▸ hwV).2)
  intro z hz
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | he
  · obtain ⟨x,hx,he⟩ := hAll (mem_ball_zero_iff.mpr hlt)
    exact ⟨x,ball_subset_closedBall hx,he⟩
  · exact ⟨z,hz,recenterDisk_circle a he⟩

end Poincare4D.H1.Handle.I3C
