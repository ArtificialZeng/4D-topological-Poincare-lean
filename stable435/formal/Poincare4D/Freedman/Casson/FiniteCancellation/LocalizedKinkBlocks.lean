import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPairBase

/-! Compact, pairwise separated copies of every actual single plumbing inside
an arbitrary finite parent. The radial map fixes the ENTIRE old common
corridor; no tube, splitting, or cancellation certificate is an input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryFinite
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge.SingleKink

/-- Conjugate the accepted explicit radial homeomorphism by a fixed dilation.
It sends radius three to 7/4 and fixes the whole radius-3/2 disk. -/
def smallRadial : Plane ≃ₜ Plane :=
  ((Homeomorph.smulOfNeZero (4 / 3 : ℝ) (by norm_num)).trans radialHomeomorph).trans
    (Homeomorph.smulOfNeZero (3 / 4 : ℝ) (by norm_num))

theorem smallRadial_fixed {z : Plane} (hz : ‖z‖ ≤ 3 / 2) : smallRadial z = z := by
  change (3 / 4 : ℝ) • radialHomeomorph ((4 / 3 : ℝ) • z) = z
  have hh : ‖(4 / 3 : ℝ) • z‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<4/3)]
    linarith
  rw [radialHomeomorph_fixed hh, smul_smul]
  norm_num

theorem smallRadial_norm_outer {z : Plane} (hz : 3 / 2 ≤ ‖z‖) :
    ‖smallRadial z‖ = (‖z‖ + 15 / 2) / 6 := by
  have hh : 2 ≤ ‖(4 / 3 : ℝ) • z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<4/3)]
    linarith
  change ‖(3 / 4 : ℝ) • radialMap ((4 / 3 : ℝ) • z)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<3/4),
    norm_radialMap_outer hh, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<4/3)]
  ring

theorem smallRadial_outer_three {z : Plane} (hz : ‖z‖ = 3) :
    smallRadial z = (7 / 12 : ℝ) • z := by
  change (3 / 4 : ℝ) • radialMap ((4 / 3 : ℝ) • z) = _
  have hh : ‖(4 / 3 : ℝ) • z‖ = 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<4/3), hz]
    norm_num
  rw [radialMap_outer (by rw [hh]; norm_num), hh, smul_smul, smul_smul]
  norm_num

theorem smallRadial_norm_le_iff (z : Plane) :
    ‖smallRadial z‖ ≤ 7 / 4 ↔ ‖z‖ ≤ 3 := by
  by_cases hz : ‖z‖ ≤ 3 / 2
  · rw [smallRadial_fixed hz]
    constructor <;> intro h <;> linarith
  · rw [smallRadial_norm_outer (lt_of_not_ge hz).le]
    constructor <;> intro h <;> linarith

theorem smallRadial_norm_le_inner_iff (z : Plane) :
    ‖smallRadial z‖ ≤ 3 / 2 ↔ ‖z‖ ≤ 3 / 2 := by
  by_cases hz : ‖z‖ ≤ 3 / 2
  · rw [smallRadial_fixed hz]
  · rw [smallRadial_norm_outer (lt_of_not_ge hz).le]
    constructor <;> intro h <;> linarith

theorem corridor_norm_lt {z : Plane} (hz : z ∈ TwoKinkGeneratorTubes.corridor) :
    ‖z‖ < 3 / 2 := by
  have hrs : z.re ^ 2 < (11 / 8 : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg z.re) (by norm_num)).mpr hz.1
  have his : z.im ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg z.im) (by norm_num)).mpr hz.2
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply] at hn
  nlinarith [norm_nonneg z]

theorem smallRadial_corridor {z : Plane} (hz : z ∈ TwoKinkGeneratorTubes.corridor) :
    smallRadial z = z := smallRadial_fixed (corridor_norm_lt hz).le

private theorem norm_le_inner_of_hole (b : Bool) {z : Plane}
    (hz : z ∈ ball (center b) portRadius) : ‖z‖ ≤ 3 / 2 := by
  have ht := dist_triangle z (center b) 0
  rw [dist_zero_right, dist_zero_right, norm_center] at ht
  have hd := mem_ball.mp hz
  norm_num [portRadius] at hd
  linarith

theorem smallRadial_mem_hole_iff (b : Bool) (z : Plane) :
    smallRadial z ∈ ball (center b) portRadius ↔ z ∈ ball (center b) portRadius := by
  by_cases hz : ‖z‖ ≤ 3 / 2
  · rw [smallRadial_fixed hz]
  · constructor
    · intro h
      exact (hz ((smallRadial_norm_le_inner_iff z).mp (norm_le_inner_of_hole b h))).elim
    · intro h
      exact (hz (norm_le_inner_of_hole b h)).elim

variable {n : ℕ}

/-- The same translation used by the actual finite generator tube construction. -/
def blockBase (k : Fin n) (z : Plane) : Plane :=
  FiniteKinkGeneratorTubes.translation k (smallRadial z)

theorem blockBase_fixed_corridor (k : Fin n) {z : Plane}
    (hz : z ∈ TwoKinkGeneratorTubes.corridor) :
    blockBase k z = FiniteKinkGeneratorTubes.translation k z := by
  rw [blockBase, smallRadial_corridor hz]

theorem blockBase_re (k : Fin n) (z : Plane) :
    (blockBase k z).re = 4 * (k.val : ℝ) + (smallRadial z).re := by
  rfl

theorem blockBase_mem_disk (k : Fin n) {z : Plane} (hz : ‖z‖ ≤ 3) :
    blockBase k z ∈ closedBall (FiniteKinkGeneratorTubes.blockCenter k) (7 / 4) := by
  change dist (FiniteKinkGeneratorTubes.blockCenter k + smallRadial z)
    (FiniteKinkGeneratorTubes.blockCenter k) ≤ 7 / 4
  simpa only [dist_eq_norm, add_sub_cancel_left] using (smallRadial_norm_le_iff z).mpr hz

theorem disjoint_block_disks : Pairwise (fun k j : Fin n =>
    Disjoint (closedBall (FiniteKinkGeneratorTubes.blockCenter k) (7 / 4))
      (closedBall (FiniteKinkGeneratorTubes.blockCenter j) (7 / 4))) := by
  intro k j hkj
  rw [disjoint_left]
  intro z hzk hzj
  have hk : |z.re - 4 * (k.val : ℝ)| ≤ 7 / 4 :=
    by simpa [Complex.sub_re, FiniteKinkGeneratorTubes.blockCenter] using
      (Complex.abs_re_le_norm _).trans (show ‖z - FiniteKinkGeneratorTubes.blockCenter k‖ ≤ 7/4 from
        by simpa [dist_eq_norm] using hzk)
  have hj : |z.re - 4 * (j.val : ℝ)| ≤ 7 / 4 :=
    by simpa [Complex.sub_re, FiniteKinkGeneratorTubes.blockCenter] using
      (Complex.abs_re_le_norm _).trans (show ‖z - FiniteKinkGeneratorTubes.blockCenter j‖ ≤ 7/4 from
        by simpa [dist_eq_norm] using hzj)
  have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  have he : (k.val : ℝ) + 1 ≤ j.val ∨ (j.val : ℝ) + 1 ≤ k.val := by
    rcases lt_or_gt_of_ne hne with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hk' := abs_le.mp hk
  have hj' := abs_le.mp hj
  rcases he with he | he <;> linarith

theorem blockBase_not_other_hole (k j : Fin n) (hkj : k ≠ j) (b : Bool)
    {z : Plane} (hz : ‖z‖ ≤ 3) :
    blockBase k z ∉ ball (FiniteKinkPorts.center (j,b)) portRadius := by
  intro h
  have hn := (smallRadial_norm_le_iff z).mpr hz
  have hs := abs_le.mp ((Complex.abs_re_le_norm (smallRadial z)).trans hn)
  have hd : |(blockBase k z - FiniteKinkPorts.center (j,b)).re| < portRadius :=
    (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using h)
  have hd' := abs_lt.mp hd
  rw [Complex.sub_re, blockBase_re] at hd'
  have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  have he : (k.val : ℝ) + 1 ≤ j.val ∨ (j.val : ℝ) + 1 ≤ k.val := by
    rcases lt_or_gt_of_ne hne with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  cases b <;> norm_num [FiniteKinkPorts.center, FiniteKinkPorts.centerReal, portRadius] at hd'
  all_goals rcases he with he | he <;> linarith

theorem blockBase_mem_base (k : Fin n) {z : Plane} (hz : z ∈ outsideBase) :
    blockBase k z ∈ FiniteKinkPorts.outsideBase n := by
  have hz3 : ‖z‖ ≤ 3 := mem_closedBall_zero_iff.mp hz.1
  have hn := (smallRadial_norm_le_iff z).mpr hz3
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · have ht := norm_add_le (FiniteKinkGeneratorTubes.blockCenter k) (smallRadial z)
    have hc : ‖FiniteKinkGeneratorTubes.blockCenter k‖ = 4 * (k.val : ℝ) := by
      rw [FiniteKinkGeneratorTubes.blockCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (by norm_num) (Nat.cast_nonneg k.val)
    rw [hc] at ht
    have hkn : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    dsimp [blockBase, FiniteKinkGeneratorTubes.translation, FiniteKinkPorts.outerRadius]
    change ‖FiniteKinkGeneratorTubes.blockCenter k + smallRadial z‖ ≤ _
    linarith
  · rintro h
    obtain ⟨⟨j,b⟩,hb⟩ := mem_iUnion.mp h
    by_cases hkj : k = j
    · subst j
      have he : FiniteKinkPorts.center (k,b) =
          FiniteKinkGeneratorTubes.blockCenter k + center b :=
        (FiniteKinkGeneratorTubes.center_formula k b).symm
      rw [he] at hb
      change dist (FiniteKinkGeneratorTubes.blockCenter k + smallRadial z)
        (FiniteKinkGeneratorTubes.blockCenter k + center b) < portRadius at hb
      rw [dist_add_left] at hb
      exact TwoKinkGeneratorTubes.old_not_mem_hole b hz
        ((smallRadial_mem_hole_iff b z).mp hb)
    · exact blockBase_not_other_hole k j hkj b hz3 hb

/-- The actual full normal disk is unchanged. -/
def blockOutside (k : Fin n) : Outside → FiniteKinkPorts.Outside n :=
  fun p => (⟨blockBase k p.1, blockBase_mem_base k p.1.property⟩, p.2)

theorem continuous_blockOutside (k : Fin n) : Continuous (blockOutside k) :=
  (((FiniteKinkGeneratorTubes.translation k).continuous.comp
    (smallRadial.continuous.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk
    continuous_snd

theorem blockOutside_port (k : Fin n) (a : Ports) :
    blockOutside k (outsidePorts a) = FiniteKinkPorts.outsidePort ⟨(k,a.1),a.2⟩ := by
  apply Prod.ext
  · apply Subtype.ext
    change FiniteKinkGeneratorTubes.translation k
      (smallRadial (center a.1 + (a.2.1 : Plane))) = _
    have hn : ‖center a.1 + (a.2.1 : Plane)‖ ≤ 3 / 2 := by
      have ht := norm_add_le (center a.1) (a.2.1 : Plane)
      rw [norm_center, mem_sphere_zero_iff_norm.mp a.2.1.property] at ht
      norm_num [portRadius] at ht
      linarith
    rw [smallRadial_fixed hn, FiniteKinkGeneratorTubes.translation_hole]
    rfl
  · rfl

end Poincare4D.CassonDesignRealization.ArbitraryFinite
