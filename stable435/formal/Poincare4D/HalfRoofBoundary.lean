import Poincare4D.CutFoldAway

/-! Whole boundary behavior of the actual half-outside radial collar.
The roof is the literal convex half-disk roof, not a prescribed endpoint. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutFoldBoundaryHomeomorph
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge ParentHalfOutsideCollar

private theorem interior_halfPlane (b : Bool) :
    interior {v : Plane | sideCondition b (GlobalSelfPlumbing.center b+v)} =
      {v | if b then (GlobalSelfPlumbing.center b+v).re < 0
        else 0 < (GlobalSelfPlumbing.center b+v).re} := by
  have ho : IsOpenMap (fun v : Plane => (GlobalSelfPlumbing.center b+v).re) :=
    (isOpenMap_fst.comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap).comp
      (Homeomorph.addLeft (GlobalSelfPlumbing.center b)).isOpenMap
  have hc : Continuous (fun v : Plane => (GlobalSelfPlumbing.center b+v).re) :=
    Complex.continuous_re.comp (continuous_const.add continuous_id)
  cases b
  · change interior ((fun v : Plane => (GlobalSelfPlumbing.center false+v).re) ⁻¹' Ici (0:ℝ)) = _
    rw [← ho.preimage_interior_eq_interior_preimage hc,interior_Ici]
    rfl
  · change interior ((fun v : Plane => (GlobalSelfPlumbing.center true+v).re) ⁻¹' Iic (0:ℝ)) = _
    rw [← ho.preimage_interior_eq_interior_preimage hc,interior_Iic]
    rfl

theorem mem_interior_shiftedHalf_iff (b : Bool) (v : Plane) :
    v ∈ interior (shiftedHalf b) ↔
      ‖GlobalSelfPlumbing.center b+v‖ < 3 ∧
        (if b then (GlobalSelfPlumbing.center b+v).re < 0
          else 0 < (GlobalSelfPlumbing.center b+v).re) := by
  rw [shiftedHalf,interior_inter,
    interior_closedBall (-GlobalSelfPlumbing.center b) (by norm_num : (3:ℝ) ≠ 0),interior_halfPlane]
  simp only [mem_inter_iff,mem_ball,dist_eq_norm,sub_neg_eq_add,mem_ofPred_eq]
  rw [add_comm v]

/-- The original collar's time is strictly below its true roof exactly
when the literal radial vector is in the actual half-disk interior. -/
theorem time_lt_one_iff_radial_interior (b : Bool) (q : RaySource) :
    (q.2:ℝ) < 1 ↔ rayScale b q • (q.1:Plane) ∈ interior (shiftedHalf b) := by
  rw [← gauge_lt_one_iff_mem_interior (convex_shiftedHalf b) (shiftedHalf_mem_nhds b),
    gauge_smul_of_nonneg (by linarith [one_le_rayScale b q] : 0 ≤ rayScale b q)]
  let g := gauge (shiftedHalf b) (q.1:Plane)
  have hg : 0 < g := inv_pos.mp (roof_pos b q.1)
  have hgl : g < 1 := by
    have h := gauge_shiftedHalf_le_norm b (q.1:Plane)
    rw [mem_sphere_zero_iff_norm.mp q.1.property] at h
    exact h.trans_lt (by norm_num : portRadius < (1:ℝ))
  have hmul : g * roof b q.1 = 1 := mul_inv_cancel₀ hg.ne'
  have he : rayScale b q*g = g+(q.2:ℝ)*(1-g) := by
    dsimp [rayScale]
    linear_combination (q.2:ℝ)*hmul
  change (q.2:ℝ) < 1 ↔ rayScale b q*g < 1
  rw [he]
  constructor <;> intro h <;> nlinarith

/-- Away from the imaginary cut plane, reaching the actual roof is
exactly reaching the original radius-three base boundary. -/
theorem halfCollar_time_one_iff_outer (b : Bool) (z : sphere (0:Plane) portRadius)
    (w : ParentHalfOutsideCollar.NormalDisk) (t : unitInterval)
    (hre : (((halfCollarHomeomorph b ((z,w),t)).val.1 : Plane)).re ≠ 0) :
    t = 1 ↔ ‖((halfCollarHomeomorph b ((z,w),t)).val.1 : Plane)‖ = 3 := by
  let p := halfCollarHomeomorph b ((z,w),t)
  have hn : ‖(p.val.1:Plane)‖ ≤ 3 := mem_closedBall_zero_iff.mp p.val.1.property.1
  have hstrict : if b then (p.val.1:Plane).re < 0 else 0 < (p.val.1:Plane).re := by
    have hweak := p.property
    cases b
    · change 0 ≤ (p.val.1:Plane).re at hweak
      exact lt_of_le_of_ne hweak (Ne.symm hre)
    · change (p.val.1:Plane).re ≤ 0 at hweak
      exact lt_of_le_of_ne hweak hre
  have ht : (t:ℝ) < 1 ↔ ‖(p.val.1:Plane)‖ < 3 := by
    rw [time_lt_one_iff_radial_interior b (z,t),mem_interior_shiftedHalf_iff]
    change (‖(p.val.1:Plane)‖ < 3 ∧ _) ↔ ‖(p.val.1:Plane)‖ < 3
    exact and_iff_left hstrict
  constructor
  · intro h
    have hnot : ¬ (t:ℝ) < 1 := by rw [h]; simp
    have hle := le_of_not_gt (fun h => hnot (ht.mpr h))
    exact le_antisymm hn hle
  · intro h
    have hnot : ¬ (t:ℝ) < 1 := by intro ht'; exact (ne_of_lt (ht.mp ht')) h
    apply Subtype.ext
    exact le_antisymm t.property.2 (le_of_not_gt hnot)

end Poincare4D.CutFoldBoundaryHomeomorph
