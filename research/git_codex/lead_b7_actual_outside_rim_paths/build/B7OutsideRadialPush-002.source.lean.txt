import B7OutsidePuncturedDisk

noncomputable section
open Set Metric Topology
open scoped BigOperators
namespace Poincare4D.B7PositiveRoot
open GlobalSelfPlumbing (Plane portRadius)
open FiniteKinkPorts (Label outsideBase outerRadius center_separation port_base_norm_le
  port_base_dist_ge)

private theorem portRadius_pos : 0 < portRadius := by norm_num [portRadius]

private theorem norm_sub_center_pos {n : ℕ} {x : Plane} (hx : x ∈ puncturedOutsideDisk n)
    (a : Label n) : 0 < ‖x - FiniteKinkPorts.center a‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hx.2 ⟨a,h.symm⟩))

private def radialCorrection {n : ℕ} (a : Label n) (x : Plane) : Plane :=
  (max 1 (portRadius / ‖x - FiniteKinkPorts.center a‖) - 1) •
    (x - FiniteKinkPorts.center a)

/-- The radial correction at each original center has support in its own open port disk. -/
def pushOutsideHoles (n : ℕ) (x : Plane) : Plane :=
  x + ∑ a : Label n, radialCorrection a x

theorem continuousOn_pushOutsideHoles (n : ℕ) :
    ContinuousOn (pushOutsideHoles n) (puncturedOutsideDisk n) := by
  apply continuousOn_id.add
  apply continuousOn_finsetSum
  intro a _
  have hs : ContinuousOn (fun x : Plane => x - FiniteKinkPorts.center a) (puncturedOutsideDisk n) :=
    continuousOn_id.sub continuousOn_const
  have hq : ContinuousOn (fun x : Plane => portRadius / ‖x - FiniteKinkPorts.center a‖)
      (puncturedOutsideDisk n) :=
    continuousOn_const.div hs.norm (fun x hx => (norm_sub_center_pos hx a).ne')
  have hm : ContinuousOn (fun x : Plane => max 1 (portRadius / ‖x - FiniteKinkPorts.center a‖))
      (puncturedOutsideDisk n) := continuousOn_const.sup' hq
  exact (hm.sub continuousOn_const).smul hs

private theorem radialCorrection_eq_zero {n : ℕ} (a : Label n) {x : Plane}
    (hx : portRadius ≤ dist x (FiniteKinkPorts.center a)) : radialCorrection a x = 0 := by
  rw [dist_eq_norm] at hx
  have hp := portRadius_pos.trans_le hx
  have hq : portRadius / ‖x - FiniteKinkPorts.center a‖ ≤ 1 :=
    (div_le_iff₀ hp).mpr (by simpa only [one_mul] using hx)
  rw [radialCorrection, max_eq_left hq, sub_self, zero_smul]

theorem outsideBase_subset_puncturedOutsideDisk (n : ℕ) :
    outsideBase n ⊆ puncturedOutsideDisk n := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rintro ⟨a,ha⟩
  exact hx.2 (mem_iUnion.mpr ⟨a,ha ▸ mem_ball_self portRadius_pos⟩)

theorem pushOutsideHoles_fixed (n : ℕ) : EqOn (pushOutsideHoles n) id (outsideBase n) := by
  intro x hx
  rw [pushOutsideHoles, Finset.sum_eq_zero, add_zero, id_eq]
  intro a _
  apply radialCorrection_eq_zero a
  exact not_lt.mp (fun h => hx.2 (mem_iUnion.mpr ⟨a,mem_ball.mpr h⟩))

private theorem far_from_other_center {n : ℕ} {x : Plane} {a b : Label n} (hab : a ≠ b)
    (hxa : dist x (FiniteKinkPorts.center a) < portRadius) :
    portRadius ≤ dist x (FiniteKinkPorts.center b) := by
  have ht := dist_triangle (FiniteKinkPorts.center a) x (FiniteKinkPorts.center b)
  rw [dist_comm (FiniteKinkPorts.center a) x] at ht
  have hc := center_separation a b hab
  norm_num [portRadius] at hxa ⊢
  linarith

private theorem pushOutsideHoles_inside {n : ℕ} {x : Plane} (hx : x ∈ puncturedOutsideDisk n)
    (a : Label n) (ha : dist x (FiniteKinkPorts.center a) < portRadius) :
    pushOutsideHoles n x =
      FiniteKinkPorts.center a + (portRadius / ‖x - FiniteKinkPorts.center a‖) •
        (x - FiniteKinkPorts.center a) := by
  classical
  have hn : 1 ≤ portRadius / ‖x - FiniteKinkPorts.center a‖ :=
    (le_div_iff₀ (norm_sub_center_pos hx a)).mpr (by simpa only [one_mul, dist_eq_norm] using ha.le)
  rw [pushOutsideHoles, Finset.sum_eq_single a, radialCorrection, max_eq_right hn, sub_smul,
    one_smul]
  · abel
  · intro b _ hba
    exact radialCorrection_eq_zero b (far_from_other_center hba.symm ha)
  · simp

/-- The explicit push takes values in the original closed punctured outside, including
the original port circles. -/
theorem mapsTo_pushOutsideHoles (n : ℕ) :
    MapsTo (pushOutsideHoles n) (puncturedOutsideDisk n) (outsideBase n) := by
  intro x hx
  by_cases hxo : x ∈ outsideBase n
  · rw [pushOutsideHoles_fixed n hxo]
    exact hxo
  have hball : x ∈ ⋃ a : Label n, ball (FiniteKinkPorts.center a) portRadius := by
    by_contra h
    exact hxo ⟨hx.1,h⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hball
  rw [pushOutsideHoles_inside hx a (mem_ball.mp ha)]
  have hp := norm_sub_center_pos hx a
  have hz : ‖(portRadius / ‖x - FiniteKinkPorts.center a‖) • (x - FiniteKinkPorts.center a)‖ =
      portRadius := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos portRadius_pos hp),
      div_mul_cancel₀ _ hp.ne']
  let z : sphere (0 : Plane) portRadius := ⟨_, mem_sphere_zero_iff_norm.mpr hz⟩
  change FiniteKinkPorts.center a + (z : Plane) ∈ outsideBase n
  refine ⟨mem_closedBall_zero_iff.mpr ((port_base_norm_le a z).trans ?_), ?_⟩
  · unfold outerRadius
    linarith
  · rintro h
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    exact (not_lt_of_ge (port_base_dist_ge a b z)) (mem_ball.mp hb)

theorem image_pushOutsideHoles (n : ℕ) :
    pushOutsideHoles n '' puncturedOutsideDisk n = outsideBase n := by
  refine (mapsTo_pushOutsideHoles n).image_subset.antisymm ?_
  intro x hx
  exact ⟨x,outsideBase_subset_puncturedOutsideDisk n hx,pushOutsideHoles_fixed n hx⟩

/-- Path connectedness of the literal planar outside of the actual finite kinky block. -/
theorem isPathConnected_outsideBase (n : ℕ) : IsPathConnected (outsideBase n) := by
  rw [← image_pushOutsideHoles n]
  exact (isPathConnected_puncturedOutsideDisk n).image' (continuousOn_pushOutsideHoles n)

end Poincare4D.B7PositiveRoot
