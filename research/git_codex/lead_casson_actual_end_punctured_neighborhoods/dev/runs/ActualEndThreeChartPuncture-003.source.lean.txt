import ActualRegularEndFrontierChart
import DifferentialGeometry.Topology.ClosedBall.OpenAnnulus
import DifferentialGeometry.Topology.Sphere.SphereSimplyConnected

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier
open Set Metric Topology
open HalfSpaceCollar (E3)

private def normalizeBall (z : E3) (r : ℝ) (hr : 0 < r) : E3 ≃ₜ E3 where
  toFun x := r⁻¹ • (x - z)
  invFun v := r • v + z
  left_inv x := by
    change r • (r⁻¹ • (x - z)) + z = x
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  right_inv v := by
    change r⁻¹ • (r • v + z - z) = v
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isSimplyConnected_puncturedThreeBall (z : E3) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball z r \ {z}) := by
  let e := normalizeBall z r hr
  let U : Set E3 := {x | 0 < ‖x‖ ∧ ‖x‖ < 1}
  let : SimplyConnectedSpace (sphere (0 : E3) 1) :=
    DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (by decide : 2 ≤ 2)
  let : SimplyConnectedSpace U :=
    DifferentialGeometry.Topology.simplyConnectedSpace_annulus (by norm_num) (by norm_num)
  have hU (x : E3) : x ∈ ball z r \ {z} ↔ e x ∈ U := by
    have hread : e x = (r⁻¹ • (x - z) : E3) := rfl
    have hnorm : ‖e x‖ = ‖x - z‖ / r := by
      rw [hread, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_mul_inv, mul_comm]
    have hpos : 0 < ‖e x‖ ↔ x ≠ z := by
      rw [hnorm, div_pos_iff_of_pos_right hr, norm_pos_iff, sub_ne_zero]
    have hsmall : ‖e x‖ < 1 ↔ ‖x - z‖ < r := by
      rw [hnorm, div_lt_iff₀ hr, one_mul]
    change (dist x z < r ∧ x ≠ z) ↔ (0 < ‖e x‖ ∧ ‖e x‖ < 1)
    rw [dist_eq_norm, hpos, hsmall, and_comm]
  exact (Homeomorph.subtype e hU).toHomotopyEquiv.simplyConnectedSpace

/-- A single three-dimensional chart supplies arbitrarily small simply
connected punctured neighborhoods at the identical point. -/
theorem exists_puncturedThreeChartNeighborhood {Y : Type*} [TopologicalSpace Y]
    (c : OpenPartialHomeomorph Y E3) {p : Y} (hp : p ∈ c.source)
    {O : Set Y} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ V : Set Y, IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ IsSimplyConnected (V \ {p}) := by
  have hx : c p ∈ c.target ∩ c.symm ⁻¹' O :=
    ⟨c.map_source hp, by simpa only [mem_preimage, c.left_inv hp] using hpO⟩
  obtain ⟨r,hr,hrO⟩ := Metric.mem_nhds_iff.mp ((c.isOpen_inter_preimage_symm hO).mem_nhds hx)
  let B := ball (c p) r
  have hBt : B ⊆ c.target := hrO.trans inter_subset_left
  let V := c.symm '' B
  have hV : V = c.source ∩ c ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨c.map_target (hBt hx), by simpa only [mem_preimage, c.right_inv (hBt hx)] using hx⟩
    · rintro ⟨hy,hyB⟩
      exact ⟨c y,hyB,c.left_inv hy⟩
  have hVo : IsOpen V := by
    rw [hV]
    exact c.isOpen_inter_preimage isOpen_ball
  refine ⟨V,hVo,⟨c p,mem_ball_self hr,c.left_inv hp⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hrO hx).2
  let P : Set E3 := B \ {c p}
  let i : P → c.target := fun x => ⟨x.val,hBt x.property.1⟩
  have hi : IsEmbedding i := by
    apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    exact IsEmbedding.subtypeVal
  let f : P → Y := Subtype.val ∘ c.symm.toHomeomorphSourceTarget ∘ i
  have hf : IsEmbedding f :=
    (IsEmbedding.subtypeVal.comp c.symm.toHomeomorphSourceTarget.isEmbedding).comp hi
  have hR : range f = V \ {p} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      refine ⟨⟨x.val,x.property.1,rfl⟩,?_⟩
      intro h
      apply x.property.2
      change c.symm x.val = p at h
      simpa only [mem_singleton_iff, c.right_inv (hBt x.property.1)] using congrArg c h
    · rintro ⟨⟨x,hx,rfl⟩,hne⟩
      refine ⟨⟨x,hx,?_⟩,rfl⟩
      rintro (he : x = c p)
      exact hne (he ▸ c.left_inv hp)
  let : SimplyConnectedSpace P := isSimplyConnected_puncturedThreeBall (c p) hr
  rw [← hR]
  exact hf.toHomeomorph.toHomotopyEquiv.symm.simplyConnectedSpace

end Poincare4D.ActualFrontier
