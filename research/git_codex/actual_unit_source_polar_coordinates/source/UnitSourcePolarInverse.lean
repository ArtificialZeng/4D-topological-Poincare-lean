import UnitSourcePolarJet

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitSourcePolarCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

lemma source_polar_partial (theta0 : Circle) (a : ℝ) (ha : 0<a) :
    Nonempty (SourcePolarData theta0 a) := by
  let F := sourcePolar theta0
  let A := sourceCLE theta0
  have hf : ContDiffAt ℝ ∞ F sourceCenter := (source_polar_smooth theta0).contDiffAt
  have hd : HasFDerivAt F (A : Plane →L[ℝ] ℂ) sourceCenter := source_polar_derivative theta0
  have he : {q : Plane | ∃ B : Plane ≃L[ℝ] ℂ,
      (B : Plane →L[ℝ] ℂ)=fderiv ℝ F q}∈𝓝 sourceCenter := by
    have hn := A.nhds
    rw [← hd.fderiv] at hn
    exact (hf.continuousAt_fderiv (by simp)).preimage_mem_nhds hn
  obtain ⟨D,hD,hDo,hD0⟩ := _root_.mem_nhds_iff.mp he
  let C : Set Plane := {q | |q.2|<min (a/2) (1/2)}
  have hC : IsOpen C := isOpen_lt (by fun_prop) continuous_const
  have hC0 : sourceCenter∈C := by
    change |(0 : ℝ)|<min (a/2) (1/2)
    rw [abs_zero]
    exact lt_min (half_pos ha) (by norm_num)
  let W := D∩C
  have hW : IsOpen W := hDo.inter hC
  have hW0 : sourceCenter∈W := ⟨hD0,hC0⟩
  let E := hf.toOpenPartialHomeomorph F hd (by simp)
  let R := E.restr W
  have hR0 : sourceCenter∈R.source := by
    change sourceCenter∈E.source∩interior W
    rw [hW.interior_eq]
    exact ⟨hf.mem_toOpenPartialHomeomorph_source hd (by simp),hW0⟩
  have hs : R.source⊆W := fun _ hq => interior_subset hq.2
  have hc : ContDiffOn ℝ ∞ (R : Plane → ℂ) R.source :=
    (source_polar_smooth theta0).contDiffOn
  have hi : ContDiffOn ℝ ∞ (R.symm : ℂ → Plane) R.target := by
    intro z hz
    have hw := R.map_target hz
    obtain ⟨B,hB⟩ := hD (hs hw).1
    apply (R.contDiffAt_symm (f₀' := B) hz ?_ ?_).contDiffWithinAt
    · change HasFDerivAt F (B : Plane →L[ℝ] ℂ) (R.symm z)
      rw [hB]
      exact ((source_polar_smooth theta0).differentiable (by simp) _).hasFDerivAt
    · exact (hc _ hw).contDiffAt (R.open_source.mem_nhds hw)
  let P : PartialDiffeomorph planeModel (𝓘(ℝ,ℂ)) Plane ℂ ∞ := {
    toPartialEquiv := R.toPartialEquiv
    open_source := R.open_source
    open_target := R.open_target
    contMDiffOn_toFun := hc.contMDiffOn
    contMDiffOn_invFun := hi.contMDiffOn }
  have hp : ∀ q,P q=sourcePolar theta0 q := fun _ => rfl
  have hclock : ∀ q∈P.source,|q.2|<min (a/2) (1/2) := fun _ hq => (hs hq).2
  have hnorm : ∀ q∈P.source,‖P q‖=1-q.2 := by
    intro q hq
    rw [hp]
    apply source_polar_norm
    have hh := lt_of_lt_of_le (hclock q hq) (min_le_right _ _)
    linarith [le_abs_self q.2]
  refine ⟨{ chart := P
            formula := hp
            center_source := hR0
            center_value := ?_
            clock := hclock
            norm_formula := hnorm
            disk_iff := ?_
            interior_iff := ?_
            boundary_iff := ?_ }⟩
  · rw [hp,source_polar_center]
  · intro q hq
    rw [mem_closedBall_zero_iff,hnorm q hq]
    constructor <;> intro hh <;> linarith
  · intro q hq
    rw [mem_ball_zero_iff,hnorm q hq]
    constructor <;> intro hh <;> linarith
  · intro q hq
    rw [mem_sphere_zero_iff_norm,hnorm q hq]
    constructor <;> intro hh <;> linarith
end Poincare4D.ActualUnitSourcePolarCoordinates
#print axioms Poincare4D.ActualUnitSourcePolarCoordinates.source_polar_partial
