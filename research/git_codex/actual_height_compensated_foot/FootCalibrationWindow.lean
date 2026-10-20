import RelativeNormalHeightCalibration
import SourceSafeRetainedHalfspaceChart
import ActualCompactEndCollar

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualHeightCompensatedFoot

open RelativeNormalHeightCalibration

/-- Keep the output of the genuine scalar-normal calibration inside a
prescribed actual endpoint chart window. The entire closed input rectangle
is produced internally; input smallness alone would not control the retimed
output coordinate. -/
theorem exists_calibration_in_endpoint_window
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (c : ℝ) (hd : deriv h c ≠ 0)
    (d : ℝ) (hdpos : 0 < d) :
    ∃ Ψ : PartialDiffeomorph NormalPlaneModel NormalPlaneModel
        (ℝ × ℝ) (ℝ × ℝ) ∞,
      (∀ z ∈ Ψ.source, (Ψ z).2 = z.2 ∧ h (Ψ z).1 + (Ψ z).2 = h z.1) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < d ∧
        (∀ t ν : ℝ, |t-c| ≤ ε → |ν| ≤ ε →
          (t,ν) ∈ Ψ.source ∧ |(Ψ (t,ν)).1-c| < d) ∧
        (∀ t : ℝ, |t-c| ≤ ε → Ψ (t,0) = (t,0)) := by
  obtain ⟨Ψ,hc,hread,η,hη,hrect,haxis⟩ :=
    exists_relative_normal_height_calibration hh c hd
  have hcenter : Ψ (c,0) = (c,0) := haxis c (by simpa using hη)
  let O : Set (ℝ × ℝ) := Ψ.source ∩ {z | |(Ψ z).1-c| < d}
  have hO : IsOpen O := by
    change IsOpen (Ψ.source ∩ Ψ ⁻¹' {z : ℝ × ℝ | |z.1-c| < d})
    apply Ψ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage Ψ.open_source
    exact isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
      continuous_const
  have hxO : (c,0) ∈ O := by
    refine ⟨hc,?_⟩
    change |(Ψ (c,0)).1-c| < d
    simp only [hcenter,sub_self,abs_zero]
    exact hdpos
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
  let ε : ℝ := min (δ/2) (min (η/2) (d/2))
  have hε : 0 < ε := lt_min (half_pos hδ) (lt_min (half_pos hη) (half_pos hdpos))
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hεη : ε < η :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  have hεd : ε < d :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hdpos)
  refine ⟨Ψ,hread,ε,hε,hεd,?_,?_⟩
  · intro t ν ht hν
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero]
    exact max_lt (ht.trans_lt hεδ) (hν.trans_lt hεδ)
  · intro t ht
    exact haxis t (ht.trans_lt hεη)

end Poincare4D.ActualHeightCompensatedFoot
