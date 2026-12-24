import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.CoreBoundaryMaps
import Mathlib.Geometry.Euclidean.Inversion.Basic

noncomputable section

/-! Target: actual puncture ≃ proper-homotopy Euclidean4.
Exact chart-tail coordinates; no recognition or smoothing assumption. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperRecognition
open Set Metric Topology DifferentialGeometry.Topology
open ProperCoreExtension
open scoped ContinuousMap
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

abbrev inv4 (x : Euclidean4) : Euclidean4 := EuclideanGeometry.inversion 0 1 x
abbrev Exterior : Set Euclidean4 := {x | 1 ≤ ‖x‖}
abbrev Tail (d : Disk 4 → M) : Set (Puncture d) := {x | x.val ∈ range d}

@[simp] theorem inv4_inv4 (x : Euclidean4) : inv4 (inv4 x) = x :=
  EuclideanGeometry.inversion_inversion 0 (by norm_num) x

@[simp] theorem norm_inv4 (x : Euclidean4) : ‖inv4 x‖ = 1 / ‖x‖ := by
  simpa only [dist_zero_right, one_pow] using
    EuclideanGeometry.dist_inversion_center (0 : Euclidean4) x 1

theorem inv4_ne_zero {x : Euclidean4} (hx : x ≠ 0) : inv4 x ≠ 0 := by
  change EuclideanGeometry.inversion 0 1 x ≠ 0
  exact mt (EuclideanGeometry.inversion_eq_center (by norm_num : (1 : ℝ) ≠ 0)).mp hx

@[simp] theorem inv4_sphere (b : sphere (0 : Euclidean4) 1) : inv4 b = b :=
  EuclideanGeometry.inversion_of_mem_sphere b.property

/-- Actual inverse chart-disk coordinate of a point of the punctured tail. -/
def tailCoord (d : Disk 4 → M) (hd : isChartDisk d) (x : Tail d) : Disk 4 :=
  hd.rangeHomeomorph.symm ⟨x.val.val, x.property⟩

theorem chart_tailCoord (d : Disk 4 → M) (hd : isChartDisk d) (x : Tail d) :
    d (tailCoord d hd x) = x.val.val :=
  congrArg Subtype.val (hd.rangeHomeomorph.apply_symm_apply ⟨x.val.val, x.property⟩)

theorem tailCoord_ne_zero (d : Disk 4 → M) (hd : isChartDisk d) (x : Tail d) :
    (tailCoord d hd x : Euclidean4) ≠ 0 := by
  intro hz
  have he : tailCoord d hd x = diskCenter 4 := Subtype.ext hz
  exact x.val.property ((chart_tailCoord d hd x).symm.trans (congrArg d he))

theorem continuous_tailCoord (d : Disk 4 → M) (hd : isChartDisk d) :
    Continuous (tailCoord d hd) :=
  hd.rangeHomeomorph.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

/-- Inverting a radius at least one gives a nonzero point of the closed disk. -/
def exteriorDisk (x : Exterior) : Disk 4 :=
  ⟨inv4 x, mem_closedBall_zero_iff.mpr (by
    rw [norm_inv4]
    exact (div_le_one (lt_of_lt_of_le zero_lt_one x.property)).mpr x.property)⟩

theorem exteriorDisk_ne_zero (x : Exterior) : (exteriorDisk x : Euclidean4) ≠ 0 :=
  inv4_ne_zero (by intro hx; have := x.property; norm_num [hx] at this)

theorem continuous_exteriorDisk : Continuous exteriorDisk := by
  apply Continuous.subtype_mk
  exact continuous_const.inversion continuous_const continuous_subtype_val
    (fun x => by intro hx; have := x.property; norm_num [hx] at this)

/-- The actual chart tail maps onto the closed Euclidean exterior by inversion. -/
def tailToExterior (d : Disk 4 → M) (hd : isChartDisk d) (x : Tail d) : Exterior :=
  ⟨inv4 (tailCoord d hd x), by
    change 1 ≤ ‖inv4 (tailCoord d hd x)‖
    rw [norm_inv4]
    exact (one_le_div (norm_pos_iff.mpr (tailCoord_ne_zero d hd x))).mpr
      (mem_closedBall_zero_iff.mp (tailCoord d hd x).property)⟩

/-- The inverse sends the Euclidean exterior into the original punctured chart. -/
def exteriorToTail (d : Disk 4 → M) (hd : isChartDisk d) (x : Exterior) : Tail d :=
  ⟨⟨d (exteriorDisk x), fun he => exteriorDisk_ne_zero x
    (congrArg (fun z : Disk 4 => (z : Euclidean4)) (hd.injective he))⟩,
    mem_range_self _⟩

/-- A genuine homeomorphism only of the known chart tail, not of the puncture. -/
def tailEquiv (d : Disk 4 → M) (hd : isChartDisk d) : Tail d ≃ₜ Exterior where
  toFun := tailToExterior d hd
  invFun := exteriorToTail d hd
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change d (exteriorDisk (tailToExterior d hd x)) = x.val.val
    have he : exteriorDisk (tailToExterior d hd x) = tailCoord d hd x := by
      apply Subtype.ext
      exact inv4_inv4 _
    rw [he]
    exact chart_tailCoord d hd x
  right_inv x := by
    apply Subtype.ext
    change inv4 (tailCoord d hd (exteriorToTail d hd x) : Euclidean4) = x.val
    have he : tailCoord d hd (exteriorToTail d hd x) = exteriorDisk x := by
      apply hd.injective
      exact chart_tailCoord d hd _
    rw [he]
    exact inv4_inv4 _
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.inversion continuous_const
      (continuous_subtype_val.comp (continuous_tailCoord d hd))
      (tailCoord_ne_zero d hd)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact hd.continuous.comp continuous_exteriorDisk

theorem isClosed_tail (d : Disk 4 → M) (hd : isChartDisk d) : IsClosed (Tail d) :=
  hd.isClosedEmbedding.isClosed_range.preimage continuous_subtype_val

theorem isClosed_exterior : IsClosed Exterior := isClosed_le continuous_const continuous_norm

/-- Native inversion has exactly the proposed radius-squared formula. -/
theorem inv4_formula (x : Euclidean4) : inv4 x = (‖x‖⁻¹) ^ 2 • x := by
  simp [inv4, EuclideanGeometry.inversion, dist_zero_right]

/-- A nonzero disk coordinate gives the literal point of the actual tail. -/
def chartTailPoint (d : Disk 4 → M) (hd : isChartDisk d) (v : Disk 4)
    (hv : (v : Euclidean4) ≠ 0) : Tail d :=
  ⟨⟨d v, fun he => hv
    (congrArg (fun z : Disk 4 => (z : Euclidean4)) (hd.injective he))⟩, mem_range_self v⟩

theorem tailCoord_chartTailPoint (d : Disk 4 → M) (hd : isChartDisk d)
    (v : Disk 4) (hv : (v : Euclidean4) ≠ 0) :
    tailCoord d hd (chartTailPoint d hd v hv) = v := by
  apply hd.injective
  exact chart_tailCoord d hd _

theorem tailEquiv_chartTailPoint (d : Disk 4 → M) (hd : isChartDisk d)
    (v : Disk 4) (hv : (v : Euclidean4) ≠ 0) :
    (tailEquiv d hd (chartTailPoint d hd v hv) : Euclidean4) = inv4 v := by
  change inv4 (tailCoord d hd (chartTailPoint d hd v hv) : Euclidean4) = inv4 v
  rw [tailCoord_chartTailPoint]

end Poincare4D.ProperRecognition
