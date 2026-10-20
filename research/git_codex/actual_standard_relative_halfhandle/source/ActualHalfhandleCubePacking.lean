import UpperCubeEuclideanHalfBall

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped unitInterval

namespace Poincare4D.ActualStandardRelativeHalfhandle

abbrev Normal3 := Fin 3 → ℝ
abbrev NormalPrism (r : ℝ) := Metric.closedBall (0:Normal3) r × I

/-- Coordinate zero is the ACTUAL normal clock; the remaining three are the
original normal coordinates divided by the positive original radius. -/
def pack (r : ℝ) (z : NormalPrism r) : Sup4 :=
  Fin.cons z.2.val (fun j => z.1.val j / r)

theorem pack_mem {r : ℝ} (hr : 0<r) (z : NormalPrism r) : pack r z ∈ UpperCube := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ‖z.2.val‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg z.2.property.1]
      exact z.2.property.2
    · change ‖z.1.val j / r‖ ≤ 1
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hr,div_le_one hr]
      have hz : ‖z.1.val‖ ≤ r := mem_closedBall_zero_iff.mp z.1.property
      exact (norm_le_pi_norm z.1.val j).trans hz
  · exact z.2.property.1

def unpack {r : ℝ} (hr : 0<r) (x : UpperCube) : NormalPrism r :=
  (⟨fun j => r*x.val j.succ,by
    apply mem_closedBall_zero_iff.mpr
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro j
    change ‖r*x.val j.succ‖ ≤ r
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos hr]
    have hj : ‖x.val j.succ‖ ≤ 1 := (norm_le_pi_norm x.val j.succ).trans x.property.1
    simpa using mul_le_mul_of_nonneg_left hj hr.le⟩,
   ⟨x.val 0,x.property.2,(le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using
        (norm_le_pi_norm x.val (0:Fin 4)).trans x.property.1)⟩)

theorem unpack_pack {r : ℝ} (hr : 0<r) (z : NormalPrism r) :
    unpack hr ⟨pack r z,pack_mem hr z⟩ = z := by
  apply Prod.ext
  · apply Subtype.ext
    funext j
    change r * (z.1.val j / r) = z.1.val j
    field_simp
  · apply Subtype.ext
    rfl

theorem pack_unpack {r : ℝ} (hr : 0<r) (x : UpperCube) : pack r (unpack hr x) = x.val := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [pack,unpack,hr.ne']

theorem continuous_pack (r : ℝ) : Continuous (pack r) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Continuous (fun z : NormalPrism r => z.2.val)
    exact continuous_subtype_val.comp continuous_snd
  · change Continuous (fun z : NormalPrism r => z.1.val j / r)
    have h : Continuous (fun z : NormalPrism r => z.1.val j) :=
      (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
    exact h.div_const r

theorem continuous_unpack {r : ℝ} (hr : 0<r) : Continuous (unpack hr) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact continuous_const.mul ((continuous_apply j.succ).comp continuous_subtype_val)
  · apply Continuous.subtype_mk
    exact (continuous_apply (0:Fin 4)).comp continuous_subtype_val

/-- Explicit true packing homeomorphism, retaining actual r in its inverse.
The inverse uses ALL four coordinates and collapses no roof/side fibres. -/
def prismCubeHomeomorph {r : ℝ} (hr : 0<r) : NormalPrism r ≃ₜ UpperCube where
  toFun z := ⟨pack r z,pack_mem hr z⟩
  invFun := unpack hr
  left_inv := unpack_pack hr
  right_inv x := Subtype.ext (pack_unpack hr x)
  continuous_toFun := (continuous_pack r).subtype_mk _
  continuous_invFun := continuous_unpack hr

@[simp] theorem prismCubeHomeomorph_clock {r : ℝ} (hr : 0<r) (z : NormalPrism r) :
    (prismCubeHomeomorph hr z).val 0 = z.2.val := rfl

/-- The actual normal prism is the standard Euclidean four-dimensional
closed upper half-ball, as a genuine TOP homeomorphism with explicit inverse. -/
def prismHalfBallHomeomorph {r : ℝ} (hr : 0<r) : NormalPrism r ≃ₜ UpperBall :=
  (prismCubeHomeomorph hr).trans cubeHalfBallHomeomorph

theorem prismHalfBallHomeomorph_physical_iff {r : ℝ} (hr : 0<r) (z : NormalPrism r) :
    (prismHalfBallHomeomorph hr z).val 0 = 0 ↔ z.2.val=0 :=
  cubeHalfBallHomeomorph_physical_iff _

end Poincare4D.ActualStandardRelativeHalfhandle
