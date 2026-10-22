import OriginalLensRoomsTarget
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms

def lensQ (x : ℝ) : ℝ := x * (1 - x)
def sourceStrip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}
def targetStrip : Set ℂ := {w | -1 < w.re ∧ w.re < 1}
def stripF (z : ℂ) : ℂ :=
  ⟨2 * z.re - 1, 2 * Real.sqrt (lensQ z.re) - 4 * z.im / Real.sqrt (lensQ z.re)⟩
def stripInv (w : ℂ) : ℂ :=
  let x := (w.re + 1) / 2
  ⟨x, lensQ x / 2 - w.im * Real.sqrt (lensQ x) / 4⟩

theorem lensQ_pos {x : ℝ} (hx : 0 < x ∧ x < 1) : 0 < lensQ x :=
  mul_pos hx.1 (sub_pos.mpr hx.2)

theorem stripF_source {z : ℂ} (hz : z ∈ sourceStrip) : stripF z ∈ targetStrip := by
  change -1 < 2 * z.re - 1 ∧ 2 * z.re - 1 < 1
  constructor <;> linarith [hz.1, hz.2]

theorem stripInv_target {w : ℂ} (hw : w ∈ targetStrip) : stripInv w ∈ sourceStrip := by
  change 0 < (w.re + 1) / 2 ∧ (w.re + 1) / 2 < 1
  constructor <;> linarith [hw.1, hw.2]

/-- The inverse is checked, rather than inferred from the proposed printed formula. -/
theorem strip_left_inverse {z : ℂ} (hz : z ∈ sourceStrip) : stripInv (stripF z) = z := by
  have hq := lensQ_pos hz
  have hs : Real.sqrt (lensQ z.re) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  have hs2 := Real.sq_sqrt hq.le
  have hx : (2 * z.re - 1 + 1) / 2 = z.re := by ring
  apply Complex.ext
  · dsimp [stripInv, stripF]
    exact hx
  · change lensQ ((2 * z.re - 1 + 1) / 2) / 2 -
      (2 * Real.sqrt (lensQ z.re) - 4 * z.im / Real.sqrt (lensQ z.re)) *
        Real.sqrt (lensQ ((2 * z.re - 1 + 1) / 2)) / 4 = z.im
    rw [hx]
    field_simp [hs]
    nlinarith [hs2]

theorem strip_right_inverse {w : ℂ} (hw : w ∈ targetStrip) : stripF (stripInv w) = w := by
  have hx : 0 < (w.re + 1) / 2 ∧ (w.re + 1) / 2 < 1 := stripInv_target hw
  have hq := lensQ_pos hx
  have hs : Real.sqrt (lensQ ((w.re + 1) / 2)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  have hs2 := Real.sq_sqrt hq.le
  apply Complex.ext
  · dsimp [stripInv, stripF]
    ring
  · change 2 * Real.sqrt (lensQ ((w.re + 1) / 2)) -
      4 * (lensQ ((w.re + 1) / 2) / 2 - w.im * Real.sqrt (lensQ ((w.re + 1) / 2)) / 4) /
        Real.sqrt (lensQ ((w.re + 1) / 2)) = w.im
    field_simp [hs]
    nlinarith [hs2]

theorem contDiffAt_complex_mk {f g : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun x => (⟨f x, g x⟩ : ℂ)) z := by
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z (hf.prodMk hg)

theorem stripF_smooth : ContDiffOn ℝ ∞ stripF sourceStrip := by
  intro z hz
  have hre : ContDiffAt ℝ ∞ Complex.re z := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ Complex.im z := Complex.imCLM.contDiff.contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun z : ℂ => lensQ z.re) z :=
    hre.mul (contDiffAt_const.sub hre)
  have hs := hq.sqrt (ne_of_gt (lensQ_pos hz))
  have hn : Real.sqrt (lensQ z.re) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lensQ_pos hz))
  exact (contDiffAt_complex_mk ((contDiffAt_const.mul hre).sub contDiffAt_const)
    ((contDiffAt_const.mul hs).sub ((contDiffAt_const.mul him).div hs hn))).contDiffWithinAt

theorem stripInv_smooth : ContDiffOn ℝ ∞ stripInv targetStrip := by
  intro w hw
  have hre : ContDiffAt ℝ ∞ Complex.re w := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ Complex.im w := Complex.imCLM.contDiff.contDiffAt
  have hx : ContDiffAt ℝ ∞ (fun w : ℂ => (w.re + 1) / 2) w :=
    (hre.add contDiffAt_const).div_const _
  have hq : ContDiffAt ℝ ∞ (fun w : ℂ => lensQ ((w.re + 1) / 2)) w :=
    hx.mul (contDiffAt_const.sub hx)
  have hs := hq.sqrt (ne_of_gt (lensQ_pos (stripInv_target hw)))
  exact (contDiffAt_complex_mk hx ((hq.div_const 2).sub ((him.mul hs).div_const 4))).contDiffWithinAt

/-- A genuine partial diffeomorphism on the open strips. No boundary smoothness is used. -/
def stripPartialDiffeomorph : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ where
  toFun := stripF
  invFun := stripInv
  source := sourceStrip
  target := targetStrip
  map_source' := fun _ => stripF_source
  map_target' := fun _ => stripInv_target
  left_inv' := fun _ => strip_left_inverse
  right_inv' := fun _ => strip_right_inverse
  open_source := isOpen_Ioo.preimage Complex.continuous_re
  open_target := isOpen_Ioo.preimage Complex.continuous_re
  contMDiffOn_toFun := stripF_smooth.contMDiffOn
  contMDiffOn_invFun := stripInv_smooth.contMDiffOn

/-- The actual isometry for passing to the Euclidean chart API; all round norms survive. -/
def euclideanCoordinates : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

theorem euclideanCoordinates_norm (z : ℂ) : ‖euclideanCoordinates z‖ = ‖z‖ :=
  euclideanCoordinates.norm_map z

theorem euclideanCoordinates_closedBall (c : ℂ) (r : ℝ) :
    euclideanCoordinates '' Metric.closedBall c r =
      Metric.closedBall (euclideanCoordinates c) r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [Metric.mem_closedBall] using hy
  · intro hx
    refine ⟨euclideanCoordinates.symm x, ?_, euclideanCoordinates.apply_symm_apply x⟩
    rw [Metric.mem_closedBall, ← euclideanCoordinates.dist_map]
    simpa [Metric.mem_closedBall] using hx
end Poincare4D.ActualOriginalLensRoundRooms
