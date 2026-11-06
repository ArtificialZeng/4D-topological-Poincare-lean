import TypeIIOriginalChildTarget
import TypeIIDiskFramed

/-!
# CL-ACTUAL-TYPE-II-ORIGINAL-CHILD: proof

* `diskTwist` is a homeomorphism of the original `Parameters`, with inverse multiplication by `relativeFrame`, since
  `kappa · relativeFrame = 1`. The gauge `G = parameterGauge true s` is an involutive homeomorphism
  (`continuous_parameterGauge`, `parameterGauge_involutive`). Then `J = diskTwist` followed by `G`.
* `signedTubeParam₀ m ∘ diskTwist = diskParam m`, by the unit identity `u.toCircle² · conj (relativeFrame u) =
  collarNormal u` (`ActualTypeIIDiskFramed.twisted_fiber`). With `stdPath_succ`, `stdPattern_eq_chart` and
  `G ∘ G = id`, this gives `old ∘ J = stdPath T D v ∘ childChart (T.sign D v) k ∘ diskParam (s ^^ true)`.
* `old = stdPath T (D + 1) w` is continuous and injective (`continuous_stdPath`, `injective_stdPath`) on the compact
  `Parameters`, so `old ∘ J` is a closed embedding with the same range.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIOriginalChild

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge signedTubeParam₀)
open Poincare4D.ActualDepthDesign (stdPath stdPath_succ continuous_stdPath injective_stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart collarNormal)
open Poincare4D.ActualTwistedLongitudeFraming (relativeFrame)

/-! ### The fiber twist is a homeomorphism -/

theorem continuous_toCircle_coe : Continuous fun u : Real.Angle => ((u.toCircle : Circle) : ℂ) := by
  have : (fun u : Real.Angle => ((u.toCircle : Circle) : ℂ)) =
      fun u => ((u.cos : ℝ) : ℂ) + ((u.sin : ℝ) : ℂ) * Complex.I := funext Real.Angle.coe_toCircle
  rw [this]
  exact (Complex.continuous_ofReal.comp Real.Angle.continuous_cos).add
    ((Complex.continuous_ofReal.comp Real.Angle.continuous_sin).mul continuous_const)

theorem continuous_relativeFrame : Continuous relativeFrame :=
  (continuous_toCircle_coe.pow 2).mul
    (Complex.continuous_conj.comp Poincare4D.BingShrinking.Whitehead.continuous_collarNormal)

theorem continuous_kappa : Continuous kappa := Complex.continuous_conj.comp continuous_relativeFrame

theorem norm_relativeFrame (u : Real.Angle) : ‖relativeFrame u‖ = 1 := by
  have := norm_kappa u
  rwa [kappa, Complex.norm_conj] at this

theorem relativeFrame_mul_kappa (u : Real.Angle) : relativeFrame u * kappa u = 1 := by
  rw [kappa, Complex.mul_conj', norm_relativeFrame]
  simp

/-- The inverse fiber twist `(u, z) ↦ (u, relativeFrame u · z)`. -/
def diskUntwist (b : Parameters) : Parameters :=
  (b.1, ⟨relativeFrame b.1 * (b.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, norm_relativeFrame, one_mul]
    exact mem_closedBall_zero_iff.1 b.2.property⟩)

theorem continuous_diskTwist : Continuous diskTwist :=
  continuous_fst.prodMk (((continuous_kappa.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem continuous_diskUntwist : Continuous diskUntwist :=
  continuous_fst.prodMk (((continuous_relativeFrame.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem diskUntwist_diskTwist (b : Parameters) : diskUntwist (diskTwist b) = b := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show relativeFrame b.1 * (kappa b.1 * (b.2 : ℂ)) = b.2
  rw [← mul_assoc, relativeFrame_mul_kappa, one_mul]

theorem diskTwist_diskUntwist (b : Parameters) : diskTwist (diskUntwist b) = b := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show kappa b.1 * (relativeFrame b.1 * (b.2 : ℂ)) = b.2
  rw [← mul_assoc, mul_comm (kappa b.1), relativeFrame_mul_kappa, one_mul]

/-- The fiber twist as a homeomorphism of the original coface parameters. -/
def diskTwistHomeo : Parameters ≃ₜ Parameters where
  toFun := diskTwist
  invFun := diskUntwist
  left_inv := diskUntwist_diskTwist
  right_inv := diskTwist_diskUntwist
  continuous_toFun := continuous_diskTwist
  continuous_invFun := continuous_diskUntwist

/-- The original gauge `G = parameterGauge true s`, an involutive homeomorphism. -/
def gaugeHomeo (s : Bool) : Parameters ≃ₜ Parameters where
  toFun := parameterGauge true s
  invFun := parameterGauge true s
  left_inv := Poincare4D.ActualDesignDatum.parameterGauge_involutive true s
  right_inv := Poincare4D.ActualDesignDatum.parameterGauge_involutive true s
  continuous_toFun := Poincare4D.ActualBoundaryPsi.continuous_parameterGauge true s
  continuous_invFun := Poincare4D.ActualBoundaryPsi.continuous_parameterGauge true s

/-! ### The transition into the old parametrization -/

theorem signedTubeParam₀_diskTwist (m : Bool) (b : Parameters) :
    signedTubeParam₀ m (diskTwist b) = diskParam m b := by
  unfold signedTubeParam₀ diskParam
  simp only [diskTwist, kappa, Poincare4D.ActualTypeIIDiskFramed.twisted_fiber]

theorem old_comp_transition (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (b : Parameters) :
    stdPath T (D + 1) w (parameterGauge true (T.sign D (T.children D w).1 (T.children D w).2) (diskTwist b)) =
      stdPath T D (T.children D w).1
        (Poincare4D.ActualDesignDatum.childChart (T.sign D (T.children D w).1) (T.children D w).2
          (diskParam (T.sign D (T.children D w).1 (T.children D w).2 ^^ true) b)) := by
  rw [stdPath_succ, Function.comp_apply, Poincare4D.ActualDesignDatum.stdPattern_eq_chart,
    Poincare4D.ActualDesignDatum.parameterGauge_involutive, signedTubeParam₀_diskTwist]

theorem norm_gauge_diskTwist (s : Bool) (b : Parameters) :
    ‖((parameterGauge true s (diskTwist b)).2 : ℂ)‖ = ‖(b.2 : ℂ)‖ := by
  have h : ‖((diskTwist b).2 : ℂ)‖ = ‖(b.2 : ℂ)‖ := by
    show ‖kappa b.1 * (b.2 : ℂ)‖ = _
    rw [norm_mul, norm_kappa, one_mul]
  cases s
  · simpa [parameterGauge] using h
  · simpa [parameterGauge, Complex.norm_conj] using h

/-- **The disk-framed type II coordinates on the SAME original signed child** (frozen
`nativeTypeIIDiskFramedOriginalChildTarget`). -/
theorem nativeTypeIIDiskFramedOriginalChild_holds : nativeTypeIIDiskFramedOriginalChildTarget := by
  intro T D w
  let s := T.sign D (T.children D w).1 (T.children D w).2
  let J : Parameters ≃ₜ Parameters := diskTwistHomeo.trans (gaugeHomeo s)
  have hJ : ∀ b, J b = parameterGauge true s (diskTwist b) := fun _ => rfl
  refine ⟨J, stdPath T (D + 1) w ∘ J, hJ, fun _ => rfl, fun b => ?_, ?_, ?_, fun a => ?_, fun b => ?_⟩
  · exact (congrArg (stdPath T (D + 1) w) (hJ b)).trans (old_comp_transition T D w b)
  · exact ((continuous_stdPath T (D + 1) w).comp J.continuous).isClosedEmbedding
      ((injective_stdPath T (D + 1) w).comp J.injective)
  · rw [Set.range_comp, J.surjective.range_eq, Set.image_univ]
  · show stdPath T (D + 1) w (J (J.symm a)) = _
    rw [J.apply_symm_apply]
  · rw [hJ]
    exact norm_gauge_diskTwist s b

end Poincare4D.ActualTypeIIOriginalChild
