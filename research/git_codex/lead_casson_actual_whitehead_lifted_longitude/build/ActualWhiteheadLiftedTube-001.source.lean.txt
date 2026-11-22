import ActualWhiteheadSignedWinding
import DesignOpenCharts
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Real Topology Metric
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualBoundaryPsi (continuous_signedTubeParam₀ injective_signedTubeParam₀)
open ActualDesignOpenCharts (toPair)
open BingShrinking.Whitehead

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def zeroTubeParam (u : Real.Angle) : Parameters :=
  (u,⟨0,mem_closedBall_self (by norm_num)⟩)

theorem continuous_zeroTubeParam : Continuous zeroTubeParam :=
  continuous_id.prodMk continuous_const

/-- Use the original closed tube parameter throughout the radial homotopy. -/
def tubeRadial (p : unitInterval × Parameters) : Parameters :=
  (p.2.1,⟨(p.1 : ℝ) • (p.2.2 : ℂ),by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg p.1.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) p.1.property.2 |>.trans
      (mem_closedBall_zero_iff.mp p.2.2.property)⟩)

theorem continuous_tubeRadial : Continuous tubeRadial := by
  apply (continuous_fst.comp continuous_snd).prodMk
  exact ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _

theorem tubeRadial_zero (p : Parameters) : tubeRadial (0,p) = zeroTubeParam p.1 := by
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  exact zero_smul _ _

theorem tubeRadial_one (p : Parameters) : tubeRadial (1,p) = p := by
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  exact one_smul _ _

theorem tubeRadial_core (t : unitInterval) (u : Real.Angle) :
    tubeRadial (t,zeroTubeParam u) = zeroTubeParam u := by
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  exact smul_zero _

theorem continuous_adjacentSignedCore (b : Bool) : Continuous (adjacentSignedCore b) :=
  (mirrorLift b).continuous.comp continuous_adjacentCore

private def radialAngleHomotopy (b : Bool) : C(unitInterval × Parameters,Real.Angle) :=
  ⟨fun p => (signedTubeParam₀ b (tubeRadial p)).1,
    continuous_fst.comp ((continuous_signedTubeParam₀ b).comp continuous_tubeRadial)⟩

private def signedCoreStart (b : Bool) : C(Parameters, ℝ) :=
  ⟨fun p => (adjacentSignedCore b p.1).1,
    continuous_fst.comp ((continuous_adjacentSignedCore b).comp continuous_fst)⟩

private theorem radialAngleHomotopy_start (b : Bool) (p : Parameters) :
    radialAngleHomotopy b (0,p) = (signedCoreStart b p : Real.Angle) := by
  change (signedTubeParam₀ b (tubeRadial (0,p))).1 = ((adjacentSignedCore b p.1).1 : Real.Angle)
  rw [tubeRadial_zero]
  exact (congrArg (fun x : Real.Angle × ℂ => x.1) (adjacentSignedCore_project b p.1)).symm

theorem whiteheadAngleCover : IsCoveringMap (fun s : ℝ => (s : Real.Angle)) :=
  AddCircle.isCoveringMap_coe (2 * π)

private def radialAngleLift (b : Bool) : C(unitInterval × Parameters, ℝ) :=
  whiteheadAngleCover.liftHomotopy (radialAngleHomotopy b) (signedCoreStart b)
    (radialAngleHomotopy_start b)

private theorem radialAngleLift_read (b : Bool) (p : unitInterval × Parameters) :
    (radialAngleLift b p : Real.Angle) = (signedTubeParam₀ b (tubeRadial p)).1 :=
  congrFun (whiteheadAngleCover.liftHomotopy_lifts (radialAngleHomotopy b) (signedCoreStart b)
    (radialAngleHomotopy_start b)) p

private theorem radialAngleLift_core (b : Bool) (u : Real.Angle) :
    radialAngleLift b (1, zeroTubeParam u) = (adjacentSignedCore b u).1 := by
  have hc : Continuous (fun t : unitInterval => radialAngleLift b (t,zeroTubeParam u)) :=
    (radialAngleLift b).continuous.comp (continuous_id.prodMk continuous_const)
  have he (t t' : unitInterval) :
      (radialAngleLift b (t,zeroTubeParam u) : Real.Angle) =
      (radialAngleLift b (t',zeroTubeParam u) : Real.Angle) := by
    rw [radialAngleLift_read,radialAngleLift_read,tubeRadial_core,tubeRadial_core]
  have hz := whiteheadAngleCover.liftHomotopy_zero (radialAngleHomotopy b)
    (signedCoreStart b) (radialAngleHomotopy_start b) (zeroTubeParam u)
  exact (whiteheadAngleCover.const_of_comp hc he 1 0).trans hz

/-- The genuine closed signed prototype lifted to the same adjacent sheet. -/
def continuousLiftedTube (b : Bool) : C(Parameters,ℝ × ℂ) :=
  ⟨fun p => (radialAngleLift b (1,p),((signedTubeParam₀ b p).2 : ℂ)),
    ((radialAngleLift b).continuous.comp (continuous_const.prodMk continuous_id)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_signedTubeParam₀ b)))⟩

theorem continuousLiftedTube_project (b : Bool) (p : Parameters) :
    projectLift (continuousLiftedTube b p) = toPair (signedTubeParam₀ b p) := by
  apply Prod.ext
  · change (radialAngleLift b (1,p) : Real.Angle) = _
    rw [radialAngleLift_read,tubeRadial_one]
    rfl
  · rfl

theorem continuousLiftedTube_core (b : Bool) (u : Real.Angle) :
    continuousLiftedTube b (zeroTubeParam u) = adjacentSignedCore b u := by
  apply Prod.ext
  · exact radialAngleLift_core b u
  · have h := congrArg (fun x : Real.Angle × ℂ => x.2) (adjacentSignedCore_project b u)
    exact h.symm

private theorem toPair_injective : Function.Injective toPair := by
  intro p q h
  have h1 := congrArg (fun x : Real.Angle × ℂ => x.1) h
  have h2 := congrArg (fun x : Real.Angle × ℂ => x.2) h
  exact Prod.ext h1 (Subtype.ext h2)

theorem continuousLiftedTube_embedding (b : Bool) :
    IsClosedEmbedding (continuousLiftedTube b) := by
  have hi := toPair_injective.comp (injective_signedTubeParam₀ b)
  apply (continuousLiftedTube b).continuous.isClosedEmbedding
  intro x y h
  apply hi
  change toPair (signedTubeParam₀ b x) = toPair (signedTubeParam₀ b y)
  rw [← continuousLiftedTube_project,← continuousLiftedTube_project,h]

private theorem shiftPeriod_mirror (b : Bool) (x : ℝ × ℂ) :
    shiftPeriod (mirrorLift b x) = mirrorLift b (shiftPeriod x) := by
  cases b <;> rfl

private theorem shiftPeriod_ne_self (x : ℝ × ℂ) : shiftPeriod x ≠ x := by
  intro he
  have hf := congrArg (fun z : ℝ × ℂ => z.1) he
  change x.1 + 2 * π = x.1 at hf
  linarith [Real.pi_pos]

theorem continuousLiftedTube_disjoint_period (b : Bool) :
    Disjoint (range (continuousLiftedTube b)) (shiftPeriod '' range (continuousLiftedTube b)) := by
  rw [disjoint_left]
  rintro _ ⟨x,rfl⟩ ⟨_,⟨y,rfl⟩,he⟩
  have hp := congrArg projectLift he
  rw [projectLift_shiftPeriod,continuousLiftedTube_project,continuousLiftedTube_project] at hp
  have h := (toPair_injective.comp (injective_signedTubeParam₀ b)) hp
  subst y
  exact shiftPeriod_ne_self _ he

/-- The whole closed adjacent tube avoids the actual different lifted core. -/
theorem continuousLiftedTube_avoids_oldCore (b : Bool) (p : Parameters) :
    continuousLiftedTube b p ∉ mirrorLift b '' (liftedSpan '' spanEdge) := by
  rintro ⟨_,⟨x,hx,rfl⟩,he⟩
  let u := capsuleEdgeCoordinates ⟨x,hx⟩
  have hshift : shiftPeriod (mirrorLift b (liftedSpan x)) = adjacentSignedCore b u := by
    rw [shiftPeriod_mirror,adjacentSignedCore,adjacentCore]
    change mirrorLift b (shiftPeriod (liftedSpan x)) =
      mirrorLift b (shiftPeriod (liftedSpan (capsuleEdgeCoordinates.symm (capsuleEdgeCoordinates ⟨x,hx⟩)).val))
    rw [Homeomorph.symm_apply_apply]
  have he' : shiftPeriod (continuousLiftedTube b p) =
      continuousLiftedTube b (zeroTubeParam u) := by
    rw [← he,hshift,continuousLiftedTube_core]
  exact disjoint_left.mp (continuousLiftedTube_disjoint_period b) (mem_range_self (zeroTubeParam u))
    ⟨continuousLiftedTube b p,mem_range_self p,he'⟩

end Poincare4D.ActualDesignDatum
