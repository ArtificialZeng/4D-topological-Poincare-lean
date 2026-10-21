import RawBoundaryCore

/-! A literal L-shaped radial annulus in the ORIGINAL local plumbing
boundary. This is geometric data for the raw boundary peripheral calculation. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualRawCorrectedTraceBridge
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing unitInterval

def radialA (t : I) : ℝ := normalRadius + (portRadius-normalRadius) * max (1-2*(t:ℝ)) 0
def radialB (t : I) : ℝ := normalRadius + (portRadius-normalRadius) * max (2*(t:ℝ)-1) 0

theorem radial_bounds (t : I) :
    normalRadius ≤ radialA t ∧ radialA t ≤ portRadius ∧
    normalRadius ≤ radialB t ∧ radialB t ≤ portRadius := by
  have hA0 : 0 ≤ max (1-2*(t:ℝ)) 0 := le_max_right _ _
  have hA1 : max (1-2*(t:ℝ)) 0 ≤ 1 := max_le (by linarith [t.property.1]) (by norm_num)
  have hB0 : 0 ≤ max (2*(t:ℝ)-1) 0 := le_max_right _ _
  have hB1 : max (2*(t:ℝ)-1) 0 ≤ 1 := max_le (by linarith [t.property.2]) (by norm_num)
  dsimp [radialA, radialB, normalRadius, portRadius]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem radial_corner (t : I) : radialA t = normalRadius ∨ radialB t = normalRadius := by
  by_cases ht : (t:ℝ) ≤ 1/2
  · right
    have hn : 2*(t:ℝ)-1 ≤ 0 := by linarith
    simp [radialB, max_eq_right hn]
  · left
    have hn : 1-2*(t:ℝ) ≤ 0 := by linarith
    simp [radialA, max_eq_right hn]

def radialPhysical (p : I × loopCircle) : KinkyPlumbing.Ambient :=
  ((radialA p.1 : ℂ) * (FiniteOuterTorusTwist.phaseCoordinate p.2 : Circle), radialB p.1)

theorem radialPhysical_norms (p : I × loopCircle) :
    ‖(radialPhysical p).1‖ = radialA p.1 ∧ ‖(radialPhysical p).2‖ = radialB p.1 := by
  have h := radial_bounds p.1
  have hA : 0 ≤ radialA p.1 := le_trans (by norm_num [normalRadius]) h.1
  have hB : 0 ≤ radialB p.1 := le_trans (by norm_num [normalRadius]) h.2.2.1
  simp [radialPhysical, abs_of_nonneg hA, abs_of_nonneg hB]

theorem radialPhysical_mem (p : I × loopCircle) :
    radialPhysical p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  have hn := radialPhysical_norms p
  have hb := radial_bounds p.1
  rcases radial_corner p.1 with hA | hB
  · right
    change ‖(radialPhysical p).1‖ ≤ normalRadius ∧ ‖(radialPhysical p).2‖ ≤ portRadius
    rw [hn.1, hn.2, hA]
    exact ⟨le_rfl, hb.2.2.2⟩
  · left
    change ‖(radialPhysical p).1‖ ≤ portRadius ∧ ‖(radialPhysical p).2‖ ≤ normalRadius
    rw [hn.1, hn.2, hB]
    exact ⟨hb.2.1, le_rfl⟩

def radialLocal (s : Bool) (p : I × loopCircle) : LocalPatch s :=
  (KinkyPlumbing.closedPlumbingHomeomorph s (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨radialPhysical p, radialPhysical_mem p⟩

theorem radialLocal_realization (s : Bool) (p : I × loopCircle) :
    KinkyPlumbing.closedRealization s (by norm_num : normalRadius ≤ portRadius)
      (radialLocal s p) = radialPhysical p :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph s
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

/-- The entire annulus lies on the physical boundary, including its corner. -/
def boundaryAnnulus (s : Bool) : C(I × loopCircle, RawBoundary s) :=
  ⟨fun p => ⟨FiniteKinkPlumbing.localInclusion (OneSign s) 0 (radialLocal s p), by
      rw [FiniteKinkBoundary.localInclusion_mem_iff]
      change (⟨(0:Fin 1),radialLocal s p⟩ : FiniteKinkPlumbing.LocalPatches (OneSign s)) ∈
        FiniteKinkBoundary.localBoundary (OneSign s)
      rw [FiniteKinkBoundary.localBoundary_iff, radialLocal_realization]
      have hn := radialPhysical_norms p
      rw [hn.1, hn.2]
      exact ⟨(radial_bounds p.1).1, (radial_bounds p.1).2.2.1⟩⟩,
    by
      apply Continuous.subtype_mk
      apply (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (OneSign s) 0).continuous.comp
      apply (KinkyPlumbing.closedPlumbingHomeomorph s
        (by norm_num : normalRadius ≤ portRadius)).symm.continuous.comp
      apply Continuous.subtype_mk
      unfold radialPhysical radialA radialB
      fun_prop⟩

def portCircle (θ : loopCircle) : sphere (0 : Plane) portRadius :=
  ⟨(portRadius : ℂ) * (FiniteOuterTorusTwist.phaseCoordinate θ : Circle), by
    rw [mem_sphere_zero_iff_norm]
    simp [portRadius]⟩

def portBase : sphere (0 : Plane) portRadius := ⟨portRadius, by norm_num [portRadius]⟩
def normalBase : GlobalPlumbingPushOff.NormalDisk := ⟨normalRadius, by norm_num [normalRadius]⟩

def normalPhase (s : Bool) (θ : loopCircle) : GlobalPlumbingPushOff.NormalDisk :=
  ⟨KinkyPlumbing.planeTwist s
    ((normalRadius : ℂ) * (FiniteOuterTorusTwist.phaseCoordinate θ : Circle)), by
      rw [mem_closedBall_zero_iff, KinkyPlumbing.norm_planeTwist]
      simp [normalRadius]⟩

theorem radialLocal_start (s : Bool) (θ : loopCircle) :
    radialLocal s (0,θ) = leftOuter s (portCircle θ, normalBase) := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph s
    (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization s _ (radialLocal s (0,θ)) = _
  rw [radialLocal_realization]
  change radialPhysical (0,θ) =
    KinkyPlumbing.closedRealization s _ (KinkyPlumbing.outerSolidTorus _ s (portCircle θ, normalBase))
  rw [KinkyPlumbing.closedRealization_outerSolidTorus]
  simp [radialPhysical, radialA, radialB, portCircle, normalBase]

theorem radialLocal_end (s : Bool) (θ : loopCircle) :
    radialLocal s (1,θ) = rightOuter s (portBase, normalPhase s θ) := by
  apply (KinkyPlumbing.closedPlumbingHomeomorph s
    (by norm_num : normalRadius ≤ portRadius)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization s _ (radialLocal s (1,θ)) = _
  rw [radialLocal_realization]
  change radialPhysical (1,θ) =
    KinkyPlumbing.closedRealization s _ (rightOuter s (portBase, normalPhase s θ))
  rw [realization_rightOuter]
  simp only [KinkyPlumbing.signedSwap_apply]
  change radialPhysical (1,θ) =
    (KinkyPlumbing.planeTwist s (KinkyPlumbing.planeTwist s
      ((normalRadius : ℂ) * (FiniteOuterTorusTwist.phaseCoordinate θ : Circle))),
      KinkyPlumbing.planeTwist s (portRadius : ℂ))
  rw [KinkyPlumbing.planeTwist_involutive]
  cases s <;> simp [radialPhysical, radialA, radialB, KinkyPlumbing.planeTwist,
    normalRadius, portRadius, starRingEnd_apply] <;> norm_num

/-- At t=0 this is the actual first outside-port longitude at full normal radius. -/
theorem boundaryAnnulus_start (s : Bool) (θ : loopCircle) :
    (boundaryAnnulus s (0,θ) : RawSpace s) =
      FiniteKinkPlumbing.outsideInclusion (OneSign s)
        (FiniteKinkPorts.outsidePort ⟨(0,false),(portCircle θ,normalBase)⟩) := by
  change FiniteKinkPlumbing.localInclusion (OneSign s) 0 (radialLocal s (0,θ)) = _
  rw [radialLocal_start]
  exact FiniteKinkPlumbing.port_coherence (OneSign s) ⟨(0,false),(portCircle θ,normalBase)⟩

/-- At t=1 it is the other actual outside-port meridian, with sign retained. -/
theorem boundaryAnnulus_end (s : Bool) (θ : loopCircle) :
    (boundaryAnnulus s (1,θ) : RawSpace s) =
      FiniteKinkPlumbing.outsideInclusion (OneSign s)
        (FiniteKinkPorts.outsidePort ⟨(0,true),(portBase,normalPhase s θ)⟩) := by
  change FiniteKinkPlumbing.localInclusion (OneSign s) 0 (radialLocal s (1,θ)) = _
  rw [radialLocal_end]
  exact FiniteKinkPlumbing.port_coherence (OneSign s) ⟨(0,true),(portBase,normalPhase s θ)⟩

end Poincare4D.ActualRawCorrectedTraceBridge
