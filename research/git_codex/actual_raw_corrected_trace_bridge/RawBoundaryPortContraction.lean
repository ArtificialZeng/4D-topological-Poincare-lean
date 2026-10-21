import RawBoundaryMeridianFill

/-! Both actual outside-port longitudes contract in the original one-kink
boundary. The geometric contraction uses the signed plumbing annulus,
the literal outside transport, and the outer normal-disk cap. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualRawCorrectedTraceBridge
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing unitInterval

def swappedRadial (s : Bool) (p : I × loopCircle) : KinkyPlumbing.Ambient :=
  KinkyPlumbing.signedSwap s (radialPhysical p)

theorem swappedRadial_mem (s : Bool) (p : I × loopCircle) :
    swappedRadial s p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  have h := radialPhysical_mem p
  change ((‖KinkyPlumbing.planeTwist s (radialPhysical p).2‖ ≤ portRadius ∧
      ‖KinkyPlumbing.planeTwist s (radialPhysical p).1‖ ≤ normalRadius) ∨
    (‖KinkyPlumbing.planeTwist s (radialPhysical p).2‖ ≤ normalRadius ∧
      ‖KinkyPlumbing.planeTwist s (radialPhysical p).1‖ ≤ portRadius))
  simp only [KinkyPlumbing.norm_planeTwist]
  rcases h with h | h
  · exact Or.inr ⟨h.2,h.1⟩
  · exact Or.inl ⟨h.2,h.1⟩

def swappedRadialLocal (s : Bool) (p : I × loopCircle) : LocalPatch s :=
  (KinkyPlumbing.closedPlumbingHomeomorph s (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨swappedRadial s p, swappedRadial_mem s p⟩

theorem swappedRadial_realization (s : Bool) (p : I × loopCircle) :
    KinkyPlumbing.closedRealization s (by norm_num : normalRadius ≤ portRadius)
      (swappedRadialLocal s p) = swappedRadial s p :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph s
    (by norm_num : normalRadius ≤ portRadius)).apply_symm_apply _)

def swappedBoundaryAnnulus (s : Bool) : C(I × loopCircle, RawBoundary s) :=
  ⟨fun p => ⟨FiniteKinkPlumbing.localInclusion (OneSign s) 0 (swappedRadialLocal s p), by
      rw [FiniteKinkBoundary.localInclusion_mem_iff]
      change (⟨(0:Fin 1),swappedRadialLocal s p⟩ : FiniteKinkPlumbing.LocalPatches (OneSign s)) ∈
        FiniteKinkBoundary.localBoundary (OneSign s)
      rw [FiniteKinkBoundary.localBoundary_iff, swappedRadial_realization]
      change normalRadius ≤ ‖KinkyPlumbing.planeTwist s (radialPhysical p).2‖ ∧
        normalRadius ≤ ‖KinkyPlumbing.planeTwist s (radialPhysical p).1‖
      simp only [KinkyPlumbing.norm_planeTwist]
      rw [(radialPhysical_norms p).1, (radialPhysical_norms p).2]
      exact ⟨(radial_bounds p.1).2.2.1,(radial_bounds p.1).1⟩⟩,
    by
      apply Continuous.subtype_mk
      apply (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (OneSign s) 0).continuous.comp
      apply (KinkyPlumbing.closedPlumbingHomeomorph s
        (by norm_num : normalRadius ≤ portRadius)).symm.continuous.comp
      apply Continuous.subtype_mk
      apply (KinkyPlumbing.signedSwap s).continuous.comp
      unfold radialPhysical radialA radialB
      fun_prop⟩

theorem swappedBoundaryAnnulus_start (s : Bool) (θ : loopCircle) :
    (swappedBoundaryAnnulus s (0,θ) : RawSpace s) =
      FiniteKinkPlumbing.outsideInclusion (OneSign s)
        (FiniteKinkPorts.outsidePort ⟨(0,true),(portCircle θ,normalBase)⟩) := by
  have he : swappedRadialLocal s (0,θ) = rightOuter s (portCircle θ,normalBase) := by
    apply (KinkyPlumbing.closedPlumbingHomeomorph s
      (by norm_num : normalRadius ≤ portRadius)).injective
    apply Subtype.ext
    change KinkyPlumbing.closedRealization s _ (swappedRadialLocal s (0,θ)) =
      KinkyPlumbing.closedRealization s _ (rightOuter s (portCircle θ,normalBase))
    rw [swappedRadial_realization, realization_rightOuter]
    unfold swappedRadial
    congr 1
    have h := congrArg
      (KinkyPlumbing.closedRealization s (by norm_num : normalRadius ≤ portRadius))
      (radialLocal_start s θ)
    rw [radialLocal_realization] at h
    simpa only [leftOuter, KinkyPlumbing.closedRealization_outerSolidTorus] using h
  change FiniteKinkPlumbing.localInclusion (OneSign s) 0 (swappedRadialLocal s (0,θ)) = _
  rw [he]
  exact FiniteKinkPlumbing.port_coherence (OneSign s) ⟨(0,true),(portCircle θ,normalBase)⟩

theorem swappedBoundaryAnnulus_end (s : Bool) (θ : loopCircle) :
    (swappedBoundaryAnnulus s (1,θ) : RawSpace s) =
      FiniteKinkPlumbing.outsideInclusion (OneSign s)
        (FiniteKinkPorts.outsidePort ⟨(0,false),(portBase,normalPhase s θ)⟩) := by
  have he : swappedRadialLocal s (1,θ) = leftOuter s (portBase,normalPhase s θ) := by
    apply (KinkyPlumbing.closedPlumbingHomeomorph s
      (by norm_num : normalRadius ≤ portRadius)).injective
    apply Subtype.ext
    change KinkyPlumbing.closedRealization s _ (swappedRadialLocal s (1,θ)) =
      KinkyPlumbing.closedRealization s _ (leftOuter s (portBase,normalPhase s θ))
    rw [swappedRadial_realization]
    simp only [leftOuter, KinkyPlumbing.closedRealization_outerSolidTorus]
    have h := congrArg
      (KinkyPlumbing.closedRealization s (by norm_num : normalRadius ≤ portRadius))
      (radialLocal_end s θ)
    rw [radialLocal_realization, realization_rightOuter] at h
    rw [swappedRadial, h, KinkyPlumbing.signedSwap_involutive]
  change FiniteKinkPlumbing.localInclusion (OneSign s) 0 (swappedRadialLocal s (1,θ)) = _
  rw [he]
  exact FiniteKinkPlumbing.port_coherence (OneSign s) ⟨(0,false),(portBase,normalPhase s θ)⟩

def portLongitude (s b : Bool) : C(loopCircle,RawBoundary s) :=
  ⟨fun θ => ⟨FiniteKinkPlumbing.outsideInclusion (OneSign s)
      (FiniteKinkPorts.outsidePort ⟨(0,b),(portCircle θ,normalBase)⟩), by
      rw [FiniteKinkBoundary.outsideInclusion_mem_iff,
        FiniteKinkBoundary.outsidePort_mem_boundary_iff]
      change ‖(normalBase : Plane)‖ = normalRadius
      norm_num [normalBase,normalRadius]⟩,
    by
      apply Continuous.subtype_mk
      apply (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion (OneSign s)).continuous.comp
      apply (FiniteKinkPorts.continuous_outsidePort 1).comp
      apply continuous_sigmaMk.comp
      apply Continuous.prodMk _ continuous_const
      unfold portCircle
      fun_prop⟩

def portMeridian (s b : Bool) : C(loopCircle,RawBoundary s) :=
  ⟨fun θ => transportedMeridian s b (0,θ),
    (transportedMeridian s b).continuous.comp (continuous_const.prodMk continuous_id)⟩

def capCircle (s : Bool) : C(loopCircle,RawBoundary s) :=
  ⟨fun θ => outerNormalCap s (normalPhase s θ), by
    apply (outerNormalCap s).continuous.comp
    unfold normalPhase
    fun_prop⟩

def portAnnulusHomotopy (s b : Bool) :
    (portLongitude s b).Homotopy (portMeridian s (!b)) where
  toContinuousMap := if b then swappedBoundaryAnnulus s else boundaryAnnulus s
  map_zero_left θ := by
    apply Subtype.ext
    cases b
    · exact boundaryAnnulus_start s θ
    · exact swappedBoundaryAnnulus_start s θ
  map_one_left θ := by
    apply Subtype.ext
    cases b
    · exact (boundaryAnnulus_end s θ).trans (transportedMeridian_start s true θ).symm
    · exact (swappedBoundaryAnnulus_end s θ).trans (transportedMeridian_start s false θ).symm

def portMeridianHomotopy (s b : Bool) : (portMeridian s b).Homotopy (capCircle s) where
  toContinuousMap := transportedMeridian s b
  map_zero_left _ := rfl
  map_one_left θ := transportedMeridian_end s b θ

def capCircleContraction (s : Bool) :
    (capCircle s).Homotopy (ContinuousMap.const loopCircle
      (outerNormalCap s GlobalPlumbingCore.normalZero)) where
  toFun p := outerNormalCap s ⟨(1-(p.1:ℝ)) • (normalPhase s p.2 : Plane), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.1.property.2), normalPhase_norm]
    have hr : 0 ≤ normalRadius := by norm_num [normalRadius]
    nlinarith [p.1.property.1]⟩
  continuous_toFun := by
    apply (outerNormalCap s).continuous.comp
    apply Continuous.subtype_mk
    unfold normalPhase
    fun_prop
  map_zero_left θ := by
    change outerNormalCap s _ = outerNormalCap s (normalPhase s θ)
    apply congrArg (outerNormalCap s)
    apply Subtype.ext
    simp
  map_one_left θ := by
    change outerNormalCap s _ = outerNormalCap s GlobalPlumbingCore.normalZero
    apply congrArg (outerNormalCap s)
    apply Subtype.ext
    simp [GlobalPlumbingCore.normalZero]

/-- Both ORIGINAL port longitudes have an explicit boundary contraction. -/
def portLongitudeContraction (s b : Bool) :
    (portLongitude s b).Homotopy (ContinuousMap.const loopCircle
      (outerNormalCap s GlobalPlumbingCore.normalZero)) :=
  ((portAnnulusHomotopy s b).trans (portMeridianHomotopy s (!b))).trans
    (capCircleContraction s)

end Poincare4D.ActualRawCorrectedTraceBridge
