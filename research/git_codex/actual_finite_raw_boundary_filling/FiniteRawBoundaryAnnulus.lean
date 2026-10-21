import FiniteRawBoundaryCore

/-! The literal CP1 signed plumbing annuli, included into each actual local
patch of an arbitrary finite-kink quotient. No outside-base path is assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFiniteRawBoundaryFilling
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing unitInterval
open ActualRawCorrectedTraceBridge (OneSign portCircle portBase normalBase normalPhase
  radialLocal swappedRadialLocal)

def oppositePort {n : ℕ} (a : FiniteKinkPorts.Label n) : FiniteKinkPorts.Label n :=
  (a.1,!a.2)

def localAnnulus (r b : Bool) : C(I × loopCircle,LocalPatch r) :=
  if b then
    ⟨swappedRadialLocal r,by
      apply (KinkyPlumbing.closedPlumbingHomeomorph r
        (by norm_num : normalRadius ≤ portRadius)).symm.continuous.comp
      apply Continuous.subtype_mk
      apply (KinkyPlumbing.signedSwap r).continuous.comp
      unfold ActualRawCorrectedTraceBridge.radialPhysical
        ActualRawCorrectedTraceBridge.radialA ActualRawCorrectedTraceBridge.radialB
      fun_prop⟩
  else
    ⟨radialLocal r,by
      apply (KinkyPlumbing.closedPlumbingHomeomorph r
        (by norm_num : normalRadius ≤ portRadius)).symm.continuous.comp
      apply Continuous.subtype_mk
      unfold ActualRawCorrectedTraceBridge.radialPhysical
        ActualRawCorrectedTraceBridge.radialA ActualRawCorrectedTraceBridge.radialB
      fun_prop⟩

theorem localAnnulus_mem_boundary (r b : Bool) (p : I × loopCircle) :
    localAnnulus r b p ∈ GlobalPlumbingBoundaryDefs.localBoundary r := by
  cases b
  · exact (FiniteKinkBoundary.localInclusion_mem_iff (OneSign r) 0 _).mp
      (ActualRawCorrectedTraceBridge.boundaryAnnulus r p).property
  · exact (FiniteKinkBoundary.localInclusion_mem_iff (OneSign r) 0 _).mp
      (ActualRawCorrectedTraceBridge.swappedBoundaryAnnulus r p).property

theorem localAnnulus_start (r b : Bool) (θ : loopCircle) :
    localAnnulus r b (0,θ) = localPorts r (b,(portCircle θ,normalBase)) := by
  cases b
  · exact ActualRawCorrectedTraceBridge.radialLocal_start r θ
  · apply (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (OneSign r) 0).injective
    exact (ActualRawCorrectedTraceBridge.swappedBoundaryAnnulus_start r θ).trans
      (FiniteKinkPlumbing.port_coherence (OneSign r) ⟨(0,true),(portCircle θ,normalBase)⟩).symm

theorem localAnnulus_end (r b : Bool) (θ : loopCircle) :
    localAnnulus r b (1,θ) = localPorts r (!b,(portBase,normalPhase r θ)) := by
  cases b
  · exact ActualRawCorrectedTraceBridge.radialLocal_end r θ
  · apply (FiniteKinkPlumbing.isClosedEmbedding_localInclusion (OneSign r) 0).injective
    exact (ActualRawCorrectedTraceBridge.swappedBoundaryAnnulus_end r θ).trans
      (FiniteKinkPlumbing.port_coherence (OneSign r) ⟨(0,false),(portBase,normalPhase r θ)⟩).symm

def boundaryAnnulus {n : ℕ} (s : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    C(I × loopCircle,RawBoundary s) :=
  ⟨fun p => ⟨FiniteKinkPlumbing.localInclusion s a.1 (localAnnulus (s a.1) a.2 p),by
      rw [FiniteKinkBoundary.localInclusion_mem_iff]
      exact localAnnulus_mem_boundary (s a.1) a.2 p⟩,
    ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion s a.1).continuous.comp
      (localAnnulus (s a.1) a.2).continuous).subtype_mk _⟩

theorem boundaryAnnulus_start {n : ℕ} (s : Fin n → Bool)
    (a : FiniteKinkPorts.Label n) (θ : loopCircle) :
    (boundaryAnnulus s a (0,θ) : RawSpace s) = FiniteKinkPlumbing.outsideInclusion s
      (FiniteKinkPorts.outsidePort ⟨a,(portCircle θ,normalBase)⟩) := by
  change FiniteKinkPlumbing.localInclusion s a.1 (localAnnulus (s a.1) a.2 (0,θ)) = _
  rw [localAnnulus_start]
  exact FiniteKinkPlumbing.port_coherence s ⟨a,(portCircle θ,normalBase)⟩

theorem boundaryAnnulus_end {n : ℕ} (s : Fin n → Bool)
    (a : FiniteKinkPorts.Label n) (θ : loopCircle) :
    (boundaryAnnulus s a (1,θ) : RawSpace s) = FiniteKinkPlumbing.outsideInclusion s
      (FiniteKinkPorts.outsidePort ⟨oppositePort a,(portBase,normalPhase (s a.1) θ)⟩) := by
  change FiniteKinkPlumbing.localInclusion s a.1 (localAnnulus (s a.1) a.2 (1,θ)) = _
  rw [localAnnulus_end]
  exact FiniteKinkPlumbing.port_coherence s
    ⟨oppositePort a,(portBase,normalPhase (s a.1) θ)⟩

def portLongitude {n : ℕ} (s : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    C(loopCircle,RawBoundary s) :=
  ⟨fun θ => ⟨FiniteKinkPlumbing.outsideInclusion s
      (FiniteKinkPorts.outsidePort ⟨a,(portCircle θ,normalBase)⟩),by
      rw [FiniteKinkBoundary.outsideInclusion_mem_iff,
        FiniteKinkBoundary.outsidePort_mem_boundary_iff]
      change ‖(normalBase:Plane)‖ = normalRadius
      norm_num [normalBase,normalRadius]⟩,
    by
      apply Continuous.subtype_mk
      apply (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
      apply (FiniteKinkPorts.continuous_outsidePort n).comp
      apply continuous_sigmaMk.comp
      apply Continuous.prodMk _ continuous_const
      unfold portCircle
      fun_prop⟩

def portMeridian {n : ℕ} (s : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    C(loopCircle,RawBoundary s) :=
  ⟨fun θ => ⟨FiniteKinkPlumbing.outsideInclusion s
      (FiniteKinkPorts.outsidePort ⟨a,(portBase,normalPhase (s a.1) θ)⟩),by
      rw [FiniteKinkBoundary.outsideInclusion_mem_iff,
        FiniteKinkBoundary.outsidePort_mem_boundary_iff]
      exact ActualRawCorrectedTraceBridge.normalPhase_norm (s a.1) θ⟩,
    by
      apply Continuous.subtype_mk
      apply (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
      apply (FiniteKinkPorts.continuous_outsidePort n).comp
      apply continuous_sigmaMk.comp
      apply Continuous.prodMk continuous_const
      unfold normalPhase
      fun_prop⟩

/-- Each original port longitude crosses the actual plumbing boundary to
the opposite original port's signed normal meridian. -/
def portAnnulusHomotopy {n : ℕ} (s : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    (portLongitude s a).Homotopy (portMeridian s (oppositePort a)) where
  toContinuousMap := boundaryAnnulus s a
  map_zero_left θ := by apply Subtype.ext; exact boundaryAnnulus_start s a θ
  map_one_left θ := by apply Subtype.ext; exact boundaryAnnulus_end s a θ

end Poincare4D.ActualFiniteRawBoundaryFilling
