import OriginalProtectedCriticalFlow
import ActualNextBeltBarrier

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCriticalBarrierFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport NormalTubeParallelTransversality ActualTubeParallelAmbientIsotopy
open ActualIndexTwoAttachingTubeClearance ActualNormalTubeObstacleAvoidance
open ActualCommonLevelNext ActualCriticalSurgeryComplement ActualCriticalBeltBarrier
open CountableMorseSupplier ActualCriticalShellField ActualRadialExteriorPatch ActualCriticalSafeSlab
open ProperJointHandles OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b a₀ b₀ c₂ : ℝ}
  {R : RegularBand U g a b} {N : Set (CappedCylinder (U:Set P))}

/-- The WHOLE actual moved p-belt reaches the SAME original q outgoing level
under an internally produced smooth complete native flow, and its entire
crossing trajectory avoids the SAME original CLOSED barrier. Neither the
clearance radius nor a field, flow or protected trajectory is a final input.
This is not yet original attachment compatibility or a complement diffeomorphism. -/
theorem exists_actual_whole_belt_critical_crossing
    (D₀ : OriginalMorseData U g f₀ f₁)
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
    (h₂ : c₂+(handleRadius D₂)^2/2∈Icc a b)
    (J : JointFamily U g f₀ f₁ a₀ b₀ N)
    (q : {x : CappedCylinder (U:Set P) | g x∈Icc a₀ b₀ ∧ IsCriticalPointAt nativeModel g x})
    (hkq : J.interior.k q=2)
    (hQ : g q.val-handleHeight (indexTwoChart (J.interior.D q) hkq)∈Icc a b)
    (B : SmoothTransportFamily U g hg a b R)
    (hOnly : ∀x∈criticalSlab (indexTwoChart (J.interior.D q) hkq),
      IsCriticalPointAt nativeModel g x → x=q.val)
    (hB : ∀x:P, f₀ x∈Icc
      (g q.val-handleHeight (indexTwoChart (J.interior.D q) hkq))
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hkq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT : ∀x:U, f₁ x∈Icc
      (g q.val-handleHeight (indexTwoChart (J.interior.D q) hkq))
      (g q.val+handleHeight (indexTwoChart (J.interior.D q) hkq)/2) →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    {ε : ℝ} (hε : 0<ε) :
    let Dq := indexTwoChart (J.interior.D q) hkq
    let ell := g q.val-handleHeight Dq
    let upper := g q.val+handleHeight Dq/2
    let _ := bandLevelChartedSpace R hg ell hQ
    ∃a' : NormalBall (handleRadius D₂),
      ‖a'.val‖<ε ∧ ‖a'.val‖<handleRadius D₂/4 ∧
      ∃ρ:ℝ,0<ρ ∧ ρ<handleRadius Dq ∧
        ∃F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ),
          ∃Φ : ActualRadialExteriorFlow F,
            ∀u : CellBoundary 3,
              (∀t∈Icc (0:ℝ) (upper-ell),
                Φ.flow (movedBeltAtNext D₂ h₂ Dq hQ B a' u).val t∉
                  closedChartBall Dq (barrierRadius Dq ρ) ∧
                Φ.flow (movedBeltAtNext D₂ h₂ Dq hQ B a' u).val t∈safeSlab Dq ρ ∧
                g (Φ.flow (movedBeltAtNext D₂ h₂ Dq hQ B a' u).val t)=ell+t) ∧
              g (Φ.flow (movedBeltAtNext D₂ h₂ Dq hQ B a' u).val (upper-ell))=
                g q.val+(handleRadius Dq)^2/2 := by
  let Dq := indexTwoChart (J.interior.D q) hkq
  let _ := bandLevelChartedSpace R hg (g q.val-handleHeight Dq) hQ
  obtain ⟨a',ha',har,_hc,ρ,hρ,hρr,_hbpos,_hblow,_hbup,_hbR,_hbs,_hbcomp,_hbclosed,havoid⟩ :=
    exists_actual_next_belt_barrier D₂ h₂ Dq hQ B hε
  obtain ⟨F,Φ,hprotect⟩ := exists_joint_protected_critical_flow D₀ J q hkq hρ hρr hOnly hB hT
  refine ⟨a',ha',har,ρ,hρ,hρr,F,Φ,?_⟩
  intro u
  let x := (movedBeltAtNext D₂ h₂ Dq hQ B a' u).val
  have hx : g x=g q.val-handleHeight Dq :=
    (movedBeltAtNext D₂ h₂ Dq hQ B a' u).property
  have hav : x∉closedChartBall Dq (barrierRadius Dq ρ) :=
    fun hc => Set.disjoint_left.mp havoid ⟨u,rfl⟩ hc
  obtain ⟨htime,hend⟩ := hprotect x hx hav
  refine ⟨?_,hend⟩
  intro t ht
  obtain ⟨hball,hsafe,hheight⟩ := htime t ht
  exact ⟨hball,hsafe,hheight.trans (congrArg (fun v:ℝ => v+t) hx)⟩

end Poincare4D.ActualCriticalBarrierFlow
