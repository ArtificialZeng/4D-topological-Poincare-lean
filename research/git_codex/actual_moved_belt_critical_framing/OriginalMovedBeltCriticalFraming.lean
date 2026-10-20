import ActualMovedBeltCriticalFraming
import OriginalSelectedComplementDiffeomorph

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualMovedBeltCriticalFraming
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles
open OriginalCountableMorseDecomposition BoundarySeparatedOriginalRealization
open RegularMorseSphereLevels RegularChartFamilyRefinement ActualCriticalSafeSlab
open ActualMorseLevelSpheres OriginalSmoothSphereTubes ActualRadialExteriorPatch
open OriginalSmoothBufferTransport RefinedHandleCollars RegularLevelSmoothTransport
open ActualCriticalSurgeryComplement ActualIsolatedCriticalValueGap
open ActualSelectedCriticalSlabFields OriginalSelectedCriticalComplementDiffeomorph
open ActualCriticalBeltBarrier ActualCommonLevelNext ActualSmoothMorseNormalProducts

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Original M/h/p supplies ONE named boundary-separated realization and its
actual selected refinement. Every valid earlier belt/prior-band configuration
has an internally cleared, canonically crossed, genuinely normally framed image.
No singleton/window/endpoint/field/flow/frame/clearance premise remains here. -/
theorem exists_original_moved_belt_critical_framing
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃cs : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := cs
      ∃hs : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hs
        ∃U : Opens ({p}ᶜ : Set M), ∃Rsep : OriginalRealization U,
          Set.InjOn Rsep.function {x | IsCriticalPointAt nativeModel Rsep.function x} ∧
          (∀x,IsCriticalPointAt nativeModel Rsep.function x →
            (∀y:({p}ᶜ:Set M),Rsep.bottom_function y=Rsep.function x→
              ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) Rsep.bottom_function y) ∧
            (∀y:U,Rsep.top_function y=Rsep.function x→
              ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) Rsep.top_function y)) ∧
          let Rgood := refinedOriginalRealization Rsep
          HasOriginalStageFrames Rgood ∧
          (∀n,Nonempty (SmoothTransportFamily U Rgood.function Rgood.data.smooth
            (Rgood.inputs.level n) (Rgood.inputs.buffer n) (originalBufferBand Rgood n))) ∧
          ∀n (q : {x : CappedCylinder (U:Set ({p}ᶜ:Set M)) |
            Rgood.function x∈Icc (Rgood.inputs.buffer n) (Rgood.inputs.level (n+1)) ∧
              IsCriticalPointAt nativeModel Rgood.function x})
            (hkq : (Rgood.inputs.family n).interior.k q=2)
            {l r c₂ : ℝ} (band : RegularBand U Rgood.function l r)
            (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel Rgood.function)
            (h₂ : c₂+(handleRadius D₂)^2/2∈Icc l r)
            (hQ : Rgood.function q.val-
              handleHeight (indexTwoChart ((Rgood.inputs.family n).interior.D q) hkq)∈Icc l r)
            (B : SmoothTransportFamily U Rgood.function Rgood.data.smooth l r band)
            {ε : ℝ} (_hε : 0<ε),
            let Dq := indexTwoChart ((Rgood.inputs.family n).interior.D q) hkq
            let upper := Rgood.function q.val+handleHeight Dq/2
            ∃a' : NormalBall (handleRadius D₂),‖a'.val‖<ε ∧ ‖a'.val‖<handleRadius D₂/4 ∧
              ∃ρ:ℝ,∃hρ:0<ρ,∃hρr:ρ<handleRadius Dq,
                ∃up : RegularAt (g:=Rgood.function)
                    (f₀:=fun x:({p}ᶜ:Set M)=>Rgood.function (bottom (U:Set ({p}ᶜ:Set M)) x))
                    (f₁:=fun x:U=>Rgood.function (top (U:Set ({p}ᶜ:Set M)) x)) upper,
                  ∃F : ActualRadialExteriorField Dq (safeSlab Dq ρ) (matchingAnnulus Dq ρ),
                    ∃Φ : ActualRadialExteriorFlow F,
                      CanonicalMovedBeltFraming Rgood.data D₂ h₂ Dq hQ B a' hρ hρr Φ
                        (fun w _=>up.1 w.val w.property) up.2.1 up.2.2 := by
  obtain ⟨cs,hs,U,Rsep,hinj,hphysical,hframes,hbuffers,hcanonical⟩ :=
    exists_original_selected_critical_complement_diffeomorph h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := cs
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hs
  let Rgood := refinedOriginalRealization Rsep
  refine ⟨cs,hs,U,Rsep,hinj,hphysical,hframes,hbuffers,?_⟩
  intro n q hkq l r c₂ band D₂ h₂ hQ B ε hε
  let Dq := indexTwoChart ((Rgood.inputs.family n).interior.D q) hkq
  let _ := bandLevelChartedSpace band Rgood.data.smooth
    (Rgood.function q.val-handleHeight Dq) hQ
  obtain ⟨a',ha',har,_hc,ρ,hρ,hρr,_hbpos,_hblow,_hbup,_hbR,_hbs,_hbcomp,_hbclosed,havoid⟩ :=
    exists_actual_next_belt_barrier D₂ h₂ Dq hQ B hε
  obtain ⟨lo,up,F,Φ,_E,_hE,_hEinv,_hends,_hinvends⟩ := hcanonical n q hkq hρ hρr
  refine ⟨a',ha',har,ρ,hρ,hρr,up,F,Φ,?_⟩
  apply canonicalMovedBeltFraming_of_avoidance Rgood.data D₂ h₂ Dq hQ B a' hρ hρr Φ
    (fun w _=>up.1 w.val w.property) up.2.1 up.2.2
  intro u
  exact fun hb=>Set.disjoint_left.mp havoid ⟨u,rfl⟩ hb

end Poincare4D.ActualMovedBeltCriticalFraming
