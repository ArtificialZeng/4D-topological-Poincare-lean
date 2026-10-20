import OriginalCountableMorseDecomposition

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualWorkingLevelEndComponents
open ProperCobordism NativeComparisonTransport OriginalCountableMorseDecomposition

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (n : ℕ)
  (x : CappedCylinder (U:Set P))

/-- A genuinely nonprecompact component of the actual original tail has a
point escaping the next actual compact stage. BOTH original whole-time
deformation trajectories of this point stay in that SAME tail component. -/
theorem original_noncompact_tail_component_trajectories
    (hC : ¬IsCompact (closure (connectedComponentIn ((R.exhaustion n)ᶜ) x))) :
    ∃ y : CappedCylinder (U:Set P),
      y ∈ connectedComponentIn ((R.exhaustion n)ᶜ) x ∧
      y ∉ R.exhaustion (n+1) ∧
      (∀ t : unitInterval, R.bottom_deformation (t,y) ∈
        connectedComponentIn ((R.exhaustion n)ᶜ) x) ∧
      (∀ t : unitInterval, R.top_deformation (t,y) ∈
        connectedComponentIn ((R.exhaustion n)ᶜ) x) := by
  let C := connectedComponentIn ((R.exhaustion n)ᶜ) x
  have hn : ¬C ⊆ R.exhaustion (n+1) := by
    intro hs
    apply hC
    exact (R.exhaustion.isCompact (n+1)).of_isClosed_subset isClosed_closure
      (closure_minimal hs (R.exhaustion.isCompact (n+1)).isClosed)
  obtain ⟨y,hy,hyout⟩ := not_subset.mp hn
  have hcomp : connectedComponentIn ((R.exhaustion n)ᶜ) y=C :=
    (connectedComponentIn_eq hy).symm
  have htrajectory (f : unitInterval → CappedCylinder (U:Set P))
      (hf : Continuous f) (hzero : f 0=y)
      (hstay : ∀t, f t ∈ (R.exhaustion n)ᶜ) : ∀t, f t∈C := by
    have hp : IsPreconnected (range f) := isPreconnected_range hf
    have hs : range f ⊆ connectedComponentIn ((R.exhaustion n)ᶜ) y :=
      hp.subset_connectedComponentIn ⟨0,hzero⟩ (by rintro _ ⟨t,rfl⟩;exact hstay t)
    rw [hcomp] at hs
    exact fun t=>hs ⟨t,rfl⟩
  refine ⟨y,hy,hyout,?_,?_⟩
  · exact htrajectory (fun t=>R.bottom_deformation (t,y))
      (R.bottom_deformation.continuous.comp (continuous_id.prodMk continuous_const))
      (R.bottom_deformation.map_zero_left y) (fun t=>(R.control n).1 t y hyout)
  · exact htrajectory (fun t=>R.top_deformation (t,y))
      (R.top_deformation.continuous.comp (continuous_id.prodMk continuous_const))
      (R.top_deformation.map_zero_left y) (fun t=>(R.control n).2.1 t y hyout)

/-- Actual surjectivity-on-components input: every nonprecompact component
of the SAME original tail meets BOTH literal physical ends. No injectivity
on components, handle exchange, or simple connectivity of a level is asserted. -/
theorem original_noncompact_tail_component_meets_both_ends
    (hC : ¬IsCompact (closure (connectedComponentIn ((R.exhaustion n)ᶜ) x))) :
    (∃ p : P, bottom (U:Set P) p ∈ connectedComponentIn ((R.exhaustion n)ᶜ) x) ∧
    (∃ q : U, top (U:Set P) q ∈ connectedComponentIn ((R.exhaustion n)ᶜ) x) := by
  obtain ⟨y,_,_,hbottom,htop⟩ := original_noncompact_tail_component_trajectories R n x hC
  refine ⟨⟨R.bottom_retraction y,?_⟩,⟨R.top_retraction y,?_⟩⟩
  · have he : R.bottom_deformation (1,y)=bottom (U:Set P) (R.bottom_retraction y) :=
      R.bottom_deformation.map_one_left y
    exact (congrArg (fun z=>z∈connectedComponentIn ((R.exhaustion n)ᶜ) x) he).mp (hbottom 1)
  · have he : R.top_deformation (1,y)=top (U:Set P) (R.top_retraction y) :=
      R.top_deformation.map_one_left y
    exact (congrArg (fun z=>z∈connectedComponentIn ((R.exhaustion n)ᶜ) x) he).mp (htop 1)

end Poincare4D.ActualWorkingLevelEndComponents
