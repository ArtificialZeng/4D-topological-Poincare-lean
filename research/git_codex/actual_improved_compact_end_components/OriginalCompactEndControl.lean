import OriginalTailComponentEnds
import FilledHullCompact
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualImprovedCompactEndComponents
open ProperCobordism OriginalCountableMorseDecomposition ProperEndExhaustion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Local connectedness of the literal capped cylinder, including its physical ends. -/
theorem actual_locallyConnectedSpace : LocallyConnectedSpace (CappedCylinder (U:Set P)) := by
  let : LocallyConnectedSpace P := ChartedSpace.locallyConnectedSpace Euclidean4 P
  let : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact (CappedBoundary.cappedOpen U).isOpen.locallyConnectedSpace

/-- Local compactness uses the actual open capped-cylinder model. -/
theorem actual_locallyCompactSpace : LocallyCompactSpace (CappedCylinder (U:Set P)) := by
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  exact (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace

variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] (R : OriginalRealization U)
include R

theorem original_connectedSpace : ConnectedSpace (CappedCylinder (U:Set P)) := by
  let : ContractibleSpace (CappedCylinder (U:Set P)) := R.contractible
  infer_instance

/-- The SAME actual W is noncompact: its original top retraction surjects onto
the original Euclidean cap. No boundaryless or compact-interior claim is used. -/
theorem original_noncompact_univ : ¬IsCompact (univ : Set (CappedCylinder (U:Set P))) := by
  intro hc
  obtain ⟨e⟩ := R.cap_euclidean
  have hs : Function.Surjective R.top_retraction := by
    intro u
    exact ⟨top (U:Set P) u,DFunLike.congr_fun R.top_retracts u⟩
  have hsurj : Function.Surjective
      (fun x : CappedCylinder (U:Set P)=>e (R.top_retraction x)) := e.surjective.comp hs
  have hcompact : IsCompact (univ : Set Euclidean4) := by
    have ht := hc.image (e.continuous.comp R.top_retraction.continuous)
    rw [image_univ] at ht
    change IsCompact (range (fun x : CappedCylinder (U:Set P)=>e (R.top_retraction x))) at ht
    rw [hsurj.range_eq] at ht
    exact ht
  exact noncompact_univ Euclidean4 hcompact

/-- Every actual compactum has a compact controlling set for ALL FIVE original
control clauses. Absorb it into an original Morse sublevel; weaken avoidance,
retaining the original whole deformations and actual based loop homotopies. -/
theorem original_compact_control {K : Set (CappedCylinder (U:Set P))} (hK : IsCompact K) :
    ∃ L : Set (CappedCylinder (U:Set P)), IsCompact L ∧ K⊆interior L ∧
      StepControl (bottom (U:Set P)) (top (U:Set P))
        R.bottom_deformation.toHomotopy.toContinuousMap
        R.top_deformation.toHomotopy.toContinuousMap K L := by
  obtain ⟨n,hn⟩ := R.exhaustion.exists_superset_of_isCompact hK
  refine ⟨R.exhaustion (n+1),R.exhaustion.isCompact (n+1),
    hn.trans (R.exhaustion.subset_interior_succ n),?_⟩
  obtain ⟨hH,hJ,hW,hP,hU⟩ := R.control n
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t x hx hmem
    exact hH t x hx (hn hmem)
  · intro t x hx hmem
    exact hJ t x hx (hn hmem)
  · intro x γ hγ
    obtain ⟨F,hF⟩ := hW x γ hγ
    exact ⟨F,fun t hmem=>hF t (hn hmem)⟩
  · intro x γ hγ
    obtain ⟨F,hF⟩ := hP x γ hγ
    exact ⟨F,fun t hmem=>hF t (hn hmem)⟩
  · intro x γ hγ
    obtain ⟨F,hF⟩ := hU x γ hγ
    exact ⟨F,fun t hmem=>hF t (hn hmem)⟩

/-- At arbitrary compact stages, nonprecompactness produces an actual escaping
point whose TWO original whole-time trajectories remain in the SAME component.
The explicit control input is the existing five-clause StepControl. -/
theorem original_noncompact_component_trajectories
    {K L : Set (CappedCylinder (U:Set P))} (hL : IsCompact L)
    (hcontrol : StepControl (bottom (U:Set P)) (top (U:Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap K L)
    (x : CappedCylinder (U:Set P))
    (hC : ¬IsCompact (closure (connectedComponentIn Kᶜ x))) :
    ∃ y : CappedCylinder (U:Set P),
      y∈connectedComponentIn Kᶜ x ∧ y∉L ∧
      (∀t : unitInterval,R.bottom_deformation (t,y)∈connectedComponentIn Kᶜ x) ∧
      (∀t : unitInterval,R.top_deformation (t,y)∈connectedComponentIn Kᶜ x) := by
  let C := connectedComponentIn Kᶜ x
  have hn : ¬C⊆L := by
    intro hs
    exact hC (hL.of_isClosed_subset isClosed_closure (closure_minimal hs hL.isClosed))
  obtain ⟨y,hy,hyout⟩ := not_subset.mp hn
  have hcomp : connectedComponentIn Kᶜ y=C := (connectedComponentIn_eq hy).symm
  have htrajectory (f : unitInterval → CappedCylinder (U:Set P))
      (hf : Continuous f) (hzero : f 0=y)
      (hstay : ∀t,f t∈Kᶜ) : ∀t,f t∈C := by
    have hp : IsPreconnected (range f) := isPreconnected_range hf
    have hs : range f⊆connectedComponentIn Kᶜ y :=
      hp.subset_connectedComponentIn ⟨0,hzero⟩ (by rintro _ ⟨t,rfl⟩;exact hstay t)
    rw [hcomp] at hs
    exact fun t=>hs ⟨t,rfl⟩
  refine ⟨y,hy,hyout,?_,?_⟩
  · exact htrajectory (fun t=>R.bottom_deformation (t,y))
      (R.bottom_deformation.continuous.comp (continuous_id.prodMk continuous_const))
      (R.bottom_deformation.map_zero_left y) (fun t=>hcontrol.1 t y hyout)
  · exact htrajectory (fun t=>R.top_deformation (t,y))
      (R.top_deformation.continuous.comp (continuous_id.prodMk continuous_const))
      (R.top_deformation.map_zero_left y) (fun t=>hcontrol.2.1 t y hyout)

/-- Actual physical-end points in every nonprecompact component at arbitrary
controlled compact stages. This is surjectivity, with no injectivity conclusion. -/
theorem original_noncompact_component_meets_both_ends
    {K L : Set (CappedCylinder (U:Set P))} (hL : IsCompact L)
    (hcontrol : StepControl (bottom (U:Set P)) (top (U:Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap K L)
    (x : CappedCylinder (U:Set P))
    (hC : ¬IsCompact (closure (connectedComponentIn Kᶜ x))) :
    (∃p : P,bottom (U:Set P) p∈connectedComponentIn Kᶜ x) ∧
    (∃q : U,top (U:Set P) q∈connectedComponentIn Kᶜ x) := by
  obtain ⟨y,_,_,hbottom,htop⟩ :=
    original_noncompact_component_trajectories R hL hcontrol x hC
  refine ⟨⟨R.bottom_retraction y,?_⟩,⟨R.top_retraction y,?_⟩⟩
  · have he : R.bottom_deformation (1,y)=bottom (U:Set P) (R.bottom_retraction y) :=
      R.bottom_deformation.map_one_left y
    exact (congrArg (fun z=>z∈connectedComponentIn Kᶜ x) he).mp (hbottom 1)
  · have he : R.top_deformation (1,y)=top (U:Set P) (R.top_retraction y) :=
      R.top_deformation.map_one_left y
    exact (congrArg (fun z=>z∈connectedComponentIn Kᶜ x) he).mp (htop 1)

end Poincare4D.ActualImprovedCompactEndComponents
