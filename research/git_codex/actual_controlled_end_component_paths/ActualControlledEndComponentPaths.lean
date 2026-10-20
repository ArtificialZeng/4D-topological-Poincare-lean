import ActualRetainedComponentPaths
import ActualControlledClosedTailExhaustion

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualControlledEndComponentPaths
open ProperCobordism OriginalCountableMorseDecomposition ProperEndExhaustion
  ActualClosedTailCompactRegion ActualRetainedComponentPaths
  ActualControlledClosedTailExhaustion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- Retracting the genuine component path gives a bottom-end path in the
protected complement. Only the original time-one control is used. -/
theorem original_controlled_bottom_joinedIn (m : ℕ)
    {K L : Set (CappedCylinder (U:Set P))}
    (hcontrol : StepControl (bottom (U:Set P)) (top (U:Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap K L)
    (hnext : retainedSet R m ⊆ Lᶜ) (p q : P)
    (hp : bottom (U:Set P) p ∈ retainedSet R m)
    (hq : bottom (U:Set P) q ∈
      connectedComponentIn (retainedSet R m) (bottom (U:Set P) p)) :
    JoinedIn {z:P | bottom (U:Set P) z ∈ Kᶜ} p q := by
  have hpath := (original_retained_component_joinedIn R m _ hp _ hq).map
    R.bottom_retraction.continuous.continuousOn
  have hp' : R.bottom_retraction (bottom (U:Set P) p)=p :=
    DFunLike.congr_fun R.bottom_retracts p
  have hq' : R.bottom_retraction (bottom (U:Set P) q)=q :=
    DFunLike.congr_fun R.bottom_retracts q
  rw [hp',hq'] at hpath
  apply hpath.mono
  rintro z ⟨x,hx,rfl⟩
  have hxL : x∉L := hnext (connectedComponentIn_subset _ _ hx)
  have hs := hcontrol.1 1 x hxL
  change R.bottom_deformation (1,x)∈Kᶜ at hs
  have he : R.bottom_deformation (1,x)=bottom (U:Set P) (R.bottom_retraction x) :=
    R.bottom_deformation.map_one_left x
  exact (congrArg (fun z=>z∈Kᶜ) he).mp hs

/-- The corresponding protected path in the original top end. -/
theorem original_controlled_top_joinedIn (m : ℕ)
    {K L : Set (CappedCylinder (U:Set P))}
    (hcontrol : StepControl (bottom (U:Set P)) (top (U:Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap K L)
    (hnext : retainedSet R m ⊆ Lᶜ) (p q : U)
    (hp : top (U:Set P) p ∈ retainedSet R m)
    (hq : top (U:Set P) q ∈
      connectedComponentIn (retainedSet R m) (top (U:Set P) p)) :
    JoinedIn {z:U | top (U:Set P) z ∈ Kᶜ} p q := by
  have hpath := (original_retained_component_joinedIn R m _ hp _ hq).map
    R.top_retraction.continuous.continuousOn
  have hp' : R.top_retraction (top (U:Set P) p)=p :=
    DFunLike.congr_fun R.top_retracts p
  have hq' : R.top_retraction (top (U:Set P) q)=q :=
    DFunLike.congr_fun R.top_retracts q
  rw [hp',hq'] at hpath
  apply hpath.mono
  rintro z ⟨x,hx,rfl⟩
  have hxL : x∉L := hnext (connectedComponentIn_subset _ _ hx)
  have hs := hcontrol.2.1 1 x hxL
  change R.top_deformation (1,x)∈Kᶜ at hs
  have he : R.top_deformation (1,x)=top (U:Set P) (R.top_retraction x) :=
    R.top_deformation.map_one_left x
  exact (congrArg (fun z=>z∈Kᶜ) he).mp hs

/-- SAME original R supplies cofinally many actual closed tails, with genuine
paths in each previous physical end between points in one next ambient
component. This does not claim injectivity at a single stage or embedded arcs. -/
theorem exists_original_controlled_end_component_paths :
    ∃j:ℕ→ℕ, j 0=0 ∧ StrictMono j ∧ (∀m:ℕ,∃n:ℕ,m<j n) ∧
      ∀n:ℕ,
        (∀p q:P, bottom (U:Set P) p ∈ retainedSet R (j (n+1)) →
          bottom (U:Set P) q ∈ connectedComponentIn
            (retainedSet R (j (n+1))) (bottom (U:Set P) p) →
          JoinedIn {z:P | bottom (U:Set P) z ∈ retainedSet R (j n)} p q) ∧
        (∀p q:U, top (U:Set P) p ∈ retainedSet R (j (n+1)) →
          top (U:Set P) q ∈ connectedComponentIn
            (retainedSet R (j (n+1))) (top (U:Set P) p) →
          JoinedIn {z:U | top (U:Set P) z ∈ retainedSet R (j n)} p q) := by
  obtain ⟨j,F,T,hj0,hjmono,hjcofinal,_hF,_hdom,_hnested,_hcover,
    hactual,hT,_hgeometry,hcontrol⟩ :=
    exists_original_controlled_closed_tail_exhaustion R
  have htail (n:ℕ) : retainedSet R (j n)=(interior (F n))ᶜ :=
    (hactual n).symm.trans (hT n)
  refine ⟨j,hj0,hjmono,hjcofinal,?_⟩
  intro n
  constructor
  · intro p q hp hq
    have hpq := original_controlled_bottom_joinedIn R (j (n+1))
      (hcontrol n) (by rw [htail (n+1)]) p q hp hq
    simpa only [←htail n] using hpq
  · intro p q hp hq
    have hpq := original_controlled_top_joinedIn R (j (n+1))
      (hcontrol n) (by rw [htail (n+1)]) p q hp hq
    simpa only [←htail n] using hpq

end Poincare4D.ActualControlledEndComponentPaths
