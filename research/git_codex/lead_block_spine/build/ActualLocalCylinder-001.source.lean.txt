import LocalCylinderInjective
import SpineCandidate

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)

 def localCoordinates (b : Bool) : GlobalSelfPlumbing.LocalPatch b ≃ₜ
    KinkyPlumbing.closedCrossSet normalRadius portRadius :=
  KinkyPlumbing.closedPlumbingHomeomorph b (by norm_num [normalRadius,portRadius])

 theorem localBoundary_iff_rim (b : Bool) (p : GlobalSelfPlumbing.LocalPatch b) :
    p ∈ GlobalPlumbingBoundaryDefs.localBoundary b ↔
      (localCoordinates b p : KinkyPlumbing.Ambient) ∈ localRim := by
  have hp := (localCoordinates b p).property
  change ¬ (_ < normalRadius ∨ _ < normalRadius) ↔ _
  simp only [not_or,not_lt]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨ha,hb,?_⟩
    rcases hp with h | h
    · exact Or.inl ⟨h.1,le_antisymm h.2 hb⟩
    · exact Or.inr ⟨le_antisymm h.1 ha,h.2⟩
  · intro h
    exact ⟨h.1,h.2.1⟩

 theorem localCoordinates_homotopy (b : Bool) (p : GlobalSelfPlumbing.LocalPatch b) (t : I) :
    (localCoordinates b (GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm t,p)) :
      KinkyPlumbing.Ambient) = localCylinder t (localCoordinates b p) := by
  unfold GlobalPlumbingRetraction.localHomotopy
  rw [show localCoordinates b = KinkyPlumbing.closedPlumbingHomeomorph b
    (by norm_num : normalRadius ≤ portRadius) from rfl, Homeomorph.apply_symm_apply]
  change LocalPlumbingRetraction.homotopyAmbient (portRadius / (portRadius-normalRadius))
      (unitInterval.symm t,(localCoordinates b p : KinkyPlumbing.Ambient)) = _
  have hc : portRadius / (portRadius-normalRadius) = 2 := by norm_num [normalRadius,portRadius]
  rw [hc]
  rfl

 theorem actual_local_time_eq (b : Bool) (p q : GlobalSelfPlumbing.LocalPatch b) (t u : I)
    (hp : p ∈ GlobalPlumbingBoundaryDefs.localBoundary b)
    (hq : q ∈ GlobalPlumbingBoundaryDefs.localBoundary b)
    (he : GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm t,p) =
      GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm u,q)) : t = u := by
  apply localCylinder_time_eq t u (localCoordinates b p) (localCoordinates b q)
    ((localBoundary_iff_rim b p).mp hp) ((localBoundary_iff_rim b q).mp hq)
  simpa only [localCoordinates_homotopy] using
    congrArg (fun x => (localCoordinates b x : KinkyPlumbing.Ambient)) he

 theorem actual_local_injective (b : Bool) (p q : GlobalSelfPlumbing.LocalPatch b) (t : I)
    (ht : 0 < (t : ℝ))
    (hp : p ∈ GlobalPlumbingBoundaryDefs.localBoundary b)
    (hq : q ∈ GlobalPlumbingBoundaryDefs.localBoundary b)
    (he : GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm t,p) =
      GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm t,q)) : p = q := by
  apply (localCoordinates b).injective
  apply Subtype.ext
  apply localCylinder_injective_pos t ht (localCoordinates b p) (localCoordinates b q)
    ((localBoundary_iff_rim b p).mp hp) ((localBoundary_iff_rim b q).mp hq)
  simpa only [localCoordinates_homotopy] using
    congrArg (fun x => (localCoordinates b x : KinkyPlumbing.Ambient)) he

end Poincare4D.BlockSpineConstruction
