import TransverseLocalMeetings
import CompactParameterMeetings
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.TransverseSphereIntersections
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts OriginalSmoothSphereTubes

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]

/-- Finite ACTUAL parameter meetings of two transverse framed smooth S2s.
No finiteness, isolatedness, prechosen local inverse or desired rank is an
input. The proof uses actual tangent complementarity, actual immersion
injectivity, the proved charted IFT and compact original sphere sources.
Only one closed embedding is needed for compactness; X need not be T2. -/
theorem finite_transverse_parameter_meetings
    (e f : CellBoundary 3→X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
    (heClosed : IsClosedEmbedding e)
    (Ce : ContinuousNormalFrame e) (Cf : ContinuousNormalFrame f)
    (ht : ∀u v (h : e u=f v),MeetTransverseAt e f u v h) :
    {q : CellBoundary 3×CellBoundary 3 | e q.1=f q.2}.Finite := by
  apply finite_compact_of_local_unique _ (compact_parameter_meetings e heClosed f hf.continuous)
  intro q hq
  exact local_unique_transverse_meeting e f he hf Ce Cf q.1 q.2 hq (ht q.1 q.2 hq)

/-- The actual common POINT set, not merely parameter witnesses, is finite. -/
theorem finite_transverse_sphere_intersection
    (e f : CellBoundary 3→X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
    (heClosed : IsClosedEmbedding e)
    (Ce : ContinuousNormalFrame e) (Cf : ContinuousNormalFrame f)
    (ht : ∀u v (h : e u=f v),MeetTransverseAt e f u v h) :
    (range e∩range f).Finite := by
  have hfin := (finite_transverse_parameter_meetings e f he hf heClosed Ce Cf ht).image
    (fun q : CellBoundary 3×CellBoundary 3=>e q.1)
  have heq : (fun q : CellBoundary 3×CellBoundary 3=>e q.1) ''
      {q | e q.1=f q.2}=range e∩range f := by
    ext x
    constructor
    · rintro ⟨⟨u,v⟩,h,rfl⟩
      exact ⟨⟨u,rfl⟩,⟨v,h.symm⟩⟩
    · rintro ⟨⟨u,rfl⟩,⟨v,h⟩⟩
      exact ⟨(u,v),h.symm,rfl⟩
  rw [heq] at hfin
  exact hfin

/-- The original two-closed-embedding, interior-meeting contract.
The forward-target-coordinate proof is actually stronger: the explicitly
recorded interior condition is not needed and no boundaryless X is assumed. -/
theorem finite_transverse_interior_sphere_meetings
    (e f : CellBoundary 3→X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
    (heClosed : IsClosedEmbedding e) (_hfClosed : IsClosedEmbedding f)
    (Ce : ContinuousNormalFrame e) (Cf : ContinuousNormalFrame f)
    (_hInterior : ∀u v,e u=f v→(𝓡∂ 4).IsInteriorPoint (e u))
    (ht : ∀u v (h : e u=f v),MeetTransverseAt e f u v h) :
    {q : CellBoundary 3×CellBoundary 3 | e q.1=f q.2}.Finite :=
  finite_transverse_parameter_meetings e f he hf heClosed Ce Cf ht

end Poincare4D.TransverseSphereIntersections
