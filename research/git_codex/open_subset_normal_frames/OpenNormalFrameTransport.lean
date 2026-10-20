import PartialNormalFrameTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.OpenSubsetNormalFrames
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open OriginalSmoothSphereTubes FramedSphereTransport

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y]

def inclusionPartial (O : Opens X) (o : O) : OpenPartialHomeomorph O X :=
  O.openPartialHomeomorphSubtypeCoe ⟨o⟩

omit [IsManifold (𝓡∂ 4) ∞ X] in
theorem inclusionPartial_smooth (O : Opens X) (o : O) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (inclusionPartial O o)
      (inclusionPartial O o).source :=
  (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=O) (n:=∞)).contMDiffOn

omit [IsManifold (𝓡∂ 4) ∞ X] in
theorem inclusionPartial_symm_smooth (O : Opens X) (o : O) :
    ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ (inclusionPartial O o).symm
      (inclusionPartial O o).target := by
  let F := inclusionPartial O o
  have hs : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞
      (fun z : X=>(F.symm z).val) F.target := by
    apply contMDiffOn_id.congr
    intro z hz
    exact F.right_inv hz
  intro z hz
  exact (ContMDiffWithinAt.subtypeVal_comp_iff O F.symm F.target z).mp (hs z hz)

/-- Restriction uses the actual smooth partial inverse of open inclusion. -/
def restrictContinuousNormalFrame (O : Opens X) (o : O)
    (e : CellBoundary 3→X) (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hsource : ∀u,e u∈O) (C : ContinuousNormalFrame e) :
    ContinuousNormalFrame (fun u : CellBoundary 3=>(⟨e u,hsource u⟩ : O)) := by
  let F := inclusionPartial O o
  have hs : ∀u,e u∈F.symm.source := by
    intro u
    change e u ∈ (inclusionPartial O o).target
    simpa [inclusionPartial] using hsource u
  let C' := partialTransportContinuousNormalFrame F.symm
    (inclusionPartial_symm_smooth O o) (inclusionPartial_smooth O o) e he hs C
  have hmap : F.symm∘e=(fun u : CellBoundary 3=>(⟨e u,hsource u⟩ : O)) := by
    funext u
    apply Subtype.ext
    apply F.right_inv
    change e u ∈ (inclusionPartial O o).target
    simpa [inclusionPartial] using hsource u
  exact hmap ▸ C'

/-- Inclusion sends true normal vectors through its actual derivative. -/
def includeContinuousNormalFrame (O : Opens X) (o : O)
    (e : CellBoundary 3→O) (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (C : ContinuousNormalFrame e) :
    ContinuousNormalFrame (fun u : CellBoundary 3=>(e u).val) := by
  let F := inclusionPartial O o
  have hs : ∀u,e u∈F.source := fun _=>by trivial
  exact partialTransportContinuousNormalFrame F
    (inclusionPartial_smooth O o) (inclusionPartial_symm_smooth O o) e he hs C

/-- A real diffeomorphism between inherited OPEN submanifolds transports an
ambient sphere's actual normal quotient frame, with no desired target frame. -/
def transportFrameBetweenOpens (O : Opens X) (V : Opens Y) (o : O) (v : V)
    (F : O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ V)
    (e : CellBoundary 3→X) (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hsource : ∀u,e u∈O) (C : ContinuousNormalFrame e) :
    ContinuousNormalFrame (fun u : CellBoundary 3=>(F ⟨e u,hsource u⟩).val) := by
  let eO : CellBoundary 3→O := fun u=>⟨e u,hsource u⟩
  have heO : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ eO :=
    (ContMDiff.subtypeVal_comp_iff O eO).mp he
  let C₀ := restrictContinuousNormalFrame O o e he hsource C
  let C₁ := transportContinuousNormalFrame F eO heO C₀
  exact includeContinuousNormalFrame V v (F∘eO) (F.contMDiff.comp heO) C₁

end Poincare4D.OpenSubsetNormalFrames
