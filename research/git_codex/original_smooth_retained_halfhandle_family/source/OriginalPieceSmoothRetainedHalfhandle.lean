import OriginalBoundaryCompatibleNeatFamily
import ActualSmoothRetainedHalfhandle
import ActualWholeHalfhandleSeparation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.OriginalSmoothRetainedHalfhandleFamily
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  ActualOriginalTransverseEndTubes ActualRetainedTubePieces OriginalCollaredNeatTubeFamily
  BoundaryCompatibleNeatFamily ActualSmoothRetainedHalfhandle

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (m : ℕ)

/-- The actual original bottom piece supplies its own signed derivatives. -/
theorem exists_bottom_piece_smooth_retained_halfhandle
    {N : ℕ} {D : Set P} {p q : Fin N → P} {γ : Fin N → ℝ → P}
    {V : Fin N → Set P} {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily R.bottom_function (R.inputs.level m) D p q γ V T}
    {C : RetainedTubeFamily B {z | bottom (U:Set P) z ∈ retainedSet R m}}
    (F : BoundaryCompatibleFamily C R.function (bottom (U:Set P)))
    (x : Σ i : Fin N, Fin (C.pieces i).count) :
    Nonempty (BottomSmoothRetainedHalfhandle R m (F.charted.collars x) (F.halfspaces x)) := by
  have hs := (C.pieces x.1).piece_derivative_signs R.data.bottom_smooth x.2
  exact exists_original_bottom_smooth_retained_halfhandle R m
    (F.charted.collars x) (F.halfspaces x) hs.1 hs.2

/-- The genuine U-valued original top piece supplies the corresponding signs. -/
theorem exists_top_piece_smooth_retained_halfhandle
    {N : ℕ} {D : Set U} {p q : Fin N → U} {γ : Fin N → ℝ → U}
    {V : Fin N → Set U} {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily R.top_function (R.inputs.level m) D p q γ V T}
    {C : RetainedTubeFamily B {z | top (U:Set P) z ∈ retainedSet R m}}
    (F : BoundaryCompatibleFamily C R.function (top (U:Set P)))
    (x : Σ i : Fin N, Fin (C.pieces i).count) :
    Nonempty (TopSmoothRetainedHalfhandle R m (F.charted.collars x) (F.halfspaces x)) := by
  have hs := (C.pieces x.1).piece_derivative_signs R.data.top_smooth x.2
  exact exists_original_top_smooth_retained_halfhandle R m
    (F.charted.collars x) (F.halfspaces x) hs.1 hs.2

end Poincare4D.OriginalSmoothRetainedHalfhandleFamily
