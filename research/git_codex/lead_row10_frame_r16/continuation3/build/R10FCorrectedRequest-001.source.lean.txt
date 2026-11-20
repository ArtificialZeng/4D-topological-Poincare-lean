import R10FFrame
import LocalAdmissibleCollar

/-! The native H4 request and placement on the corrected six-layer stage. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.Corrected

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 PlacementContractR4
open ThreadingContract (OpenHandle OpenCollar)
open OriginalCountableMorseDecomposition Section10Skeleton ProperCobordism
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
open CoreCassonTarget (rootKinks OpenAttachingRegion standardAttachingMap)

structure FramedTower (N : Type) [TopologicalSpace N] (Q : LevelTree) where
  intoLevel : C(Stage Q 5, N)
  tower_embedding : IsClosedEmbedding intoLevel
  cut : ℝ
  cut_pos : 0 < cut
  cut_lt : cut < FiniteKinkPorts.outerRadius (rootKinks Q)
  frame : C(OpenCollar Q cut, N)
  frame_embedding : IsEmbedding frame
  frame_root : ∀ (a : OpenAttachingRegion Q) (x : OpenCollar Q cut),
    x.val = standardAttachingMap Q a → frame x = intoLevel (rootOpen Q 5 a)

section Actual

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Euclidean4 X]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ X] {U : Opens X}

structure ActualFrame (_R : OriginalRealization U) (S : Set (W U)) (Q : LevelTree) where
  charts : ChartedSpace (EuclideanHalfSpace 4) S
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ S
  inclusion_smooth : letI := charts; ContMDiff (𝓡∂ 4)
    NativeComparisonTransport.nativeModel ∞ (Subtype.val : S → W U)
  framed : FramedTower S Q
  frameExtension : OpenPartialHomeomorph (ℂ × ℂ) S
  frame_source : ∀ x : OpenCollar Q framed.cut,
    ((x.val.1 : ℂ), (x.val.2 : ℂ)) ∈ frameExtension.source
  frame_agree : ∀ x : OpenCollar Q framed.cut,
    frameExtension ((x.val.1 : ℂ), (x.val.2 : ℂ)) = framed.frame x
  frame_smooth : letI := charts; ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞
    frameExtension frameExtension.source
  frame_inverse_smooth : letI := charts; ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞
    frameExtension.symm frameExtension.target

structure Request (R : OriginalRealization U) (S₀ S₁ : Set (W U)) (Q : LevelTree) where
  sourceFrame : ActualFrame R S₀ Q
  targetFrame : ActualFrame R S₁ Q
  flow : ThreadingContract.LocalMorseFlow R
  protectedSet : Set (W U)
  radius : ℝ
  radius_ok : 0 < radius ∧ radius < GlobalSelfPlumbing.normalRadius

end Actual

namespace FramedTower
variable {N : Type} [TopologicalSpace N] {Q : LevelTree} (F : FramedTower N Q)

private theorem rootCut (a : OpenAttachingRegion Q) :
    F.cut < ‖(a.1 : ℂ)‖ := by
  rw [mem_sphere_zero_iff_norm.mp a.1.property]
  exact F.cut_lt

def rootInCollar : C(OpenAttachingRegion Q, OpenCollar Q F.cut) :=
  ⟨fun a => ⟨standardAttachingMap Q a, F.rootCut a⟩,
    (standardAttachingMap Q).continuous.subtype_mk _⟩

theorem rootInCollar_embedding : IsEmbedding F.rootInCollar := by
  apply IsEmbedding.of_comp F.rootInCollar.continuous continuous_subtype_val
  exact (IsEmbedding.inclusion sphere_subset_closedBall).prodMap IsEmbedding.id

end FramedTower

variable {N : Type} [TopologicalSpace N] {Q : LevelTree}

structure MarkedStageChoice (F : FramedTower N Q) where
  collar : AdmissibleCollar Q F.cut
  frame_agreement : ∀ x : OpenCollar Q F.cut,
    F.intoLevel (collar.closedFrame
      (collarRestriction Q collar.closedCut F.cut collar.closedCut_lt x)) = F.frame x

structure Placement (F : FramedTower N Q) (X : Type) [TopologicalSpace X] where
  intoTower : C(X, Stage Q 5)
  embedding : IsEmbedding intoTower
  attaching : C(OpenAttachingRegion Q, X)
  attaching_embedding : IsEmbedding attaching
  collar : C(OpenCollar Q F.cut, X)
  collar_embedding : IsEmbedding collar
  collar_root : ∀ (a : OpenAttachingRegion Q) (x : OpenCollar Q F.cut),
    x.val = standardAttachingMap Q a → collar x = attaching a
  frame_eq : ∀ x, F.intoLevel (intoTower (collar x)) = F.frame x

structure RelativeOpenStandard {F : FramedTower N Q} {X : Type} [TopologicalSpace X]
    (P : Placement F X) where
  e : X ≃ₜ OpenHandle Q
  collar_eq : ∀ x : OpenCollar Q F.cut, e (P.collar x) = x.val

variable {F : FramedTower N Q} {G : GeometricTower Q 5}

def placementOf (A : MarkedStageChoice F) (S : SourcePlacementR4 G)
    (L : CollarLiftR4 A.collar S) : Placement F S.defining.Retained where
  intoTower := S.intoTower.comp ⟨Subtype.val, continuous_subtype_val⟩
  embedding := S.embedding.comp IsEmbedding.subtypeVal
  attaching := L.collar.comp F.rootInCollar
  attaching_embedding := L.embedding.comp F.rootInCollar_embedding
  collar := L.collar
  collar_embedding := L.embedding
  collar_root := fun a x hx => congrArg L.collar (Subtype.ext hx :
    x = F.rootInCollar a)
  frame_eq := by
    intro x
    change F.intoLevel (S.intoTower (L.collar x).val) = F.frame x
    rw [L.restrict_eq, L.closed_eq]
    exact A.frame_agreement x

end Poincare4D.R10F.Corrected
