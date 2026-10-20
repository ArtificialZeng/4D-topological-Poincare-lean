import OriginalFinitePi0Augmentation
import ActualProperHalfhandleHomotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.OriginalFiniteProperCollapse
open Poincare4D.OriginalFinitePi0Augmentation
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualFiniteSmoothRetainedHalfhandles ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualHalfhandleAdjunction

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}
variable {low mid deep : ℕ} {hmd : mid ≤ deep}

/-! ## Checkpoint 1: the SAME originally constructed finite stage family

The finite index below is exactly the one already stored inside the original
bottom/top native geometry of `D`: the original parent endpoint pairs refined
by the original finite collar pieces.  The smooth retained half-handles are
the SAME `D.bottom_geometry.G` and `D.top_geometry.G`; no independent witness
is selected anywhere. -/

/-- The exact original finite bottom index stored in `D`. -/
abbrev BottomIndex (D : FiniteStageGeometry R low mid deep hmd) : Type :=
  Σ i : Fin D.bottom_endpoints.count, Fin (D.bottom_geometry.C.pieces i).count

/-- The exact original finite top index stored in `D`. -/
abbrev TopIndex (D : FiniteStageGeometry R low mid deep hmd) : Type :=
  Σ i : Fin D.top_endpoints.count, Fin (D.top_geometry.C.pieces i).count

/-- The SAME original retained piece tubes at the bottom physical end. -/
def bottomTubes (D : FiniteStageGeometry R low mid deep hmd) :
    ∀ x : D.BottomIndex,
      RegularArcTube (D.bottom_geometry.F.charted.family.regions x)
        ((D.bottom_geometry.C.pieces x.1).piece x.2).center 0
        ((D.bottom_geometry.C.pieces x.1).piece x.2).center 1 :=
  fun x => (D.bottom_geometry.C.pieces x.1).piece x.2

/-- The SAME original piece collars at the bottom physical end. -/
def bottomCollars (D : FiniteStageGeometry R low mid deep hmd) :
    ∀ x : D.BottomIndex,
      CollaredNeatTube (D.bottomTubes x) R.bottom_function (R.inputs.level mid)
        {x | bottom (U:Set P) x ∈ retainedSet R mid} :=
  fun x => D.bottom_geometry.F.charted.collars x

/-- The SAME original saved half-space charts at the bottom physical end. -/
def bottomHalfspaces (D : FiniteStageGeometry R low mid deep hmd) :
    ∀ x : D.BottomIndex,
      RetainedHalfspaceChart (D.bottomCollars x) R.function (bottom (U:Set P)) :=
  fun x => D.bottom_geometry.F.halfspaces x

/-- The SAME original retained piece tubes at the top physical end. -/
def topTubes (D : FiniteStageGeometry R low mid deep hmd) :
    ∀ x : D.TopIndex,
      RegularArcTube (D.top_geometry.F.charted.family.regions x)
        ((D.top_geometry.C.pieces x.1).piece x.2).center 0
        ((D.top_geometry.C.pieces x.1).piece x.2).center 1 :=
  fun x => (D.top_geometry.C.pieces x.1).piece x.2

/-- The SAME original piece collars at the top physical end. -/
def topCollars (D : FiniteStageGeometry R low mid deep hmd) :
    ∀ x : D.TopIndex,
      CollaredNeatTube (D.topTubes x) R.top_function (R.inputs.level mid)
        {x | top (U:Set P) x ∈ retainedSet R mid} :=
  fun x => D.top_geometry.F.charted.collars x

/-- The SAME original saved half-space charts at the top physical end. -/
def topHalfspaces (D : FiniteStageGeometry R low mid deep hmd) :
    ∀ x : D.TopIndex,
      RetainedHalfspaceChart (D.topCollars x) R.function (top (U:Set P)) :=
  fun x => D.top_geometry.F.halfspaces x

/-- **Checkpoint 1.**  The canonical finite smooth retained family at the
literal same regular level `mid`, with the SAME original smooth retained
half-handles `D.bottom_geometry.G` and `D.top_geometry.G`.  Every one of the
geometric record fields is filled from the SAME original `D` data; the
generic producer `exists_finite_smooth_retained_family` is NOT used and no
new half-handle is reselected. -/
def stageFamily (D : FiniteStageGeometry R low mid deep hmd) :
    FiniteSmoothRetainedFamily R mid D.bottomTubes D.bottomCollars
      D.bottomHalfspaces D.topTubes D.topCollars D.topHalfspaces where
  Sb := fun x => D.bottom_geometry.G x
  St := fun x => D.top_geometry.G x
  pairwiseDisjoint := by
    intro s _ t _ hst
    rcases s with i | j <;> rcases t with i' | j'
    · exact D.bottom_geometry.images_disjoint (fun h => hst (by rw [h]))
    · exact bottom_top_images_disjoint R (D.bottom_geometry.G i).calibrated
        (D.top_geometry.G j').calibrated
    · exact (bottom_top_images_disjoint R (D.bottom_geometry.G i').calibrated
        (D.top_geometry.G j).calibrated).symm
    · exact D.top_geometry.images_disjoint (fun h => hst (by rw [h]))
  isClosed := D.Aplus_closed
  old_subset := D.middle_subset_Aplus
  bottom_trace := D.Aplus_bottom_trace
  top_trace := D.Aplus_top_trace
  bottom_retained := fun i q => (D.bottom_geometry.G i).retained q
  top_retained := fun j q => (D.top_geometry.G j).retained q
  bottom_whole_source := fun i q => (D.bottom_geometry.G i).whole_source q
  bottom_restriction := fun i q => (D.bottom_geometry.G i).restriction q
  top_whole_source := fun j q => (D.top_geometry.G j).whole_source q
  top_restriction := fun j q => (D.top_geometry.G j).restriction q
  bottom_base_original_range := fun i q =>
    (D.bottom_geometry.G i).calibrated.base_original_range q
  top_base_original_range := fun j q =>
    (D.top_geometry.G j).calibrated.base_original_range q

/-- Exact SAME-map identity at the bottom end: the finite family member is
literally the originally stored geometric `G`. -/
@[simp] theorem stageFamily_Sb (D : FiniteStageGeometry R low mid deep hmd)
    (x : D.BottomIndex) :
    (stageFamily D).Sb x = D.bottom_geometry.G x := rfl

/-- Exact SAME-map identity at the top end. -/
@[simp] theorem stageFamily_St (D : FiniteStageGeometry R low mid deep hmd)
    (x : D.TopIndex) :
    (stageFamily D).St x = D.top_geometry.G x := rfl

/-- The enlarged tail of the canonical family is the literal original `D.Aplus`
carrier.  This is a definitional equality of the SAME set, not an equality of
independently chosen witnesses. -/
theorem stageFamily_Aplus (D : FiniteStageGeometry R low mid deep hmd) :
    Aplus R mid (fun i : D.BottomIndex => ((stageFamily D).Sb i).calibrated)
        (fun j : D.TopIndex => ((stageFamily D).St j).calibrated) = D.Aplus := rfl

/-- The type of the canonical family's enlarged tail is the literal subtype of
the SAME original geometric `D.Aplus`. -/
theorem stageFamily_enlarged_eq (D : FiniteStageGeometry R low mid deep hmd) :
    Enlarged (stageFamily D) = (D.Aplus : Type) := rfl

end Poincare4D.OriginalFiniteProperCollapse
