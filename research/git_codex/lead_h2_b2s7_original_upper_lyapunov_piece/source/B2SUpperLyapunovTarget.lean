import B2SCentralLyapunov

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X}

variable (B) (A : OriginalCommonBlendCutoffs B)

def upperNativeEndHeight : ℝ :=
  S.f (X.gamma (B.upper.δ / 2 + B.upper.τ))

/-- The literal q profile and the protected carrier room, with either
the original regular tube or the original q-core read admitted. -/
def upperLyapunovRoom : Set (W U) :=
  (originalCancellationRoom D ∩ S.f ⁻¹' Ioo C.a C.b) ∩
    (S.f ⁻¹' Ioi A.hi ∩ (qProfileDomain B.upper ∩
      (B.domain ∪ (upperNativeCore C ∩ S.f ⁻¹' Ioi (upperNativeEndHeight B)))))

/-- The compact section at the original upper cut is transported from
the smaller lower section by the same complete original flow. -/
def upperEndSection (V : Set (W U)) : Set (W U) :=
  commonRegularMove C B.cp B.cq '' (closure V ∩ S.f ⁻¹' {B.cp})

def upperEndSweep (l r : ℝ) (V : Set (W U)) : Set (W U) :=
  (fun z : ℝ × W U => commonRegularMove C B.cq z.1 z.2) ''
    (Icc l r ×ˢ upperEndSection B V)

structure OriginalUpperLyapunovPiece {A : OriginalCommonBlendCutoffs B}
    {R : OriginalCommonCalibratedPatch A} (L : OriginalCentralLyapunovPatch R) where
  lower : ℝ
  start : ℝ
  upper : ℝ
  order : A.hi < lower ∧ lower < start ∧ start < L.r ∧ start < upper ∧ upper < B.cq
  V : Set (W U)
  open_V : IsOpen V
  anchor_mem : X.gamma B.lower.sectionData.τ ∈ V
  compact_V : IsCompact (closure V)
  section_in : closure V ⊆ B.V
  sweep_good : upperEndSweep B lower upper V ⊆ upperLyapunovRoom B A ∩
    {x | qProfileCutoff B.upper < B.qAxial x}
  cap : Set (W U)
  cap_open : IsOpen cap
  cap_compact : IsCompact (closure cap)
  cap_good : closure cap ⊆ upperLyapunovRoom B A ∩ upperNativeCore C ∩
    S.f ⁻¹' Ioi (upperNativeEndHeight B)
  cap_cover : closure (range X.gamma) ∩ S.f ⁻¹' Ici B.cq ⊆ cap
  joins : ∃ s ∈ Ioo start upper,
    commonCenter B s ∈ cap ∩ interior (upperEndSweep B lower upper V)
  cover : closure (range X.gamma) ∩ S.f ⁻¹' Ici start ⊆
    interior (upperEndSweep B lower upper V ∪ closure cap)

end Poincare4D.B2S
