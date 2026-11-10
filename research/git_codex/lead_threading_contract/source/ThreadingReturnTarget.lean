import ThreadingChartTarget
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-! Actual-W specialization and the same CHOSEN local flow/handle return data.
No flow, framed tower, chart or return is constructed by this statement module. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.ThreadingContract
open ProperCobordism OriginalCountableMorseDecomposition FiniteBranchingPlumbingTower
open GlobalSelfPlumbing
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
abbrev RealW (U : Opens P) := CappedCylinder (U : Set P)

/-- A prescribed framed tower in a four-dimensional smooth level of the ACTUAL W.
The frame extends smoothly across its collar in the level, including the attaching
circle. Its identification with the sheets' Whitney framing is an H3 producer
obligation, named WhitneyAttachmentFromSheets in SPEC.md, not asserted here. -/
structure ActualFramedTower (R : OriginalRealization U) (S : Set (RealW U)) (Q : LevelTree) where
  charts : ChartedSpace (EuclideanHalfSpace 4) S
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ S
  inclusion_smooth : letI := charts; ContMDiff (𝓡∂ 4)
    NativeComparisonTransport.nativeModel ∞ (Subtype.val : S → RealW U)
  framed : FramedTower S Q
  frameExtension : OpenPartialHomeomorph (ℂ × ℂ) S
  frame_source : ∀ x : OpenCollar Q framed.cut,
    ((x.val.1 : ℂ), (x.val.2 : ℂ)) ∈ frameExtension.source
  frame_agree : ∀ x : OpenCollar Q framed.cut,
    frameExtension ((x.val.1 : ℂ), (x.val.2 : ℂ)) = framed.frame x
  frame_smooth : letI := charts; ContMDiffOn 𝓘(ℝ,ℂ × ℂ) (𝓡∂ 4) ∞
    frameExtension frameExtension.source
  frame_inverse_smooth : letI := charts; ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,ℂ × ℂ) ∞
    frameExtension.symm frameExtension.target

/-- One selected LOCAL flow of one selected actual vector field. No completeness
or boundaryless replacement is demanded. All operations are asserted only where
the domain says they are defined; no canonical field is inferred from R alone. -/
structure LocalMorseFlow (R : OriginalRealization U) where
  /-- The selected relative Morse height; its construction/comparison to R is an H2 input. -/
  height : RealW U → ℝ
  field : (w : RealW U) → TangentSpace NativeComparisonTransport.nativeModel w
  map : ℝ → RealW U → RealW U
  domain : Set (ℝ × RealW U)
  domain_open : IsOpen domain
  continuous : ContinuousOn (fun tw : ℝ × RealW U => map tw.1 tw.2) domain
  zero : ∀ w, (0,w) ∈ domain → map 0 w = w
  add : ∀ s t w, (t,w) ∈ domain → (s,map t w) ∈ domain → (s+t,w) ∈ domain →
    map (s+t) w = map s (map t w)
  integral : ∀ w, IsMIntegralCurveOn (I := NativeComparisonTransport.nativeModel)
    (fun t => map t w) field {t | (t,w) ∈ domain}

/-- A genuine flow-box tube in the SAME W, with a possibly signed, spatially
varying return time. Zero duration is permitted for towers that are not moved.
The derivative uses the SAME selected relative height Φ.height. It need not be
R.function: compact triads can modify/invert the original exhaustion. -/
structure SameTrackTube (R : OriginalRealization U) (Φ : LocalMorseFlow R)
    (S₀ S₁ : Set (RealW U)) (protectedSet : Set (RealW U)) where
  source : Set S₀
  source_open : IsOpen source
  target : Set S₁
  target_open : IsOpen target
  terminal : source ≃ₜ target
  duration : C(source,ℝ)
  box : OpenPartialHomeomorph (ℝ × source) (RealW U)
  box_start : ∀ x : source, box (0,x) = x.val.val
  segment_source : ∀ (t : unitInterval) (x : source), (t.val * duration x,x) ∈ box.source
  box_flow : ∀ s (x : source), (s,x) ∈ box.source →
    (s,x.val.val) ∈ Φ.domain ∧ box (s,x) = Φ.map s x.val.val
  box_end : ∀ x : source, box (duration x,x) = (terminal x).val.val
  height_smooth : ContMDiffOn NativeComparisonTransport.nativeModel 𝓘(ℝ,ℝ) ∞
    Φ.height box.target
  field_nonzero : ∀ s (x : source), (s,x) ∈ box.source → Φ.field (box (s,x)) ≠ 0
  nonsingular : ∀ s (x : source), (s,x) ∈ box.source →
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun r => Φ.height (Φ.map r x.val.val)) d s
  avoids : ∀ (t : unitInterval) (x : source), box (t.val * duration x,x) ∉ protectedSet

/-- The chosen source handle, chosen tube and chosen target framing remain
indices. H5 must consume THIS record, not reselect independent handle witnesses.
Only the compact handle must fit in the tube; its open extension need not do so. -/
structure ReturnedHandle {R : OriginalRealization U} {Φ : LocalMorseFlow R}
    {S₀ S₁ : Set (RealW U)} {Q : LevelTree}
    (F₀ : ActualFramedTower R S₀ Q) (F₁ : ActualFramedTower R S₁ Q)
    {ρ : ℝ} {hρ : 0 < ρ ∧ ρ < normalRadius}
    (C : ChosenHandle F₀.framed ρ hρ) {protectedSet : Set (RealW U)}
    (tube : SameTrackTube R Φ S₀ S₁ protectedSet) where
  contained : range C.compactChart ⊆ tube.source
  chart : C(CompactHandle Q ρ,S₁)
  embedding : IsClosedEmbedding chart
  transport_eq : ∀ z, chart z = (tube.terminal ⟨C.compactChart z, contained (mem_range_self z)⟩).val
  in_original_tower : range chart ⊆ range F₁.framed.tower.e
  exact_return_frame : ∀ z : CompactHandle Q ρ, ∀ hz : F₁.framed.cut < ‖(z.1 : ℂ)‖,
    chart z = F₁.framed.frame ⟨compactInOpen Q ρ hρ.2 z,hz⟩

/-- Explicit UNPROVED same-track return obligation for a chosen chart.
A future producer must construct the tube, its actual nonsingularity and returned
chart together; these are not hypotheses of a claimed existence theorem here. -/
def actualReturnObligation {R : OriginalRealization U} (Φ : LocalMorseFlow R)
    {S₀ S₁ : Set (RealW U)} {Q : LevelTree}
    (F₀ : ActualFramedTower R S₀ Q) (F₁ : ActualFramedTower R S₁ Q)
    {ρ : ℝ} {hρ : 0 < ρ ∧ ρ < normalRadius}
    (C : ChosenHandle F₀.framed ρ hρ) (protectedSet : Set (RealW U)) : Prop :=
  ∃ tube : SameTrackTube R Φ S₀ S₁ protectedSet, Nonempty (ReturnedHandle F₀ F₁ C tube)

end Poincare4D.ThreadingContract
