import ActualNativeHalfhandlePhysicalFaces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFinitePhysicalHalfhandleFamily
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle
  ActualWholeRetainedHalfhandle ActualWholeHalfhandleNativeExtension
  ActualClosedTailCompactRegion ActualSmoothRetainedHalfhandle
  ActualNativeHalfhandlePhysicalFaces

/-- Exact pullback through the initial retained-packet restriction and the
actual selected further physical-extension restriction. All old axial and
three-dimensional normal labels are unchanged. -/
def clockPullback {r : ℝ} (σ : ℝ) (hσ : 0<σ) (hσ1 : σ<1) :
    WholeHalfHandleDomain r → WholeHalfHandleDomain r :=
  fun q => shrinkClock (1/2) (by norm_num) (by norm_num) (shrinkClock σ hσ hσ1 q)

@[simp] theorem clockPullback_first {r : ℝ} (σ : ℝ) (hσ : 0<σ) (hσ1 : σ<1)
    (q : WholeHalfHandleDomain r) : (clockPullback σ hσ hσ1 q).1=q.1 := rfl

theorem clockPullback_time {r : ℝ} (σ : ℝ) (hσ : 0<σ) (hσ1 : σ<1)
    (q : WholeHalfHandleDomain r) :
    ((clockPullback σ hσ hσ1 q).2:ℝ)=(σ/2)*(q.2:ℝ) := by
  change (1/2:ℝ)*(σ*(q.2:ℝ))=(σ/2)*(q.2:ℝ)
  ring

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

def retainedFromSmooth (S : BottomSmoothRetainedHalfhandle R m C H) :
    BottomWholeRetainedHalfhandle R m C H where
  original := S.calibrated
  scale := ⟨1/2,by constructor <;> norm_num⟩
  scale_pos := by norm_num
  scale_lt_one := by norm_num
  retained := by
    intro q
    rw [shrinkBottom_map]
    exact S.retained (shrinkClock (1/2) (by norm_num) (by norm_num) q)
end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

def retainedFromSmooth (S : TopSmoothRetainedHalfhandle R m C H) :
    TopWholeRetainedHalfhandle R m C H where
  original := S.calibrated
  scale := ⟨1/2,by constructor <;> norm_num⟩
  scale_pos := by norm_num
  scale_lt_one := by norm_num
  retained := by
    intro q
    rw [shrinkTop_map]
    exact S.retained (shrinkClock (1/2) (by norm_num) (by norm_num) q)
end Top

/-- Exposes the selected clock restriction hidden by the weaker old packing
interface. No new inverse construction is needed. -/
structure BottomPhysicalRefinement
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (S : BottomSmoothRetainedHalfhandle R m C H) where
  physical : BottomPhysicalSmoothRetainedHalfhandle R m C H
  scale : ℝ
  scale_pos : 0<scale
  scale_lt_one : scale<1
  calibrated_eq : physical.smooth.calibrated =
    shrinkBottom (shrinkBottom S.calibrated (1/2) (by norm_num) (by norm_num))
      scale scale_pos scale_lt_one

structure TopPhysicalRefinement
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (S : TopSmoothRetainedHalfhandle R m C H) where
  physical : TopPhysicalSmoothRetainedHalfhandle R m C H
  scale : ℝ
  scale_pos : 0<scale
  scale_lt_one : scale<1
  calibrated_eq : physical.smooth.calibrated =
    shrinkTop (shrinkTop S.calibrated (1/2) (by norm_num) (by norm_num))
      scale scale_pos scale_lt_one

namespace BottomPhysicalRefinement
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
  {S : BottomSmoothRetainedHalfhandle R m C H} (Q : BottomPhysicalRefinement S)

theorem base_eq : Q.physical.smooth.calibrated.base=S.calibrated.base := by
  rw [Q.calibrated_eq]
  rfl

theorem collar_heq : HEq Q.physical.smooth.calibrated.collar S.calibrated.collar := by
  rw [Q.calibrated_eq]
  exact HEq.rfl

theorem scalar_eq : Q.physical.smooth.calibrated.parameters.scalar=S.calibrated.parameters.scalar := by
  rw [Q.calibrated_eq]
  rfl

theorem map_heq : HEq Q.physical.smooth.calibrated.map
    (S.calibrated.map ∘ clockPullback Q.scale Q.scale_pos Q.scale_lt_one) := by
  rw [Q.calibrated_eq]
  exact HEq.rfl

/-- ENTIRE new whole image lies in the SAME corresponding old whole image. -/
theorem range_subset : range Q.physical.smooth.calibrated.map ⊆ range S.calibrated.map := by
  rw [Q.calibrated_eq]
  rintro x ⟨q,rfl⟩
  exact ⟨clockPullback Q.scale Q.scale_pos Q.scale_lt_one q,rfl⟩

theorem closed_embedding : IsClosedEmbedding Q.physical.smooth.calibrated.map :=
  Q.physical.smooth.calibrated.closed_embedding
end BottomPhysicalRefinement

namespace TopPhysicalRefinement
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
  {S : TopSmoothRetainedHalfhandle R m C H} (Q : TopPhysicalRefinement S)

theorem base_eq : Q.physical.smooth.calibrated.base=S.calibrated.base := by
  rw [Q.calibrated_eq]
  rfl

theorem collar_heq : HEq Q.physical.smooth.calibrated.collar S.calibrated.collar := by
  rw [Q.calibrated_eq]
  exact HEq.rfl

theorem scalar_eq : Q.physical.smooth.calibrated.parameters.scalar=S.calibrated.parameters.scalar := by
  rw [Q.calibrated_eq]
  rfl

theorem map_heq : HEq Q.physical.smooth.calibrated.map
    (S.calibrated.map ∘ clockPullback Q.scale Q.scale_pos Q.scale_lt_one) := by
  rw [Q.calibrated_eq]
  exact HEq.rfl

theorem range_subset : range Q.physical.smooth.calibrated.map ⊆ range S.calibrated.map := by
  rw [Q.calibrated_eq]
  rintro x ⟨q,rfl⟩
  exact ⟨clockPullback Q.scale Q.scale_pos Q.scale_lt_one q,rfl⟩

theorem closed_embedding : IsClosedEmbedding Q.physical.smooth.calibrated.map :=
  Q.physical.smooth.calibrated.closed_embedding
end TopPhysicalRefinement

/-- Same proved physical-extension producer, with its actual shrink identity
retained in the output rather than erased by existential packing. -/
theorem exists_bottom_refinement
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (S : BottomSmoothRetainedHalfhandle R m C H) : Nonempty (BottomPhysicalRefinement S) := by
  let B := Bottom.retainedFromSmooth S
  obtain ⟨σ,hσ,hσ1,Φ,hs,he,hclock,hN⟩ :=
    ActualNativeHalfhandlePhysicalFaces.Bottom.extension_after_shrink_with_clock B.calibrated
  let F := shrinkBottom B.calibrated σ hσ hσ1
  let S' : BottomSmoothRetainedHalfhandle R m C H := {
    calibrated := F
    chart := Φ
    whole_source := hs
    restriction := he
    retained := fun q => B.retained_iff_after_shrink σ hσ hσ1 q }
  exact ⟨⟨⟨S',hclock,hN⟩,σ,hσ,hσ1,rfl⟩⟩

theorem exists_top_refinement
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (S : TopSmoothRetainedHalfhandle R m C H) : Nonempty (TopPhysicalRefinement S) := by
  let B := Top.retainedFromSmooth S
  obtain ⟨σ,hσ,hσ1,Φ,hs,he,hclock,hN⟩ :=
    ActualNativeHalfhandlePhysicalFaces.Top.extension_after_shrink_with_clock B.calibrated
  let F := shrinkTop B.calibrated σ hσ hσ1
  let S' : TopSmoothRetainedHalfhandle R m C H := {
    calibrated := F
    chart := Φ
    whole_source := hs
    restriction := he
    retained := fun q => B.retained_iff_after_shrink σ hσ hσ1 q }
  exact ⟨⟨⟨S',hclock,hN⟩,σ,hσ,hσ1,rfl⟩⟩

end Poincare4D.ActualFinitePhysicalHalfhandleFamily
