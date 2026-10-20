import ActualWholeCalibratedHalfhandleLaws
import CalibratedNativeChart
import GlobalNormalRetimingDiffeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeHalfhandleNativeExtension
open ActualWholeCalibratedHalfhandle ActualCompactEndCollar NativeSmoothEndCollar
  ProperCobordism OriginalCountableMorseDecomposition ManifoldArcRealization
  RegularEmbeddedArcTube ActualOriginalNeatTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart RetainedClosedComponents

/-- Restrict only the original inward clock, leaving the whole physical tube. -/
def shrinkClock {r : ℝ} (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) :
    WholeHalfHandleDomain r → WholeHalfHandleDomain r :=
  fun q => (q.1, compressedTime σ hσ hσ1 q.2)

theorem shrinkClock_closedEmbedding {r : ℝ} (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) :
    IsClosedEmbedding (shrinkClock (r := r) σ hσ hσ1) := by
  have hc : Continuous (shrinkClock (r := r) σ hσ hσ1) := by
    unfold shrinkClock compressedTime
    fun_prop
  apply hc.isClosedEmbedding
  intro q q' he
  have hb := congrArg (fun z : WholeHalfHandleDomain r => z.1) he
  change q.1 = q'.1 at hb
  have hs : σ * (q.2 : ℝ) = σ * (q'.2 : ℝ) :=
    congrArg (fun z : WholeHalfHandleDomain r => (z.2 : ℝ)) he
  exact Prod.ext hb (Subtype.ext (mul_left_cancel₀ hσ.ne' hs))

/-- A literal inward restriction of the existing whole parameter map. Every
old law is retained; no new scalar retiming, collar or normal label is chosen. -/
def shrinkParameters {h : ℝ → ℝ} {w d r : ℝ}
    (Q : WholeHalfHandleParameters h w d r) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) :
    WholeHalfHandleParameters h w d r := by
  have hwidth : Q.width * σ ≤ Q.width := mul_le_of_le_one_right Q.width_pos.le hσ1.le
  refine {
    width := Q.width * σ
    width_pos := mul_pos Q.width_pos hσ
    width_le_collar := hwidth.trans Q.width_le_collar
    width_small := hwidth.trans_lt Q.width_small
    control_width := Q.control_width
    control_width_pos := Q.control_width_pos
    width_le_control_half := hwidth.trans Q.width_le_control_half
    scalar := Q.scalar
    scalar_smooth := Q.scalar_smooth
    scalar_axis := Q.scalar_axis
    scalar_middle := Q.scalar_middle
    scalar_off := Q.scalar_off
    scalar_positive := Q.scalar_positive
    scalar_monotone := Q.scalar_monotone
    scalar_local := Q.scalar_local
    scalar_interval := Q.scalar_interval
    scalar_interior := Q.scalar_interior
    map := Q.map ∘ shrinkClock σ hσ hσ1
    closed_embedding := Q.closed_embedding.comp (shrinkClock_closedEmbedding σ hσ hσ1)
    scalar_formula := ?_
    normal := fun q => Q.normal (shrinkClock σ hσ hσ1 q)
    native_normal := ?_
    axis := ?_
    endpoint_height := ?_
    endpoint_window := ?_ }
  · intro q
    change ((Q.map (shrinkClock σ hσ hσ1 q)).1.1 : ℝ) = _
    rw [Q.scalar_formula]
    change Q.scalar ((q.1.1 : ℝ), Q.width * (σ * (q.2 : ℝ))) = _
    rw [mul_assoc]
  · intro q
    change ((Q.map (shrinkClock σ hσ hσ1 q)).2 : ℝ) = _
    rw [Q.native_normal]
    change (Q.width / w) * (σ * (q.2 : ℝ)) = (Q.width * σ / w) * (q.2 : ℝ)
    ring
  · intro z
    have hc0 : compressedTime σ hσ hσ1 0 = 0 := by
      apply Subtype.ext
      exact mul_zero _
    change Q.map (z, compressedTime σ hσ hσ1 0) = (z, 0)
    rw [hc0, Q.axis]
  · intro c hc s
    have hp := Q.endpoint_height c hc (compressedTime σ hσ hσ1 s)
    change h (Q.scalar (c, Q.width * (σ * (s : ℝ)))) + Q.width * (σ * (s : ℝ)) = h c at hp
    simpa only [mul_assoc] using hp
  · intro c hc s
    have hp := Q.endpoint_window c hc (compressedTime σ hσ hσ1 s)
    change |Q.scalar (c, Q.width * (σ * (s : ℝ))) - c| < d at hp
    simpa only [mul_assoc] using hp

@[simp] theorem shrinkParameters_width {h : ℝ → ℝ} {w d r : ℝ}
    (Q : WholeHalfHandleParameters h w d r) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) :
    (shrinkParameters Q σ hσ hσ1).width = Q.width * σ := rfl

@[simp] theorem shrinkParameters_scalar {h : ℝ → ℝ} {w d r : ℝ}
    (Q : WholeHalfHandleParameters h w d r) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) :
    (shrinkParameters Q σ hσ hσ1).scalar = Q.scalar := rfl

@[simp] theorem shrinkParameters_map {h : ℝ → ℝ} {w d r : ℝ}
    (Q : WholeHalfHandleParameters h w d r) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1)
    (z : WholeHalfHandleDomain r) :
    (shrinkParameters Q σ hσ hσ1).map z = Q.map (shrinkClock σ hσ hσ1 z) := rfl

@[simp] theorem shrinkClock_first {r : ℝ} (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1)
    (z : WholeHalfHandleDomain r) : (shrinkClock σ hσ hσ1 z).1 = z.1 := rfl

@[simp] theorem shrinkClock_time {r : ℝ} (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1)
    (z : WholeHalfHandleDomain r) : ((shrinkClock σ hσ hσ1 z).2 : ℝ) = σ * (z.2 : ℝ) := rfl

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- The same bottom packet after restricting its inward clock. -/
def shrinkBottom
    {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) :
    BottomWholeCalibratedHalfhandle R C H where
  base := F.base
  collar := F.collar
  parameters := shrinkParameters F.parameters σ hσ hσ1

/-- The same U-valued top packet after restricting its inward clock. -/
def shrinkTop
    {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) :
    TopWholeCalibratedHalfhandle R C H where
  base := F.base
  collar := F.collar
  parameters := shrinkParameters F.parameters σ hσ hσ1

theorem shrinkBottom_map
    {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.bottom_function a
      {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1)
    (z : WholeHalfHandleDomain F.base.radius) :
    (shrinkBottom F σ hσ hσ1).map z = F.map (shrinkClock σ hσ hσ1 z) := rfl

theorem shrinkTop_map
    {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
    {C : CollaredNeatTube T R.top_function a
      {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1)
    (z : WholeHalfHandleDomain F.base.radius) :
    (shrinkTop F σ hσ hσ1).map z = F.map (shrinkClock σ hσ hσ1 z) := rfl

end Poincare4D.ActualWholeHalfhandleNativeExtension
