import NativeFullCancelConstsTarget

/-! Shrink only the actual full cancellation constants' δ, retaining the
same original D/F/AxisData B, δ′, τ and all hdB/cone conclusions. This is the
final-width monotonicity step used by reference CancelGoodExists.exists_good. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.FullConstsDeltaShrink
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFullCancelConstsTargets CancelAxisTube
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {crit : Finset (CappedCylinder (U:Set P))}
  {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D}
  {p q : CappedCylinder (U:Set P)} {hp : p∈crit} {hq : q∈crit}
  {B : AxisData D F hp hq} {σ ε : ℝ}

/-- Actual full constants with any positive smaller δ. All other geometric
and quantitative data are unchanged; no successful new cone is an input. -/
def shrink (K : NativeFullCancelConsts B σ ε) (δnew : ℝ)
    (hδnew : 0<δnew) (hδnew_le : δnew≤K.δ) : NativeFullCancelConsts B σ ε := by
  have hδsq : δnew^2≤K.δ^2 := pow_le_pow_left₀ hδnew.le hδnew_le 2
  have hρA : 0<B.ρA := (D.chart p hp).hr₀.trans B.left
  have hρAsq : 0<B.ρA^2 := pow_pos hρA 2
  refine {
    δ := δnew
    δ' := K.δ'
    τ := K.τ
    hδ := hδnew
    hδ' := K.hδ'
    hτ := K.hτ
    hδδ' := (mul_le_mul_of_nonneg_left hδnew_le (by norm_num : (0:ℝ)≤2)).trans_lt K.hδδ'
    hδ'ε := K.hδ'ε
    hτ1 := K.hτ1
    hδsq := (mul_le_mul_of_nonneg_left hδsq (by norm_num : (0:ℝ)≤4)).trans_lt K.hδsq
    hdB := K.hdB
    hcone := ?_ }
  intro y hA hB hperp hax
  apply K.hcone y hA hB ?_ hax
  apply hperp.trans_le
  have hfrac : 2*δnew^2/B.ρA^2≤2*K.δ^2/B.ρA^2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδsq (by norm_num : (0:ℝ)≤2)) hρAsq.le
  have hsum : K.τ^2+2*δnew^2/B.ρA^2≤K.τ^2+2*K.δ^2/B.ρA^2 :=
    add_le_add (le_refl (K.τ^2)) hfrac
  exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)

@[simp] theorem shrink_delta (K : NativeFullCancelConsts B σ ε) (δnew : ℝ)
    (hδnew : 0<δnew) (hδnew_le : δnew≤K.δ) :
    (shrink K δnew hδnew hδnew_le).δ=δnew := rfl

@[simp] theorem shrink_deltaPrime (K : NativeFullCancelConsts B σ ε) (δnew : ℝ)
    (hδnew : 0<δnew) (hδnew_le : δnew≤K.δ) :
    (shrink K δnew hδnew hδnew_le).δ'=K.δ' := rfl

@[simp] theorem shrink_tau (K : NativeFullCancelConsts B σ ε) (δnew : ℝ)
    (hδnew : 0<δnew) (hδnew_le : δnew≤K.δ) :
    (shrink K δnew hδnew hδnew_le).τ=K.τ := rfl

/-- Raw exact consumer: a smaller δ produces the SAME-B full-constants
record with literally fixed δ′ and τ. -/
theorem exists_shrink (K : NativeFullCancelConsts B σ ε) (δnew : ℝ)
    (hδnew : 0<δnew) (hδnew_le : δnew≤K.δ) :
    ∃ Knew : NativeFullCancelConsts B σ ε,
      Knew.δ=δnew ∧ Knew.δ'=K.δ' ∧ Knew.τ=K.τ :=
  ⟨shrink K δnew hδnew hδnew_le,rfl,rfl,rfl⟩

end Poincare4D.NativeRelativeCriticalSwap.FullConstsDeltaShrink
