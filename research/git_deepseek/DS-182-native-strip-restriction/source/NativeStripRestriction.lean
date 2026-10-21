import DS182RestrictionTarget

/-! DS-182: exact arbitrary finite-subset restriction of a native gradient-like
strip, with the SAME actual vector field and the SAME actual all-real-time flow.

The structural constructor is ported from the reference
`GradientLikeStrip.exists_restrict` (`Isolate.lean:1297--1353`), omitting the
unused `Boundaryless` section assumption.  The reference flow `F` is re-used
verbatim; `D'.V` is definitionally `D.V` because the strip is built with
`V := D.V`. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [T2Space P] in
/-- Exact producer: given the actual old strip `D` on `[a,b]`, the actual old
flow `F`, an arbitrary finite subset `crit' ⊆ crit`, and honest radii/window/
omitted-small-ball hypotheses, build the full new strip `D'` on `[a',b']` with
the reference chart recipe and re-use the very same flow function for
`F' : RelativeGradientFlow D'`. -/
theorem exists_native_restrict
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (crit' : Finset (CappedCylinder (U:Set P))) (hsub : ∀ r ∈ crit', r ∈ crit)
    (hother : ∀ r hr, r ∉ crit' → ∀ x ∈ (D.chart r hr).χ ''
      {z | morseNorm 5 z<(D.chart r hr).r₀}, g x ∉ Icc a' b')
    (Rn R'n rmn : ∀ r∈crit', ℝ)
    (hRn : ∀ r hr, 4*(D.chart r (hsub r hr)).r₀<Rn r hr ∧ Rn r hr≤(D.chart r (hsub r hr)).R)
    (hR'n : ∀ r hr, Rn r hr<R'n r hr ∧ R'n r hr≤(D.chart r (hsub r hr)).R')
    (hrmn : ∀ r hr, 2*(D.chart r (hsub r hr)).r₀<rmn r hr ∧ rmn r hr≤D.rm r (hsub r hr) ∧
      rmn r hr≤Rn r hr)
    (hinStrip : ∀ r hr, (D.chart r (hsub r hr)).χ '' Metric.ball 0 (R'n r hr)⊆g ⁻¹' Ioo a' b')
    (hnotcrit : ∀ x, g x∈Icc a' b' → x∉crit' → x∉crit) :
    ∃ (D' : GradientLikeStrip fiveModel g a' b' crit') (F' : RelativeGradientFlow D'),
      (∀ r hr, (D'.chart r hr).χ=(D.chart r (hsub r hr)).χ ∧
        (D'.chart r hr).k=(D.chart r (hsub r hr)).k ∧
        (D'.chart r hr).r₀=(D.chart r (hsub r hr)).r₀ ∧
        (D'.chart r hr).R=Rn r hr ∧ (D'.chart r hr).R'=R'n r hr) ∧
      (∀ r hr, D'.rm r hr=rmn r hr) ∧ (∀ x, D'.V x=D.V x) ∧
      (∀ x t, F'.flow t x=F.flow t x) := by
  let D' : GradientLikeStrip fiveModel g a' b' crit' :=
    { V := D.V
      smooth := D.smooth
      compact := D.compact
      rate := D.rate
      chart := fun r hr =>
        { k := (D.chart r (hsub r hr)).k
          hk := (D.chart r (hsub r hr)).hk
          hkidx := (D.chart r (hsub r hr)).hkidx
          χ := (D.chart r (hsub r hr)).χ
          R := Rn r hr
          R' := R'n r hr
          r₀ := (D.chart r (hsub r hr)).r₀
          hr₀ := (D.chart r (hsub r hr)).hr₀
          hr₀R := (hRn r hr).1
          hRR' := (hR'n r hr).1
          hχ0 := (D.chart r (hsub r hr)).hχ0
          hball := (Metric.ball_subset_ball (hR'n r hr).2).trans (D.chart r (hsub r hr)).hball
          hsrc := fun y hy => (D.chart r (hsub r hr)).hsrc y (hy.trans (hRn r hr).2)
          hnorm := fun y hy => (D.chart r (hsub r hr)).hnorm y (hy.trans (hRn r hr).2)
          hχ := (D.chart r (hsub r hr)).hχ.mono (Metric.ball_subset_ball (hR'n r hr).2)
          hχsymm := (D.chart r (hsub r hr)).hχsymm.mono
            (image_mono (Metric.ball_subset_ball (hR'n r hr).2)) }
      disjoint := fun r hr s hs hrs => by
        refine (D.disjoint r (hsub r hr) s (hsub s hs) hrs).mono ?_ ?_
        · exact image_mono (Metric.ball_subset_ball (hR'n r hr).2)
        · exact image_mono (Metric.ball_subset_ball (hR'n s hs).2)
      inStrip := fun r hr => hinStrip r hr
      unit := fun x hx hxB => by
        refine D.unit x ⟨ha.trans hx.1, hx.2.trans hb⟩ fun r hr hmem => ?_
        by_cases hr' : r ∈ crit'
        · exact hxB r hr' hmem
        · exact hother r hr hr' x hmem hx
      neg := fun x hx hxc =>
        D.neg x ⟨ha.trans hx.1, hx.2.trans hb⟩ (hnotcrit x hx hxc)
      rm := rmn
      hrm := fun r hr => ⟨(hrmn r hr).1, (hrmn r hr).2.2⟩
      model := fun r hr y hy =>
        D.model r (hsub r hr) y (hy.trans_le (hrmn r hr).2.1) }
  have hD'V : ∀ x, D'.V x = D.V x := fun x => rfl
  let F' : RelativeGradientFlow D' :=
    { flow := F.flow
      initial := F.initial
      integral := F.integral
      native_integral := F.native_integral
      add := F.add
      smooth := F.smooth
      native_smooth := F.native_smooth
      ends := F.ends
      support := F.support
      stationary := F.stationary }
  exact ⟨D', F', fun r hr => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr => rfl, hD'V,
    fun x t => rfl⟩

omit [T2Space P] in
/-- The exact snapshotted `nativeRestrictionTarget`, proved with the unchanged
public binders. -/
theorem nativeRestrictionTarget_proof :
    nativeRestrictionTarget (P := P) (U := U) (g := g) (a := a) (b := b) (crit := crit) := by
  intro D F a' b' ha hb crit' hsub hother Rn R'n rmn hRn hR'n hrmn hinStrip hnotcrit
  exact exists_native_restrict D F ha hb crit' hsub hother Rn R'n rmn hRn hR'n hrmn
    hinStrip hnotcrit

end Poincare4D.NativeRelativeCriticalSwap.NextIsolationTargets
