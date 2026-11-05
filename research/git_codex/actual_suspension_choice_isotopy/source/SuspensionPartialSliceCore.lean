import SuspensionPartialSliceTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSuspensionChoiceIsotopy

open DifferentialGeometry.Analysis.ODE
open ProperCobordism NativeComparisonTransport NativeJointSuspension NativeSuspensionFlow
open ActualSuspensionZeroFinish
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {H : CappedCylinder (U : Set P) × ℝ → ℝ} {ε : ℝ}

def sliceForward (S : GeneralComparisonSuspension U H ε) (s : unitInterval)
    (x : CappedCylinder (U : Set P)) : CappedCylinder (U : Set P) :=
  (S.dynamics.flow (x,(s:ℝ)) (1-(s:ℝ))).1

def sliceBackward (S : GeneralComparisonSuspension U H ε) (s : unitInterval)
    (y : CappedCylinder (U : Set P)) : CappedCylinder (U : Set P) :=
  (S.dynamics.flow (y,1) ((s:ℝ)-1)).1

theorem sliceForward_continuous (S : GeneralComparisonSuspension U H ε) :
    Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) =>
      sliceForward S sx.1 sx.2) := by
  have hs : Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => (sx.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (S.dynamics.continuous.comp
    ((continuous_const.sub hs).prodMk (continuous_snd.prodMk hs))).fst

theorem sliceBackward_continuous (S : GeneralComparisonSuspension U H ε) :
    Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) =>
      sliceBackward S sx.1 sx.2) := by
  have hs : Continuous (fun sx : unitInterval×CappedCylinder (U : Set P) => (sx.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (S.dynamics.continuous.comp
    ((hs.sub continuous_const).prodMk (continuous_snd.prodMk continuous_const))).fst

/-- The actual remaining-time flow is inverted spatially. Active points
use their derived time one; off-active points use spatial stationarity. -/
theorem sliceBackward_forward (S : GeneralComparisonSuspension U H ε)
    (s : unitInterval) (x : CappedCylinder (U : Set P)) :
    sliceBackward S s (sliceForward S s x)=x := by
  let F := S.dynamics
  by_cases hx : x∈S.active
  · have ht := time_from_active S x (s:ℝ) s.property hx
      (⟨sub_nonneg.mpr s.property.2,le_rfl⟩ : 1-(s:ℝ)∈Icc (0:ℝ) (1-(s:ℝ)))
    have he : (sliceForward S s x,1)=F.flow (x,(s:ℝ)) (1-(s:ℝ)) := by
      refine Prod.ext rfl ?_
      change 1=(S.dynamics.flow (x,(s:ℝ)) (1-(s:ℝ))).2
      linarith
    change (F.flow (sliceForward S s x,1) ((s:ℝ)-1)).1=x
    rw [he,←F.add,show (s:ℝ)-1+(1-(s:ℝ))=0 by ring,F.initial]
  · have hf : sliceForward S s x=x := F.spatial_stationary_outside x hx (s:ℝ) (1-(s:ℝ))
    rw [hf]
    exact F.spatial_stationary_outside x hx 1 ((s:ℝ)-1)

/-- The independently derived backward time supplies the other inverse,
without assuming an endpoint inverse or trapped/unit-speed trajectory. -/
theorem sliceForward_backward (S : GeneralComparisonSuspension U H ε)
    (s : unitInterval) (x : CappedCylinder (U : Set P)) :
    sliceForward S s (sliceBackward S s x)=x := by
  let F := S.dynamics
  by_cases hx : x∈S.active
  · have ht := F.time_backward x hx
      (⟨by linarith [s.property.1],by linarith [s.property.2]⟩ : (s:ℝ)-1∈Icc (-1:ℝ) 0)
    have he : (sliceBackward S s x,(s:ℝ))=F.flow (x,1) ((s:ℝ)-1) := by
      refine Prod.ext rfl ?_
      change (s:ℝ)=(F.flow (x,1) ((s:ℝ)-1)).2
      linarith
    change (F.flow (sliceBackward S s x,(s:ℝ)) (1-(s:ℝ))).1=x
    rw [he,←F.add,show 1-(s:ℝ)+((s:ℝ)-1)=0 by ring,F.initial]
  · have hb : sliceBackward S s x=x := F.spatial_stationary_outside x hx 1 ((s:ℝ)-1)
    rw [hb]
    exact F.spatial_stationary_outside x hx (s:ℝ) (1-(s:ℝ))

/-- Genuine spatial homeomorphism for each remaining-parameter slice. -/
def actualPartialSlice (S : GeneralComparisonSuspension U H ε) (s : unitInterval) :
    CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P) where
  toFun := sliceForward S s
  invFun := sliceBackward S s
  left_inv := sliceBackward_forward S s
  right_inv := sliceForward_backward S s
  continuous_toFun := (sliceForward_continuous S).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (sliceBackward_continuous S).comp (continuous_const.prodMk continuous_id)

theorem actualPartialSlice_zero (S : GeneralComparisonSuspension U H ε) :
    actualPartialSlice S 0=S.endpointHomeomorph := by
  apply Homeomorph.ext
  intro x
  change (S.dynamics.flow (x,(0:ℝ)) (1-(0:ℝ))).1=S.endpointHomeomorph x
  rw [sub_zero]
  rfl

theorem actualPartialSlice_one (S : GeneralComparisonSuspension U H ε) :
    actualPartialSlice S 1=Homeomorph.refl (CappedCylinder (U : Set P)) := by
  apply Homeomorph.ext
  intro x
  change (S.dynamics.flow (x,(1:ℝ)) (1-(1:ℝ))).1=x
  rw [sub_self,S.dynamics.initial]

/-- Backward propagation of a genuine final zero uses the scalar band
barrier on the real interval [s-1,0], including s=1. -/
theorem sliceBackward_zero (S : GeneralComparisonSuspension U H ε)
    (s : unitInterval) (y : CappedCylinder (U : Set P)) (hz : H (y,1)=0) :
    H (sliceBackward S s y,(s:ℝ))=0 := by
  let F := S.dynamics
  have hL : 0<2*ε := mul_pos (by norm_num) S.positive
  have hd (u : ℝ) := hasDerivAt_df_comp_integralCurve H S.H_smooth S.Z
    (F.solves (y,1)) u
  have hder : ∀u∈Icc ((s:ℝ)-1) 0, |H (F.flow (y,1) u)|≤2*ε →
      deriv (fun v => H (F.flow (y,1) v)) u=0 := by
    intro u hu hb
    change deriv (H ∘ F.flow (y,1)) u=0
    rw [(hd u).deriv]
    exact S.level_rate_zero _ hb
      (F.time_backward_bounds y ⟨by linarith [s.property.1,hu.1],hu.2⟩)
  have hzero : H (F.flow (y,1) 0)=0 := by rw [F.initial]; exact hz
  have hz' := scalar_zero_of_band_derivative (fun u => (hd u).differentiableAt) hL hder
    (⟨by linarith [s.property.2],le_rfl⟩ : (0:ℝ)∈Icc ((s:ℝ)-1) 0)
    hzero ((s:ℝ)-1) ⟨le_rfl,by linarith [s.property.2]⟩
  have hy : y∈S.active := active_of_zero S y 1 (by norm_num) hz
  have ht := F.time_backward y hy
    (⟨by linarith [s.property.1],by linarith [s.property.2]⟩ : (s:ℝ)-1∈Icc (-1:ℝ) 0)
  have he : F.flow (y,1) ((s:ℝ)-1)=(sliceBackward S s y,(s:ℝ)) := by
    refine Prod.ext rfl ?_
    linarith
  exact (congrArg H he).symm.trans hz'

theorem sliceForward_zero (S : GeneralComparisonSuspension U H ε)
    (s : unitInterval) (x : CappedCylinder (U : Set P)) (hz : H (x,(s:ℝ))=0) :
    H (sliceForward S s x,1)=0 := by
  obtain ⟨ht,hzero⟩ := zero_from S x (s:ℝ) s.property hz
    (⟨sub_nonneg.mpr s.property.2,le_rfl⟩ : 1-(s:ℝ)∈Icc (0:ℝ) (1-(s:ℝ)))
  have he : S.dynamics.flow (x,(s:ℝ)) (1-(s:ℝ))=(sliceForward S s x,1) := by
    refine Prod.ext rfl ?_
    linarith
  exact (congrArg H he).symm.trans hzero

theorem actualPartialSlice_zero_iff (S : GeneralComparisonSuspension U H ε)
    (s : unitInterval) (x : CappedCylinder (U : Set P)) :
    H (actualPartialSlice S s x,1)=0 ↔ H (x,(s:ℝ))=0 := by
  constructor
  · intro hz
    have hh := sliceBackward_zero S s (sliceForward S s x) hz
    rwa [sliceBackward_forward] at hh
  · exact sliceForward_zero S s x

theorem partialSliceProperty_holds (S : GeneralComparisonSuspension U H ε) :
    partialSliceProperty S (actualPartialSlice S) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,sliceForward_continuous S,
    sliceBackward_continuous S,actualPartialSlice_zero S,actualPartialSlice_one S,?_,?_,?_,
    actualPartialSlice_zero_iff S⟩
  · intro s x
    exact S.dynamics.ends (x,(s:ℝ)) (1-(s:ℝ))
  · intro s x
    exact S.dynamics.ends (x,1) ((s:ℝ)-1)
  · intro s x hx
    exact ⟨S.dynamics.spatial_stationary_outside x hx (s:ℝ) (1-(s:ℝ)),
      S.dynamics.spatial_stationary_outside x hx 1 ((s:ℝ)-1)⟩

theorem actual_partial_slice : partialSliceTarget := by
  intro P _ _ _ _ U H ε S
  exact ⟨actualPartialSlice S,partialSliceProperty_holds S⟩

#print axioms actual_partial_slice
end Poincare4D.ActualSuspensionChoiceIsotopy
