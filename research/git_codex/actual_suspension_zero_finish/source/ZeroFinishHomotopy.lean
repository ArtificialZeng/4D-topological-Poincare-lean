import ZeroFinishCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSuspensionZeroFinish

open ProperCobordism NativeComparisonTransport NativeJointSuspension
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {H : CappedCylinder (U : Set P) × ℝ → ℝ} {ε : ℝ}

/-- Genuine final-zero-level homotopy. Its moving initial point and moving
remaining time are passed to the SAME existing joint continuous flow. -/
theorem axisFinishHomotopyProperty_holds (S : GeneralComparisonSuspension U H ε)
    {X : Type} [TopologicalSpace X]
    (γ : C(unitInterval × X,CappedCylinder (U : Set P)))
    (hγ : ∀s x, H (γ (s,x),(s : ℝ))=0) : axisFinishHomotopyProperty S γ := by
  let F := S.dynamics
  have hc : Continuous (fun q : unitInterval × X => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  let Φ : C(unitInterval × X,CappedCylinder (U : Set P)) :=
    ⟨fun q => (F.flow (γ q,(q.1 : ℝ)) (1-(q.1 : ℝ))).1,
      (F.continuous.comp
        ((continuous_const.sub hc).prodMk (γ.continuous.prodMk hc))).fst⟩
  have hz (q : unitInterval × X) : H (Φ q,1)=0 := by
    have ht : 1-(q.1 : ℝ) ∈ Icc (0 : ℝ) (1-(q.1 : ℝ)) :=
      ⟨sub_nonneg.mpr q.1.property.2,le_rfl⟩
    obtain ⟨htime,hzero⟩ := zero_from S (γ q) (q.1 : ℝ) q.1.property
      (hγ q.1 q.2) ht
    have htime₁ : (F.flow (γ q,(q.1 : ℝ)) (1-(q.1 : ℝ))).2=1 := by
      change (S.dynamics.flow (γ q,(q.1 : ℝ)) (1-(q.1 : ℝ))).2=1
      linarith
    have he : F.flow (γ q,(q.1 : ℝ)) (1-(q.1 : ℝ))=(Φ q,1) :=
      Prod.ext rfl htime₁
    exact (congrArg H he).symm.trans hzero
  let Z : C(unitInterval × X,{y : CappedCylinder (U : Set P) | H (y,1)=0}) :=
    ⟨fun q => ⟨Φ q,hz q⟩, Φ.continuous.subtype_mk hz⟩
  let f₀ : C(X,{y : CappedCylinder (U : Set P) | H (y,1)=0}) :=
    Z.comp ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  let f₁ : C(X,{y : CappedCylinder (U : Set P) | H (y,1)=0}) :=
    Z.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  let K : f₀.Homotopy f₁ :=
    { toContinuousMap := Z
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  refine ⟨f₀,f₁,?_,?_,K,?_⟩
  · intro x
    change (F.flow (γ (0,x),(0 : ℝ)) (1-(0 : ℝ))).1=
      S.endpointHomeomorph (γ (0,x))
    rw [sub_zero]
    rfl
  · intro x
    change (F.flow (γ (1,x),(1 : ℝ)) (1-(1 : ℝ))).1=γ (1,x)
    rw [sub_self,F.initial]
  · intro s x
    rfl

theorem actual_axis_finish_homotopy : axisFinishHomotopyTarget := by
  intro P _ _ _ _ U H ε S X _ γ hγ
  exact axisFinishHomotopyProperty_holds S γ hγ

#print axioms axisFinishHomotopyProperty_holds
#print axioms actual_axis_finish_homotopy

end Poincare4D.ActualSuspensionZeroFinish
