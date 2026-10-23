import ClearingPushforwardCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualInteriorClearingPushforward
open ManifoldArcRealization.FiniteFamilyDiskClearing

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' X Y : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  [ChartedSpace H X] [ChartedSpace H' Y]
  {J : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ E' H'}
  {HN N : Type*} [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
  [CompactSpace N] {I : ModelWithCorners ℝ ℂ HN}

theorem regularStepPushforwardTarget_holds :
    regularStepPushforwardTarget (I:=I) (J:=J) (K:=K) (X:=X) (Y:=Y) (N:=N) := by
  intro e _hinj he P fI gI h
  exact regularStep_postcompose ⟨e, he.contMDiff.continuous⟩ he h

theorem clearingConclusionsPushforwardTarget_holds {ι : Type*} [Fintype ι] :
    clearingConclusionsPushforwardTarget (I:=I) (J:=J) (K:=K) (X:=X) (Y:=Y) (N:=N) (ι:=ι) := by
  intro e hinj he P fI gI δI δ hδ hclear hH hfix hagree hstep
  exact ⟨disk_interior_disjoint_postcompose e hinj hδ hclear,
    homotopyRel_postcompose ⟨e, he.contMDiff.continuous⟩ hH,
    protected_points_postcompose e hfix,
    boundaryAgreement_postcompose e hinj hδ hagree,
    regularStep_postcompose ⟨e, he.contMDiff.continuous⟩ he hstep⟩

/-- The actual original continuous map can be named directly in the result. -/
theorem original_clearing_pushforward {ι : Type*} [Fintype ι]
    (e : Y → X) (hinj : Injective e) (he : IsLocalDiffeomorph K J ∞ e)
    (P : Set N) (fI gI : C(N,Y)) (f : C(N,X)) (hf : ∀ x, e (fI x) = f x)
    (δI : ι → ℂ → Y) (δ : ι → ℂ → X)
    (hδ : ∀ i z, z ∈ closedBall (0:ℂ) 1 → e (δI i z) = δ i z)
    (hclear : ∀ i, Disjoint (range gI) (δI i '' ball (0:ℂ) 1))
    (hH : Nonempty (fI.HomotopyRel gI P)) (hfix : ∀ x ∈ P, gI x = fI x)
    (hagree : BoundaryAgreement fI gI δI) (hstep : RegularStep (I:=I) (J:=K) P fI gI) :
    ∃ g : C(N,X), (∀ x, g x = e (gI x)) ∧
      (∀ i, Disjoint (range g) (δ i '' ball (0:ℂ) 1)) ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x ∈ P, g x = f x) ∧
      BoundaryAgreement f g δ ∧ RegularStep (I:=I) (J:=J) P f g := by
  let eC : C(Y,X) := ⟨e, he.contMDiff.continuous⟩
  have hfe : eC.comp fI = f := ContinuousMap.ext hf
  have hout := clearingConclusionsPushforwardTarget_holds (I:=I) (J:=J) (K:=K)
    e hinj he P fI gI δI δ hδ hclear hH hfix hagree hstep
  change (∀ i, Disjoint (range (eC.comp gI)) (δ i '' ball (0:ℂ) 1)) ∧
    Nonempty ((eC.comp fI).HomotopyRel (eC.comp gI) P) ∧
    (∀ x ∈ P, (eC.comp gI) x = (eC.comp fI) x) ∧
    BoundaryAgreement (eC.comp fI) (eC.comp gI) δ ∧
    RegularStep (I:=I) (J:=J) P (eC.comp fI) (eC.comp gI) at hout
  rw [hfe] at hout
  exact ⟨eC.comp gI, fun _ => rfl, hout⟩

end Poincare4D.ActualInteriorClearingPushforward
