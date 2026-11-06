import NativeWhitneyArcSquareLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyArcSquare
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (JFour)
open ActualSmoothMorseNormalProducts (E2)
open RawIntervalCorner (curve_local_injective_velocity)

private abbrev W := E2 × E2
private abbrev IW := 𝓘(ℝ,W)
private abbrev IL := 𝓘(ℝ,ℝ)
private abbrev IP := 𝓘(ℝ,ℝ × ℝ)

/-- A native nonzero curve velocity remains nonzero in the actual open chart. -/
private theorem chart_curve_fderiv_ne_zero {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour IW X W ∞) (A : ℝ → X)
    (hA : ContMDiff IL JFour ∞ A) (hsrc : A 0 ∈ c.source)
    (hv : mfderiv IL JFour A 0 (1:ℝ) ≠ 0) :
    fderiv ℝ (fun t => c (A t)) 0 (1:ℝ) ≠ 0 := by
  have hc : MDifferentiableAt JFour IW c (A 0) := c.mdifferentiableAt (by simp) hsrc
  have hchain := mfderiv_comp 0 hc (hA.mdifferentiableAt (by simp))
  obtain ⟨D,hD⟩ :=
    DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph c (by simp) hsrc
  have hi : Injective (mfderiv JFour IW c (A 0)) := by
    rw [← hD]
    exact D.injective
  have hn : mfderiv IL IW (c ∘ A) 0 (1:ℝ) ≠ 0 := by
    rw [hchain]
    intro hz
    apply hv
    apply hi
    change mfderiv JFour IW c (A 0) (mfderiv IL JFour A 0 (1:ℝ)) = 0 at hz
    exact hz.trans (map_zero _).symm
  intro hz
  apply hn
  rw [mfderiv_eq_fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace, Function.comp_def, hz, map_zero]

/-- The mixed inverse-chart square is assembled on the original two curve
germs and reads both full source sheets by the actual coordinate axes. -/
theorem nativeWhitneyArcSquareTarget_holds : nativeWhitneyArcSquareTarget := by
  intro X _ _ _ _ S g R Γ Δ c r A B hΔ hΔ0 hA hB hAB hA0 hC0 hTarget hSheets hvA hvB α β H
  have hB0 : B 0 ∈ c.source := hAB ▸ hA0
  let U : Set ℝ := A ⁻¹' c.source ∩ (B ⁻¹' c.source ∩ Δ ⁻¹' ball (0 : ℂ) R)
  have hU : IsOpen U :=
    (c.open_source.preimage hA.continuous).inter
      ((c.open_source.preimage hB.continuous).inter (isOpen_ball.preimage hΔ))
  have hU0 : (0 : ℝ) ∈ U := ⟨hA0,hB0,hΔ0⟩
  have hAxes (t : ℝ) (ht : t ∈ U) : c (A t) = (0,α t) ∧ c (B t) = (β t,0) := by
    have hS : A t ∈ range S := ⟨Γ t,rfl⟩
    have hD : B t ∈ g '' closedBall (0 : ℂ) R := ⟨Δ t,ball_subset_closedBall ht.2.2,rfl⟩
    exact ⟨Prod.ext ((hSheets (A t) ht.1).1.mp hS) rfl,
      Prod.ext rfl ((hSheets (B t) ht.2.1).2.mp hD)⟩
  have hα0 : α 0 = 0 := by
    change (c (A 0)).2 = 0
    rw [hC0]
    rfl
  have hβ0 : β 0 = 0 := by
    change (c (B 0)).1 = 0
    rw [← hAB,hC0]
    rfl
  have hAc : ContDiffOn ℝ ∞ (fun t => c (A t)) U :=
    (c.contMDiffOn.comp hA.contMDiffOn (fun _ ht => ht.1)).contDiffOn
  have hBc : ContDiffOn ℝ ∞ (fun t => c (B t)) U :=
    (c.contMDiffOn.comp hB.contMDiffOn (fun _ ht => ht.2.1)).contDiffOn
  have hAa := hAc.contDiffAt (hU.mem_nhds hU0)
  have hBa := hBc.contDiffAt (hU.mem_nhds hU0)
  have hαv : fderiv ℝ α 0 (1:ℝ) ≠ 0 := by
    have heq : (fun t => c (A t)) =ᶠ[𝓝 (0:ℝ)] (fun t => ((0:E2),α t)) := by
      filter_upwards [hU.mem_nhds hU0] with t ht
      exact (hAxes t ht).1
    have hp := (hasFDerivAt_const (0:E2) (0:ℝ)).prodMk
      (hAa.snd.differentiableAt (by simp)).hasFDerivAt
    intro hz
    apply chart_curve_fderiv_ne_zero c A hA hA0 hvA
    rw [heq.fderiv_eq,hp.fderiv]
    change ((0:E2),fderiv ℝ α 0 (1:ℝ)) = (0,0)
    exact Prod.ext rfl hz
  have hβv : fderiv ℝ β 0 (1:ℝ) ≠ 0 := by
    have heq : (fun t => c (B t)) =ᶠ[𝓝 (0:ℝ)] (fun t => (β t,(0:E2))) := by
      filter_upwards [hU.mem_nhds hU0] with t ht
      exact (hAxes t ht).2
    have hp := (hBa.fst.differentiableAt (by simp)).hasFDerivAt.prodMk
      (hasFDerivAt_const (0:E2) (0:ℝ))
    intro hz
    apply chart_curve_fderiv_ne_zero c B hB hB0 hvB
    rw [heq.fderiv_eq,hp.fderiv]
    change (fderiv ℝ β 0 (1:ℝ),(0:E2)) = (0,0)
    exact Prod.ext hz rfl
  obtain ⟨Uα,hUα,hαinj,hαreg⟩ := curve_local_injective_velocity α hAa.snd hαv
  obtain ⟨Uβ,hUβ,hβinj,hβreg⟩ := curve_local_injective_velocity β hBa.fst hβv
  obtain ⟨ε,hε,hI⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hU0) (inter_mem hUα hUβ))
  let I := ball (0:ℝ) ε
  have hI0 : (0:ℝ) ∈ I := mem_ball_self hε
  have hIU : I ⊆ U := fun _ ht => (hI ht).1
  have hαSm : ContDiffOn ℝ ∞ α I := hAc.snd.mono hIU
  have hβSm : ContDiffOn ℝ ∞ β I := hBc.fst.mono hIU
  have hαInj : InjOn α I := hαinj.mono (fun _ ht => (hI ht).2.1)
  have hβInj : InjOn β I := hβinj.mono (fun _ ht => (hI ht).2.2)
  have hArcs (t : ℝ) (ht : t ∈ I) :
      A t ∈ c.source ∧ B t ∈ c.source ∧ Δ t ∈ ball (0:ℂ) R ∧
        c (A t) = (0,α t) ∧ c (B t) = (β t,0) :=
    ⟨(hIU ht).1,(hIU ht).2.1,(hIU ht).2.2,(hAxes t (hIU ht)).1,(hAxes t (hIU ht)).2⟩
  let M : ℝ × ℝ → W := fun z => (β z.2,α z.1)
  have hMtarget : MapsTo M (I ×ˢ I) c.target := by
    intro z hz
    have hAz := c.map_source (hArcs z.1 hz.1).1
    have hBz := c.map_source (hArcs z.2 hz.2).2.1
    rw [hTarget,(hArcs z.1 hz.1).2.2.2.1] at hAz
    rw [hTarget,(hArcs z.2 hz.2).2.2.2.2] at hBz
    rw [hTarget]
    exact ⟨hBz.1,hAz.2⟩
  have hMsm : ContDiffOn ℝ ∞ M (I ×ˢ I) :=
    (hβSm.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)).prodMk
      (hαSm.comp contDiff_fst.contDiffOn (fun _ hz => hz.1))
  have hHsm : ContMDiffOn IP JFour ∞ H (I ×ˢ I) :=
    c.symm.contMDiffOn.comp hMsm.contMDiffOn hMtarget
  have hHsrc (z : ℝ × ℝ) (hz : z ∈ I ×ˢ I) : H z ∈ c.source :=
    c.map_target (hMtarget hz)
  have hHread (z : ℝ × ℝ) (hz : z ∈ I ×ˢ I) : c (H z) = M z :=
    c.right_inv (hMtarget hz)
  have hHinj : InjOn H (I ×ˢ I) := by
    intro z hz w hw heq
    have hM : M z = M w :=
      (hHread z hz).symm.trans ((congrArg (fun x : X => c x) heq).trans (hHread w hw))
    have hαEq : α z.1 = α w.1 := by
      change (M z).2 = (M w).2
      exact congrArg (fun v : W => v.2) hM
    have hβEq : β z.2 = β w.2 := by
      change (M z).1 = (M w).1
      exact congrArg (fun v : W => v.1) hM
    exact Prod.ext (hαInj hz.1 hw.1 hαEq) (hβInj hz.2 hw.2 hβEq)
  have hHaxis (t : ℝ) (ht : t ∈ I) : H (t,0) = A t ∧ H (0,t) = B t := by
    constructor
    · calc
        H (t,0) = c.symm (0,α t) := by
          change c.symm (β 0,α t) = _
          rw [hβ0]
        _ = c.symm (c (A t)) :=
          congrArg (fun w : W => c.symm w) (hArcs t ht).2.2.2.1.symm
        _ = A t := c.left_inv (hArcs t ht).1
    · calc
        H (0,t) = c.symm (β t,0) := by
          change c.symm (β t,α 0) = _
          rw [hα0]
        _ = c.symm (c (B t)) :=
          congrArg (fun w : W => c.symm w) (hArcs t ht).2.2.2.2.symm
        _ = B t := c.left_inv (hArcs t ht).2.1
  refine ⟨ε,hε,hα0,hβ0,hαSm,hβSm,hαInj,hβInj,?_,hArcs,hHsm,hHinj,hHaxis,?_⟩
  · intro t ht
    exact ⟨hαreg t (hI ht).2.1,hβreg t (hI ht).2.2⟩
  · intro z hz
    refine ⟨hHsrc z hz,hHread z hz,?_,?_⟩
    · calc
        H z ∈ range S ↔ (c (H z)).1 = 0 := (hSheets (H z) (hHsrc z hz)).1
        _ ↔ β z.2 = 0 := by rw [hHread z hz]
        _ ↔ z.2 = 0 :=
          ⟨fun hzero => hβInj hz.2 hI0 (hzero.trans hβ0.symm),fun heq => heq.symm ▸ hβ0⟩
    · calc
        H z ∈ g '' closedBall (0:ℂ) R ↔ (c (H z)).2 = 0 :=
          (hSheets (H z) (hHsrc z hz)).2
        _ ↔ α z.1 = 0 := by rw [hHread z hz]
        _ ↔ z.1 = 0 :=
          ⟨fun hzero => hαInj hz.1 hI0 (hzero.trans hα0.symm),fun heq => heq.symm ▸ hα0⟩

end Poincare4D.ActualNativeWhitneyArcSquare
#print axioms Poincare4D.ActualNativeWhitneyArcSquare.nativeWhitneyArcSquareTarget_holds
