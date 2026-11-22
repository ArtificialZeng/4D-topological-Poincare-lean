import A9XOrientedAtlas6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

private theorem orientedInteriorChart_read {Q : LevelTree} (S : SmoothStage Q 2)
    (hN : Nonempty (stageInteriorInHandle Q)) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) (h : x.val ∈ stageInteriorInHandle Q) :
    let L := (fourEuclideanEquiv.trans (parityCorrection (ballChartParity S hN x.val h))).trans
      fourEuclideanEquiv.symm
    (orientedInteriorChart S hN x.val : Handle Q → FourSpace) =
      L ∘ adjustedRootChart S (fun _ => false) x hx := by
  let B := interiorBallChart S x.val h
  let E := adjustedRootChart S (fun _ => false) x hx
  let L := (fourEuclideanEquiv.trans (parityCorrection (ballChartParity S hN x.val h))).trans
    fourEuclideanEquiv.symm
  have hB : (B : Handle Q → FourSpace) = E := by
    calc
      (B : Handle Q → FourSpace) = interiorHandleChart S (fun _ => false) x.val :=
        interiorBallChart_coe S x.val h
      _ = E := congrArg (fun c : OpenPartialHomeomorph (Handle Q) FourSpace =>
        (c : Handle Q → FourSpace)) (interiorHandleChart_at_stage S (fun _ => false) x hx)
  have hR := orientedInteriorChart_active S hN x.val h
  change (orientedInteriorChart S hN x.val : Handle Q → FourSpace) = L ∘ E
  rw [hR]
  change (L ∘ B) = L ∘ E
  exact congrArg (fun g : Handle Q → FourSpace => L ∘ g) hB

theorem orientedStageInteriorAtlas_compatible {Q : LevelTree} (S : SmoothStage Q 2)
    (hN : Nonempty (stageInteriorInHandle Q)) :
    RootChartsCompatible S (orientedStageInteriorAtlas S hN) := by
  letI := S.charts
  letI := S.manifold
  intro x hx
  obtain ⟨z,hz,he⟩ := hx
  have hz' : z = x := Subtype.ext he
  subst z
  let h : x.val ∈ stageInteriorInHandle Q := ⟨x,hz,rfl⟩
  let E := adjustedRootChart S (fun _ => false) x hz
  let f := fun w : Stage Q 2 => E w.val
  let L := (fourEuclideanEquiv.trans (parityCorrection (ballChartParity S hN x.val h))).trans
    fourEuclideanEquiv.symm
  let F := fun w : Stage Q 2 => orientedInteriorChart S hN x.val w.val
  have hF : F = L ∘ f := by
    have hr : (orientedInteriorChart S hN x.val : Handle Q → FourSpace) = L ∘ E :=
      orientedInteriorChart_read S hN x hz h
    exact congrArg (fun c : Handle Q → FourSpace => fun w : Stage Q 2 => c w.val) hr
  have hf₀ : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ f x ∧
      Function.Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ,FourSpace) f x) :=
    extended_chart_stage_compatible (adjustedStageDiffeo S (fun _ => false) x)
      (adjustedStageTargetWitness S (fun _ => false) x hz) x (adjustedStageChart_mem S (fun _ => false) x hz)
  obtain ⟨hf,hD⟩ := hf₀
  have hl : ContMDiffAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ (L : FourSpace → FourSpace) (f x) :=
    contMDiffAt_iff_contDiffAt.mpr L.toContinuousLinearMap.contDiff.contDiffAt
  change ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,FourSpace) ∞ F x ∧
    Function.Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ,FourSpace) F x)
  rw [hF]
  refine ⟨hl.comp x hf,?_⟩
  rw [mfderiv_comp x (hl.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  change Function.Bijective ((fderiv ℝ (L.toContinuousLinearMap : FourSpace → FourSpace) (f x)).comp _)
  rw [L.toContinuousLinearMap.hasFDerivAt.fderiv]
  exact L.bijective.comp hD

end Poincare4D.A9X
