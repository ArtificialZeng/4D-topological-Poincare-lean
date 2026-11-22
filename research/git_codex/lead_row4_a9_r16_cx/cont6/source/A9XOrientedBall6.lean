import A9XChartParity6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Topology
open scoped ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)
open DifferentialGeometry.LocalDegree

variable {Q : LevelTree}

abbrev ballEChart (S : SmoothStage Q 2) (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :=
  postLinearChart (interiorBallChart S x hx) fourEuclideanEquiv

abbrev interiorEReference (S : SmoothStage Q 2) (hN : Nonempty (stageInteriorInHandle Q)) :=
  postLinearChart (stageInteriorReference S hN) fourEuclideanEquiv

theorem interiorEReference_source (S : SmoothStage Q 2) (hN : Nonempty (stageInteriorInHandle Q)) :
    (interiorEReference S hN).source = stageInteriorInHandle Q := by
  rw [postLinearChart_source,stageInteriorReference_source]

theorem ballEChart_source_subset (S : SmoothStage Q 2) (x : Handle Q)
    (hx : x ∈ stageInteriorInHandle Q) :
    (ballEChart S x hx).source ⊆ stageInteriorInHandle Q := by
  rw [postLinearChart_source]
  exact (interiorBallChart_source_subset S x hx).trans (interiorHandleChart_source_subset S _ x)

theorem ballEChart_mem (S : SmoothStage Q 2) (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    x ∈ (ballEChart S x hx).source := by
  rw [postLinearChart_source]
  exact interiorBallChart_mem S x hx

theorem ballEChart_in_reference (S : SmoothStage Q 2) (hN : Nonempty (stageInteriorInHandle Q))
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    (ballEChart S x hx).source ⊆ (interiorEReference S hN).source := by
  rw [interiorEReference_source]
  exact ballEChart_source_subset S x hx

def ballChartParity (S : SmoothStage Q 2) (hN : Nonempty (stageInteriorInHandle Q))
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) : ZMod 2 :=
  chartOrientationParity (interiorEReference S hN) (ballEChart S x hx) x
    (ballEChart_in_reference S hN x hx (ballEChart_mem S x hx)) (ballEChart_mem S x hx)

theorem ballChartParity_constant (S : SmoothStage Q 2) (hN : Nonempty (stageInteriorInHandle Q))
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) (z : Handle Q)
    (hz : z ∈ (ballEChart S x hx).source) :
    chartOrientationParity (interiorEReference S hN) (ballEChart S x hx) z
      (ballEChart_in_reference S hN x hx hz) hz = ballChartParity S hN x hx := by
  have hC : IsPreconnected (ballEChart S x hx).source := by
    rw [postLinearChart_source]
    exact interiorBallChart_preconnected S x hx
  exact chartOrientationParity_eq_of_isPreconnected _ _ hC
    (ballEChart_in_reference S hN x hx) subset_rfl hz (ballEChart_mem S x hx)

def parityCorrection (p : ZMod 2) : E4 ≃L[ℝ] E4 :=
  if p = 0 then ContinuousLinearEquiv.refl ℝ E4 else euclideanReflect

def orientedBallEChart (S : SmoothStage Q 2) (hN : Nonempty (stageInteriorInHandle Q))
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) : OpenPartialHomeomorph (Handle Q) E4 :=
  postLinearChart (ballEChart S x hx) (parityCorrection (ballChartParity S hN x hx))

@[simp] theorem orientedBallEChart_source (S : SmoothStage Q 2)
    (hN : Nonempty (stageInteriorInHandle Q)) (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    (orientedBallEChart S hN x hx).source = (ballEChart S x hx).source :=
  postLinearChart_source _ _

theorem orientedBallEChart_in_reference (S : SmoothStage Q 2)
    (hN : Nonempty (stageInteriorInHandle Q)) (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) :
    (orientedBallEChart S hN x hx).source ⊆ (interiorEReference S hN).source := by
  rw [orientedBallEChart_source]
  exact ballEChart_in_reference S hN x hx

theorem orientedBallEChart_parity (S : SmoothStage Q 2) (hN : Nonempty (stageInteriorInHandle Q))
    (x : Handle Q) (hx : x ∈ stageInteriorInHandle Q) (z : Handle Q)
    (hz : z ∈ (orientedBallEChart S hN x hx).source) :
    chartOrientationParity (interiorEReference S hN) (orientedBallEChart S hN x hx) z
      (orientedBallEChart_in_reference S hN x hx hz) hz = 0 := by
  let X := ballEChart S x hx
  let p := ballChartParity S hN x hx
  let A := interiorEReference S hN
  have hzX : z ∈ X.source := (orientedBallEChart_source S hN x hx) ▸ hz
  have hzA : z ∈ A.source := ballEChart_in_reference S hN x hx hzX
  have hp : chartOrientationParity A X z hzA hzX = p :=
    ballChartParity_constant S hN x hx z hzX
  let Y := orientedBallEChart S hN x hx
  change chartOrientationParity A Y z hzA hz = 0
  rw [← chartOrientationParity_add A X Y z hzA hzX hz,hp]
  have hC : chartOrientationParity X Y z hzX hz =
      if 0 < LinearMap.det (parityCorrection p).toLinearEquiv.toLinearMap then 0 else 1 :=
    chartParity_post_euclidean X (parityCorrection p) z hzX
  rw [hC]
  rcases (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide) p with h | h
  · rw [parityCorrection,ite_eq_left h,h]
    have hd : LinearMap.det (ContinuousLinearEquiv.refl ℝ E4).toLinearEquiv.toLinearMap = 1 :=
      LinearMap.det_id
    rw [hd]
    norm_num
  · have hp' : p ≠ 0 := fun he => one_ne_zero (h.symm.trans he)
    have hL : parityCorrection p = euclideanReflect := by
      unfold parityCorrection
      rw [ite_eq_right hp']
    have hn : ¬ (0 : ℝ) < -1 := by norm_num
    rw [hL,euclideanReflect_det,h,ite_eq_right hn] <;> decide

theorem orientedBallEChart_overlap_parity (S : SmoothStage Q 2)
    (hN : Nonempty (stageInteriorInHandle Q)) (x y z : Handle Q)
    (hx : x ∈ stageInteriorInHandle Q) (hy : y ∈ stageInteriorInHandle Q)
    (hz₁ : z ∈ (orientedBallEChart S hN x hx).source)
    (hz₂ : z ∈ (orientedBallEChart S hN y hy).source) :
    chartOrientationParity (orientedBallEChart S hN x hx) (orientedBallEChart S hN y hy) z hz₁ hz₂ = 0 := by
  have hz := orientedBallEChart_in_reference S hN x hx hz₁
  have h := chartOrientationParity_add (interiorEReference S hN)
    (orientedBallEChart S hN x hx) (orientedBallEChart S hN y hy) z hz hz₁ hz₂
  rwa [orientedBallEChart_parity S hN x hx z hz₁,orientedBallEChart_parity S hN y hy z hz₂,zero_add] at h

end Poincare4D.A9X
