import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_16_ExpandedSourceLocalFullFrames4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T6_StretchOnFramedCap4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_18_ActualDockDonorControlledRooms4D

/-! Simultaneous signed-wall stretches on one cap, using disjoint source
disks and the weaker compact-core annulus guard. Every normal parameter
is retained pointwise in the resulting signed chart. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {δ : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius δ) K ι}
  {Qv : P1APreparedStage3Output_v5 δ P}

/-- Simultaneous full-width tangential stretch of exact small framed wall
germs. The construction patches only the specified source disks, so a
retained preimage elsewhere on the same immersed cap is fixed. -/
theorem cdxSolV3B_simultaneous_signedWall_sourceStretch
    {Kobs : Set M} {bd : FramedDiskBoundary M Kobs} (C : SmoothCap4D bd)
    {n : ℕ} (c : Fin n → Euc2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hInt : ∀ i, ball (c i) (2*a i) ⊆ OpenD2)
    (hSep : Pairwise fun i j => Disjoint (ball (c i) (2*a i)) (ball (c j) (2*a j)))
    (l : Fin n → Qv.Q.S.κ) (θ θ₀ e₀ e R η : Fin n → ℝ) (σ : Fin n → Bool)
    (he₀ : ∀ i, 0 < e₀ i) (he : ∀ i, 0 < e i) (hη : ∀ i, 0 < η i)
    (hηa : ∀ i, η i < a i)
    (S : Fin n → Set M) (Φ : Fin n → SmoothDiffeo4D M)
    (hClosed : ∀ i, IsClosed (S i))
    (hClean : ∀ i, Disjoint (S i) (Kobs ∪ range bd.map))
    (hFix : ∀ i x, x ∉ S i → Φ i x = x)
    (hAnn : ∀ i (x : ClosedD2), a i/2 ≤ ‖x.1-c i‖ → ‖x.1-c i‖ ≤ a i →
      C.disc.core x ∉ S i)
    (hC : ∀ i (u : Euc2) (v : ClosedD2), ‖u‖ ≤ η i →
      C.disc.extMap (euc2ProdToEuc4 (c i+u,v.1)) =
        swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (e₀ i)
          (WithLp.toLp 2 ![1+(if σ i then -(u 0) else u 0),u 1,v.1 0,v.1 1]))
    (hAct : ∀ i (u w : Euc2), ‖u‖ ≤ 1 → ‖w‖ ≤ η i →
      let pt := Φ i (swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (e i)
        (WithLp.toLp 2 ![1+η i*u 0,η i*u 1,w 0,w 1]))
      pt = swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (e i)
          (WithLp.toLp 2 ![1+η i*u 0,R i*u 1,w 0,w 1]) ∧
      (pt ∈ v6StepDKbB Qv ↔ u 0 = 0 ∧ (R i*u 1)^2+Real.sin (θ i)^2 ≤ 1) ∧
      (1 < R i*‖u‖ → pt ∉ v6StepDKbB Qv)) :
    ∃ (C' : SmoothCap4D bd) (f : Fin n → ℝ),
      (∀ i, 0 < f i ∧ f i ≤ e₀ i) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ ⋃ i, S i ∧
      (∀ p : StandardHandle, (∀ i, 2*a i ≤ ‖p.1.1-c i‖) →
        C'.disc.framing p = C.disc.framing p) ∧
      ∀ i (u : Euc2) (v : ClosedD2), ‖u‖ ≤ 1 →
        let pt := C'.disc.extMap (euc2ProdToEuc4 (c i+η i • u,v.1))
        pt = swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (f i)
          (WithLp.toLp 2 ![1+η i*(if σ i then -(u 0) else u 0),R i*u 1,v.1 0,v.1 1]) ∧
        (pt ∈ v6StepDKbB Qv ↔ u 0 = 0 ∧ (R i*u 1)^2+Real.sin (θ i)^2 ≤ 1) ∧
        (1 < R i*‖u‖ → pt ∉ v6StepDKbB Qv) := by
  obtain ⟨C',ρ,hρ,hFrame,_,_,hOut,hRange⟩ :=
    cdxSolV3B_source_local_fullFrame_push C c a ha hInt hSep S Φ hClosed hClean hFix hAnn
      (fun i => e i*η i/e₀ i) (fun i => div_pos (mul_pos (he i) (hη i)) (he₀ i))
  let t (i : Fin n) := ρ i*e₀ i/e i
  have ht (i) : 0 < t i := div_pos (mul_pos (hρ i).1 (he₀ i)) (he i)
  have htη (i) : t i ≤ η i := by
    apply (div_le_iff₀ (he i)).mpr
    exact ((le_div_iff₀ (he₀ i)).mp (hρ i).2.2).trans_eq (mul_comm _ _)
  have hEqu (i) : e i*t i = e₀ i*ρ i := by dsimp [t]; field_simp [(he i).ne']
  refine ⟨C',fun i => e i*t i,fun i => ⟨mul_pos (he i) (ht i),?_⟩,hRange,hOut,?_⟩
  · rw [hEqu]
    exact mul_le_of_le_one_right (he₀ i).le (hρ i).2.1
  · intro i u v hu pt
    let A := tgReflX2D (!(σ i)) u
    have hA₀ : A 0 = if σ i then -(u 0) else u 0 := by dsimp [A]; cases σ i <;> rfl
    have hA₁ : A 1 = u 1 := by dsimp [A]; cases σ i <;> rfl
    have hAn : ‖A‖ = ‖u‖ := tgReflX2D_norm _ _
    have hn : ‖t i • v.1‖ ≤ η i := by
      rw [norm_smul,Real.norm_of_nonneg (ht i).le]
      exact (mul_le_of_le_one_right (ht i).le (mem_closedBall_zero_iff.mp v.2)).trans (htη i)
    have hv : ‖ρ i • v.1‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (hρ i).1.le]
      exact (mul_le_of_le_one_right (hρ i).1.le (mem_closedBall_zero_iff.mp v.2)).trans (hρ i).2.1
    have hu' : ‖η i • u‖ ≤ η i := by
      rw [norm_smul,Real.norm_of_nonneg (hη i).le]; exact mul_le_of_le_one_right (hη i).le hu
    have hsource : ‖c i+η i • u-c i‖ < a i := by
      rw [add_sub_cancel_left]; exact hu'.trans_lt (hηa i)
    let q : StandardHandle := (⟨c i+η i • u,ball_subset_closedBall (hInt i
      (mem_ball.mpr (by rw [dist_eq_norm]; linarith [ha i])))⟩,v)
    obtain ⟨hHit,hW,hCl⟩ := hAct i A (t i • v.1) (hAn ▸ hu) hn
    have hPt : pt = Φ i (swCaseAAltRealWallChart Qv (l i) (θ i) (θ₀ i) (e i)
        (WithLp.toLp 2 ![1+η i*A 0,η i*A 1,(t i • v.1) 0,(t i • v.1) 1])) := by
      change C'.disc.extMap (handleToEuc4 q) = _
      rw [C'.disc.extMap_eq,hFrame i q hsource]
      apply congrArg (Φ i)
      change C.disc.extMap (euc2ProdToEuc4 (c i+η i • u,ρ i • v.1)) = _
      rw [hC i (η i • u) ⟨ρ i • v.1,mem_closedBall_zero_iff.mpr hv⟩ hu']
      simp only [PiLp.smul_apply,smul_eq_mul,hA₀,hA₁]
      rw [swFPatch_realWallChart_scale_e Qv (l i) (θ i) (θ₀ i) (e₀ i) (ρ i),
        swFPatch_realWallChart_scale_e Qv (l i) (θ i) (θ₀ i) (e i) (t i),hEqu]
      cases σ i <;> simp
    rw [hPt]
    refine ⟨?_,?_,?_⟩
    · rw [hHit]; simp only [hA₀,hA₁,PiLp.smul_apply,smul_eq_mul,
        swFPatch_realWallChart_scale_e]
    · rw [hW,hA₀,hA₁]; cases σ i <;> simp
    · simpa only [hAn] using hCl

#print axioms cdxSolV3B_simultaneous_signedWall_sourceStretch
end Poincare4DModern.Core
