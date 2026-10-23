import Correction

/-!
# CL-ACTUAL-TOPOLOGICAL-PAIR-REBASE, L1: the N4d.3 overlap of the MOVED attaching tube

The original N4d.3 producer (`normalCorrectionTarget_holds`) gives its whole-overlap formula only under N5 for the
ORIGINAL tube `Ts`. Its N5 branch is purely topological:
- ONE call of Codex `nativeTubeIsolationTarget_holds` on `T₂` and `J 1 ∘ Ψ 1 ∘ Ts`;
- then the LOCAL endpoint law of `correctionLaws` near the meeting.

`moved_overlap` runs the SAME argument for the moved tube `J 1 ∘ Ψ 1 ∘ ψ ∘ Ts`.
- Its zero-section singleton is DERIVED from the moved singleton for `ψ ∘ Ts(0, ·)`. It uses three original laws:
  - `J⁻¹` preserves the first `T₂` coordinate;
  - `Ψ` fixes the belt zero slice pointwise;
  - `J` fixes the straightened core.
- The room `V` of `correctionLaws` is prescribed inside `Ψ 1 (O)`, where `ψ = id` on `O`. Every point of the local
  endpoint law is therefore fixed by `ψ`, and the original local formula applies verbatim.

No N5 for `Ts` is used or produced, and `ψ` need not fix the belt sphere.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical NNReal

namespace Poincare4D.ActualTopologicalPairRebaseProof
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  normalBallOpen)
open Poincare4D.ActualSupportedMeridianStraightening Poincare4D.ActualMarkedTubeGerm
open Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- **The moved overlap laws**: literally `overlapLaws` with the level homeomorphism `ψ` inserted before `Ψ 1`. -/
def movedOverlapLaws {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (κ₂ κ₃ : ℝ)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
      (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X))
    (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
    (J : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (η : ℝ)
    (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (ψ : X ≃ₜ X)
    (e₂ e₃ : ℝ) : Prop :=
  0 < e₂ ∧ e₂ < r₂ ∧ e₂ < κ₂ ∧ e₂ < η ∧ 0 < e₃ ∧ e₃ < r₃ ∧ e₃ < κ₃ ∧ e₃ < η ∧
  ∀ N z : E2, ‖N‖ ≤ e₂ → ‖z‖ ≤ e₃ → ∃ (hN : ‖N‖ < r₂) (hz : ‖z‖ < r₃),
    (N, z) ∈ H.target ∧ H.symm (N, z) ∈ H.source ∧ (H.symm (N, z)).2 = z ∧ (Γ (H.symm (N, z))).1 = N ∧
    (H.symm (N, z)).1 ∈ R.target ∧ normalBlock Γ 0 z ∈ ξ.target ∧
    ∀ y m : CellBoundary 3, (T₂ (⟨N, hN⟩, y)).val = J 1 (Ψ 1 (ψ (Ts (⟨z, hz⟩, m)).val)) ↔
      y = ξ.symm (normalBlock Γ 0 z) ∧ m = (R.symm (H.symm (N, z)).1).val

/-- **L1, the moved overlap.** From the SAME N4d.1/N4d.3 local laws, with the room inside `Ψ 1 (O)` where `ψ = id`,
and the moved singleton for `ψ ∘ Ts(0, ·)` against the ORIGINAL belt sphere. -/
theorem moved_overlap {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
    (h0 : ‖(0 : E2)‖ < r₂) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (y₀ m₀ : CellBoundary 3) (h₀ : normalSlice O₂ T₂ ⟨0, h0⟩ y₀ = (Ts (⟨0, h03⟩, m₀)).val)
    (κ₂ κ₃ : ℝ) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃) (hv₀ : (Ts (⟨0, h03⟩, m₀)).val ∈ O₂)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
      (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (a b : ℝ)
    (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (Q : Set X)
    (c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E2 × E2) X (E2 × E2) ∞)
    (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (a₁ δ : ℝ)
    (J : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (P V : Set X) (r₁ ρ η : ℝ)
    (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
    (hlaws : straighteningLaws O₂ T₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ Os h0 y₀ m₀ κ₂ hv₀
      R ξ a b Ψ Q)
    (hcl : correctionLaws O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂ κ₃ R ξ Ψ c Γ a₁ δ J P V r₁ ρ η H)
    (ψ : X ≃ₜ X) (O : Set X) (hψO : ∀ x ∈ O, ψ x = x) (hVO : ∀ x ∈ V, (Ψ 1).symm x ∈ O)
    (hU : ∀ y m : CellBoundary 3, normalSlice O₂ T₂ ⟨0, h0⟩ y = ψ (Ts (⟨0, h03⟩, m)).val → y = y₀ ∧ m = m₀) :
    ∃ e₂ e₃ : ℝ, movedOverlapLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ R ξ Ψ Γ J η H ψ e₂ e₃ := by
  have hr₂ : 0 < r₂ := lt_of_le_of_lt (norm_nonneg _) h0
  have hr₃ : 0 < r₃ := lt_of_le_of_lt (norm_nonneg _) h03
  obtain ⟨hsrc, -, hRa, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbelt, -⟩ := id hlaws
  obtain ⟨-, -, -, -, -, -, hx₀V, -, -, -, -, -, -, -, -, -, hαfix, -, hJO', -, -, -, -, hρ0, -, -, hη0, -, -, hend,
    hHlaw, hρH, hηH, hηbd, -, hHinv2⟩ := id hcl
  -- the meeting point is fixed by `ψ`: the room contains it and lies in `Ψ 1 (O)`
  have hm₀O : (Ts (⟨0, h03⟩, m₀)).val ∈ O := by
    have h := hVO _ hx₀V
    rw [← h₀, (hbelt 1 y₀).2, h₀] at h
    exact h
  -- the zero-section singleton of the moved transformed tube, from the moved singleton
  have hzero : ∀ y m : CellBoundary 3,
      (T₂ (⟨0, h0⟩, y)).val = J 1 (Ψ 1 (ψ (Ts (⟨0, h03⟩, m)).val)) → y = y₀ ∧ m = m₀ := by
    intro y m h
    have hx : (T₂ (⟨0, h0⟩, y)).val ∈ O₂ := (T₂ (⟨0, h0⟩, y)).property
    obtain ⟨hx', hfst⟩ := hJO' 1 _ hx
    have hJs : (J 1).symm (T₂ (⟨0, h0⟩, y)).val = Ψ 1 (ψ (Ts (⟨0, h03⟩, m)).val) := by
      rw [h]; exact (J 1).symm_apply_apply _
    have hw1 : (T₂.symm ⟨(J 1).symm (T₂ (⟨0, h0⟩, y)).val, hx'⟩).1 = ⟨0, h0⟩ := by
      rw [hfst]
      have he : (⟨(T₂ (⟨0, h0⟩, y)).val, hx⟩ : O₂) = T₂ (⟨0, h0⟩, y) := rfl
      rw [he, Diffeomorph.symm_apply_apply]
    have hTw : (T₂ (⟨0, h0⟩, (T₂.symm ⟨(J 1).symm (T₂ (⟨0, h0⟩, y)).val, hx'⟩).2)).val =
        (J 1).symm (T₂ (⟨0, h0⟩, y)).val := by
      have e1 : (T₂ (T₂.symm ⟨(J 1).symm (T₂ (⟨0, h0⟩, y)).val, hx'⟩)).val = (J 1).symm (T₂ (⟨0, h0⟩, y)).val := by
        rw [Diffeomorph.apply_symm_apply]
      refine Eq.trans ?_ e1
      congr 2
      exact Prod.ext hw1.symm rfl
    have hψm : normalSlice O₂ T₂ ⟨0, h0⟩ (T₂.symm ⟨(J 1).symm (T₂ (⟨0, h0⟩, y)).val, hx'⟩).2 =
        ψ (Ts (⟨0, h03⟩, m)).val := by
      have e2 : (Ψ 1).symm (T₂ (⟨0, h0⟩, (T₂.symm ⟨(J 1).symm (T₂ (⟨0, h0⟩, y)).val, hx'⟩).2)).val =
          ψ (Ts (⟨0, h03⟩, m)).val := by
        rw [hTw, hJs, Diffeomorph.symm_apply_apply]
      rw [← e2]
      exact ((hbelt 1 _).2).symm
    obtain ⟨-, hm⟩ := hU _ m hψm
    refine ⟨?_, hm⟩
    have hfix0 : ψ (Ts (⟨0, h03⟩, m₀)).val = (Ts (⟨0, h03⟩, m₀)).val := hψO _ hm₀O
    rw [hm, hfix0, (hαfix 1 m₀).1, ← h₀, (hbelt 1 y₀).1] at h
    have h' : (T₂ (⟨0, h0⟩, y)).val = (T₂ (⟨0, h0⟩, y₀)).val := h
    exact congrArg Prod.snd (T₂.injective (Subtype.ext h'))
  -- the SAME compact isolation, now for the moved transformed tube
  set W₃ : Set (CellBoundary 3) := Subtype.val '' (R.source ∩ R ⁻¹' ball (0 : E2) ρ) with hW₃def
  have hW₃o : IsOpen W₃ := by
    apply (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ).isOpen.isOpenMap_subtype_val
    exact R.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage R.open_source isOpen_ball
  have hm₀W₃ : m₀ ∈ W₃ :=
    ⟨⟨m₀, hv₀⟩, ⟨hsrc, by show R ⟨m₀, hv₀⟩ ∈ ball (0 : E2) ρ; rw [hRa]; exact mem_ball_self hρ0⟩, rfl⟩
  obtain ⟨e₂, e₃, he₂, he₂r, he₃, he₃r, hiso⟩ :=
    Poincare4D.ActualCompactTubeIsolation.nativeTubeIsolationTarget_holds r₂ r₃ hr₂ hr₃
      (fun w => (T₂ w).val) (fun w => J 1 (Ψ 1 (ψ (Ts w).val)))
      (continuous_subtype_val.comp T₂.continuous)
      ((J 1).continuous.comp ((Ψ 1).continuous.comp
        (ψ.continuous.comp (continuous_subtype_val.comp Ts.continuous))))
      y₀ m₀ univ W₃ isOpen_univ hW₃o (mem_univ _) hm₀W₃ (fun y m h => hzero y m h)
  refine ⟨min e₂ (min (η/2) (κ₂/2)), min e₃ (min (η/2) (min (κ₃/2) (ρ/2))), ?_⟩
  have hE₂ := min_le_left e₂ (min (η/2) (κ₂/2))
  have hE₂η := (min_le_right e₂ (min (η/2) (κ₂/2))).trans (min_le_left (η/2) (κ₂/2))
  have hE₂κ := (min_le_right e₂ (min (η/2) (κ₂/2))).trans (min_le_right (η/2) (κ₂/2))
  have hE₃ := min_le_left e₃ (min (η/2) (min (κ₃/2) (ρ/2)))
  have hE₃η := (min_le_right e₃ (min (η/2) (min (κ₃/2) (ρ/2)))).trans (min_le_left (η/2) (min (κ₃/2) (ρ/2)))
  have hE₃κ := ((min_le_right e₃ (min (η/2) (min (κ₃/2) (ρ/2)))).trans
    (min_le_right (η/2) (min (κ₃/2) (ρ/2)))).trans (min_le_left (κ₃/2) (ρ/2))
  have hE₃ρ := ((min_le_right e₃ (min (η/2) (min (κ₃/2) (ρ/2)))).trans
    (min_le_right (η/2) (min (κ₃/2) (ρ/2)))).trans (min_le_right (κ₃/2) (ρ/2))
  refine ⟨lt_min he₂ (lt_min (by positivity) (by positivity)), hE₂.trans_lt he₂r,
    hE₂κ.trans_lt (by linarith), hE₂η.trans_lt (by linarith),
    lt_min he₃ (lt_min (by positivity) (lt_min (by positivity) (by positivity))), hE₃.trans_lt he₃r,
    hE₃κ.trans_lt (by linarith), hE₃η.trans_lt (by linarith), ?_⟩
  intro N z hN hz
  have hNr : ‖N‖ < r₂ := (hN.trans hE₂).trans_lt he₂r
  have hzr : ‖z‖ < r₃ := (hz.trans hE₃).trans_lt he₃r
  have hNη : ‖N‖ ≤ η := hN.trans (hE₂η.trans (by linarith))
  have hzη : ‖z‖ ≤ η := hz.trans (hE₃η.trans (by linarith))
  have hzρ : ‖z‖ ≤ ρ := hz.trans (hE₃ρ.trans (by linarith))
  have hwt : (N, z) ∈ H.target := hηH ⟨mem_closedBall_zero_iff.mpr hNη, mem_closedBall_zero_iff.mpr hzη⟩
  obtain ⟨hps, hpH, hp2, hp1⟩ := hHinv2 _ hwt
  obtain ⟨hpρ1, -⟩ := hηbd N z hNη hzη
  obtain ⟨-, hpR, -⟩ := hHlaw _ hps
  have hpe : ((H.symm (N, z)).1, z) = H.symm (N, z) := Prod.ext rfl hp2.symm
  obtain ⟨hz', hN', -, -, -, hξt, hV, hJ1, -⟩ := hend (H.symm (N, z)).1 z hpρ1 hzρ
  have hΓN : (Γ ((H.symm (N, z)).1, z)).1 = N := by rw [hpe]; exact hp1
  refine ⟨hNr, hzr, hwt, hps, hp2, hp1, hpR, hξt, fun y m => ⟨fun h => ?_, ?_⟩⟩
  · -- forward: the compact isolation; the room is fixed by `ψ`; then the ORIGINAL local endpoint law
    obtain ⟨-, hmW⟩ := hiso ⟨N, hNr⟩ y ⟨z, hzr⟩ m (hN.trans hE₂) (hz.trans hE₃) h
    obtain ⟨v, ⟨hvs, hvb⟩, rfl⟩ := hmW
    have hn : ‖R v‖ < ρ := by simpa using hvb
    have hRv : R.symm (R v) = v := pd_symm_apply_apply R hvs
    obtain ⟨hz'', hN'', -, -, -, -, hV'', hJ1', -⟩ := hend (R v) z hn.le hzρ
    rw [hRv] at hJ1' hV''
    have hfix : ψ (Ts (⟨z, hzr⟩, v.val)).val = (Ts (⟨z, hzr⟩, v.val)).val := by
      apply hψO
      have h1 := hVO _ hV''
      rwa [Diffeomorph.symm_apply_apply] at h1
    have h0' : (T₂ (⟨N, hNr⟩, y)).val = J 1 (Ψ 1 (Ts (⟨z, hzr⟩, v.val)).val) := by
      rw [← hfix]; exact h
    have hT := h0'.trans hJ1'
    have hT2 := T₂.injective (Subtype.ext hT)
    have hNe : N = (Γ (R v, z)).1 := congrArg Subtype.val (congrArg Prod.fst hT2)
    have hye : y = ξ.symm (normalBlock Γ 0 z) := congrArg Prod.snd hT2
    have hsH : (R v, z) ∈ H.source :=
      hρH ⟨mem_closedBall_zero_iff.mpr hn.le, mem_closedBall_zero_iff.mpr hzρ⟩
    have hHv : H (R v, z) = (N, z) := by rw [(hHlaw _ hsH).2.2.2.2, ← hNe]
    have hHsv : H.symm (N, z) = (R v, z) := by rw [← hHv]; exact pd_symm_apply_apply H hsH
    refine ⟨hye, ?_⟩
    rw [hHsv]
    exact congrArg Subtype.val hRv.symm
  · -- reverse: EVERY such `(N, z)` is realised, the room point being fixed by `ψ`
    rintro ⟨rfl, rfl⟩
    have hfix : ψ (Ts (⟨z, hzr⟩, (R.symm (H.symm (N, z)).1).val)).val =
        (Ts (⟨z, hzr⟩, (R.symm (H.symm (N, z)).1).val)).val := by
      apply hψO
      have h1 := hVO _ hV
      rwa [Diffeomorph.symm_apply_apply] at h1
    rw [hfix, hJ1]
    congr 2
    exact Prod.ext (Subtype.ext hΓN.symm) rfl

end Poincare4D.ActualTopologicalPairRebaseProof
