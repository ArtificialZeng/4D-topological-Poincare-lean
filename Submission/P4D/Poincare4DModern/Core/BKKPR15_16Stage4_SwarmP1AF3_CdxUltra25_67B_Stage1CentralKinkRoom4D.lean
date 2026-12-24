import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointUpstream4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Every actual prepared Whitney disc has a collision-free central patch
immediately below the literal inner collar, outside every transverse
carrier. This supplies a genuine pre-Stage-1 patch for testing local
balanced-kink insertion, not a Stage-2 puncture. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v5 η P)

/-- A central point on the Whitney core cannot lie in the literal full
outer collar: its inner part is matched to a Whitney parameter of norm
at least one half, and its outer part is cleared explicitly. -/
theorem cdxUltra25_central_whitney_clear_full_collars
    (k : Qv.Q.S.κ) (u : ClosedD2) (hu : ‖(u : Euc2)‖ < 1/2) :
    ∀ l : Qv.Q.S.κ,
      (Qv.Q.S.whitney k).core u ∉ Set.range (Qv.Q.S.outerCollar l).collarMap := by
  intro l
  by_cases hkl : k = l
  · subst l
    rintro ⟨p,hp⟩
    by_cases hp' : (1/2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖
    · exact Qv.Q.central_core_clear k u (by linarith)
        ⟨p,hp',hp⟩
    · have hp_le : ‖(p.1.1 : Euc2)‖ ≤ 1/2 := le_of_lt (lt_of_not_ge hp')
      let q := preparedInnerHandle p hp_le
      have hq : (1/2 : ℝ) ≤ ‖(q.1 : Euc2)‖ := by
        change (1/2 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc2)‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h := p.2
        change (1/4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ at h
        linarith
      have hEq := (Qv.Q.inner_match k p hp_le).symm.trans hp
      change (Qv.Q.S.whitney k).framing q = (Qv.Q.S.whitney k).core u at hEq
      by_cases hv : (q.2 : Euc2) = 0
      · have hq' : q.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hv
        have heq : (Qv.Q.S.whitney k).core q.1 =
            (Qv.Q.S.whitney k).core u := by
          change (Qv.Q.S.whitney k).framing (q.1, ⟨0,mem_closedBall_self zero_le_one⟩) = _
          rw [← hq']; exact hEq
        have hne : (k,q.1) ≠ (k,u) := by
          intro h
          have he : q.1 = u := congrArg Prod.snd h
          rw [he] at hq
          exact not_lt_of_ge hq hu
        exact (not_lt_of_ge hq) (Qv.badCentral k q.1 ⟨k,u,hne,heq⟩)
      · let z : StandardHandle := (u,⟨0,mem_closedBall_self zero_le_one⟩)
        have hband : Qv.Q.bandStart k ≤ ‖(q.1 : Euc2)‖ :=
          (Qv.Q.bandStart_lt_half k).le.trans hq
        have heq : q = z := Qv.Q.band_regular_injective k q z
          (Or.inr hband) (Or.inl rfl) (Or.inl hv) hEq
        exact hv (by rw [heq])
  · exact fun h => Set.disjoint_left.mp (Qv.Q.foreign_core_clear k l hkl) ⟨u,rfl⟩ h

/-- Every actual prepared Whitney disc has a source point strictly inside
the central half, above its existing band start, outside all transverse
surface-and-cap carriers, with no Whitney collision at that source. -/
theorem cdxUltra25_exists_central_kink_room
    (k : Qv.Q.S.κ) :
    ∃ u : ClosedD2, Qv.Q.bandStart k < ‖(u : Euc2)‖ ∧ ‖(u : Euc2)‖ < 1/2 ∧
      u ∉ Qv.Q.whitneyBad k ∧
      (∀ l, (Qv.Q.S.whitney k).core u ∉ (Qv.Q.transverseSurface l).carrier) ∧
      (∀ l, (Qv.Q.S.whitney k).core u ∉ Set.range (Qv.Q.S.outerCollar l).collarMap) ∧
      (∀ l, (Qv.Q.S.whitney k).core u ∉ Set.range (Qv.Q.torusPuncture l).framing) := by
  let W := Qv.Q.S.whitney k
  let C : Set M := ⋃ l : Qv.Q.S.κ, (Qv.Q.transverseSurface l).carrier
  have hC : IsClosed C := Qv.Q.transverse_lf.isClosed_iUnion
    (fun l => (Qv.Q.transverseSurface l).isCompact_carrier.isClosed)
  let B : Set Euc2 := Subtype.val '' Qv.Q.whitneyBad k
  have hB : IsClosed B := ((Qv.Q.finite_whitneyBad Qv.crossGeneric k).image _).isClosed
  let I : ℝ → Euc2 := fun t => t • torusBaseE0
  have hI : Continuous I := continuous_id.smul continuous_const
  have hnI (t : ℝ) (ht : 0 ≤ t) : ‖I t‖ = t := by
    dsimp [I]; rw [norm_smul, Real.norm_of_nonneg ht, norm_torusBaseE0, mul_one]
  let u₁ : ClosedD2 := ⟨I (1/2), mem_closedBall_zero_iff.mpr (by rw [hnI _ (by norm_num)]; norm_num)⟩
  have hu₁ : ‖(u₁ : Euc2)‖ = 1/2 := hnI _ (by norm_num)
  let p : outerCollarAnnulus :=
    ⟨(⟨(1/4 : ℝ) • torusBaseE0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4), norm_torusBaseE0]; norm_num)⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), by
      change (1/4 : ℝ) ≤ ‖(1/4 : ℝ) • torusBaseE0‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4), norm_torusBaseE0]; norm_num⟩
  have hp : ‖(p.1.1 : Euc2)‖ ≤ 1/2 := by
    change ‖(1/4 : ℝ) • torusBaseE0‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4), norm_torusBaseE0]; norm_num
  have hpp : preparedInnerHandle p hp = (u₁,⟨0,mem_closedBall_self zero_le_one⟩) := by
    apply Prod.ext
    · apply Subtype.ext
      change (2 : ℝ) • ((1/4 : ℝ) • torusBaseE0) = (1/2 : ℝ) • torusBaseE0
      rw [smul_smul]; norm_num
    · rfl
  have h₁ : W.core u₁ = (Qv.Q.S.outerCollar k).collarMap p := by
    rw [Qv.Q.inner_match k p hp, hpp]; rfl
  have huC : W.core u₁ ∉ C := by
    intro h
    obtain ⟨l,hl⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear l k) hl ⟨p,h₁.symm⟩
  have huB : I (1/2) ∉ B := by
    rintro ⟨v,hv,heq⟩
    have heq' : v = u₁ := Subtype.ext heq
    subst v
    exact (not_lt_of_ge hu₁.ge) (Qv.badCentral k u₁ hv)
  let F : ℝ → M := discCoreMap4D W ∘ I
  have hF : Continuous F := (W.contMDiff_extMap.continuous.comp
    (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).comp hI
  have hF₁ : F (1/2) = W.core u₁ := discCoreMap4D_eq_core W u₁
  let U : Set ℝ := F ⁻¹' Cᶜ ∩ I ⁻¹' Bᶜ
  have hU_open : IsOpen U := (hC.isOpen_compl.preimage hF).inter (hB.isOpen_compl.preimage hI)
  have hU : (1/2 : ℝ) ∈ U := ⟨by change F (1/2) ∉ C; rwa [hF₁],huB⟩
  obtain ⟨d,hd0,hd⟩ := Metric.isOpen_iff.mp hU_open _ hU
  let e : ℝ := min (d/2) ((1/2-Qv.Q.bandStart k)/2)
  have he : 0 < e := lt_min (half_pos hd0) (half_pos (sub_pos.mpr (Qv.Q.bandStart_lt_half k)))
  let t : ℝ := 1/2 - e
  have htR : Qv.Q.bandStart k < t := by
    have h := min_le_right (d/2) ((1/2-Qv.Q.bandStart k)/2)
    dsimp [t,e]; linarith [Qv.Q.bandStart_lt_half k]
  have ht0 : 0 ≤ t := ((Qv.Q.bandStart_pos k).trans htR).le
  have htlt : t < 1/2 := by dsimp [t]; linarith
  have htU : t ∈ U := hd (by
    rw [Metric.mem_ball, Real.dist_eq]
    change |1/2-e-1/2| < d
    rw [show (1/2-e-1/2 : ℝ) = -e by ring, abs_neg, abs_of_pos he]
    exact (min_le_left _ _).trans_lt (half_lt_self hd0))
  let u : ClosedD2 := ⟨I t, mem_closedBall_zero_iff.mpr (by rw [hnI t ht0]; linarith)⟩
  have hu : ‖(u : Euc2)‖ = t := hnI t ht0
  refine ⟨u, by rwa [hu], by rwa [hu], ?_, ?_,
    cdxUltra25_central_whitney_clear_full_collars Qv k u (by rwa [hu]), ?_⟩
  · exact fun hbad => htU.2 ⟨u,hbad,rfl⟩
  · intro l hl
    exact htU.1 (by
      rw [show F t = W.core u from discCoreMap4D_eq_core W u]
      exact mem_iUnion.mpr ⟨l,hl⟩)
  · intro l hl
    exact Set.disjoint_left.mp (Qv.Q.puncture_avoids_whitney l) hl
      (mem_iUnion.mpr ⟨k,u,rfl⟩)

#print axioms cdxUltra25_central_whitney_clear_full_collars
#print axioms cdxUltra25_exists_central_kink_room
end Poincare4DModern.Core
