import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1A1_Sub25LocalPushAndThin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1_MerTubeV2InterfaceAndSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_08A_DualSphereP1Assembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S31C_04B1A2A: Sheet-Pairing Threshold & Shifted Base-Graph Pullback
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1A2A_Sub25SheetThreshAndGraphPullback4D`)

Two self-contained analytic engines feeding `S31C_04B1A2B_Sub25Round1DualSphere4D`:

1. **Section 1 (`S31CSheetPairingThresh`)**:
   - `s31c_controlled_fill_stable_of_half` & `s31c_offset_filled_pairing_of_half_close_correspondence`:
     half-radius (`R₁ = (1/2) * R₂`) controlled filling stability avoiding `chainControlRadius 3`
     loss, matching `extra05_r1WhitRadius = (1/2) * s32cSixthCapRadius`;
   - `s31c_exists_sheet_pairing_thresh`: purely from `sep.M_B1`, builds
     `S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k` certifying inner
     transverse `s32cSixthCapRadius η_fill`-controlled `SwarmFilledPairing`s for every nonzero
     normal offset `0 < ‖o‖ < ε_sheet`.
2. **Section 2 (`S31CShiftedBaseGraphPullback`)**:
   - `s31c_localChartPush_joint_contMDiff`: joint `C^∞` smoothness of
     `(δ, z) ↦ s31cLocalChartPush C χ δ (F₀ z)` on `Ioo (-1/32) (1/32) ×ˢ U_F0`;
   - `s31c_exists_open_localInv`: smooth global inverse `F₀_inv` of an injective regular `F₀` on
     its open image `F₀ '' U_F0`;
   - `s31c_exists_shifted_baseGraph_thresh`: given `F₀` with exact vertical crossing
     `F₀ (u, v) ∈ S_neck ↔ u = x₀` on `A_ret × closedBall 0 (1 + 2 * ε_1)`, produces `δ_graph > 0`
     such that for EVERY `δ ∈ [0, δ_graph]` and `Ψ_δ` matching `s31cLocalChartPush C χ δ`,
     `Ψ_δ '' S_neck` intersects `F₀ '' (A_ret × closedBall 0 (1 + ε_1))` as the exact smooth graph
     `u = a_δ v` (`‖a_δ v - x₀‖ ≤ r_lim`), parametrized via global `V_δ : SmoothEucDiffeo 2`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval Classical

/-! ## Section 1: Half-Radius Fill Stability & Pure `sep.M_B1` Sheet-Pairing Threshold -/

section S31CSheetPairingThresh

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Half-radius controlled filling stability (`R₁ = (1/2) * R₂ → R₂`). -/
theorem s31c_controlled_fill_stable_of_half
    {r : M → HalfLine} (hr : Continuous r)
    {Z : Set M} (hZ : IsClosed Z) {R₁ R₂ : ControlRadius}
    (hHalf : ∀ t, R₁ t = (1 / 2 : ℝ) * R₂ t)
    (γ : C(BoundaryS1, M)) (D : C(ClosedD2, M))
    (hD : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z)
    (hclear : Disjoint (Set.range D) Z)
    (hsmall : HasControlDiameter r R₁ (Set.range D)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ γ' : C(BoundaryS1, M), (∀ z, dist (γ' z) (γ z) < ε) →
        ∃ D' : C(ClosedD2, M), (∀ z, D' (boundaryS1ToD2 z) = γ' z) ∧
          Disjoint (Set.range D') Z ∧ HasControlDiameter r R₂ (Set.range D') := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hKD_cpt : IsCompact (Set.range D) := isCompact_range D.continuous
  have hKD_ne : (Set.range D).Nonempty := ⟨D ⟨0, mem_closedBall_self zero_le_one⟩, ⟨_, rfl⟩⟩
  have hR2r_cont : Continuous (fun x : M => R₂ (r x)) := R₂.continuous_toFun.comp hr
  obtain ⟨x_min, _, hxmin⟩ := hKD_cpt.exists_isMinOn hKD_ne hR2r_cont.continuousOn
  let η₀ : ℝ := R₂ (r x_min)
  have hη₀_pos : 0 < η₀ := R₂.pos (r x_min)
  have hBall_ex : ∀ p : Set.range D, ∃ δ : ℝ, 0 < δ ∧
      Metric.ball p.1 δ ⊆ Zᶜ ∧
      (∀ x ∈ Metric.ball p.1 δ, dist (r x) (r p.1) < η₀ / 10) ∧
      (∀ x ∈ Metric.ball p.1 δ, |R₂ (r x) - R₂ (r p.1)| < η₀ / 10) := by
    intro p
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hZ.isOpen_compl p.1 (Set.disjoint_left.mp hclear p.2)
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.continuousAt_iff.mp hr.continuousAt (η₀ / 10) (by linarith)
    obtain ⟨δ₃, hδ₃, hB₃⟩ := Metric.continuousAt_iff.mp hR2r_cont.continuousAt (η₀ / 10) (by linarith)
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
      (Metric.ball_subset_ball (min_le_left _ _)).trans hB₁,
      fun x hx => hB₂ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx),
      fun x hx => by
        have h := hB₃ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)
        rwa [Real.dist_eq] at h⟩
  choose δ hδ_pos hδ_Z hδ_r hδ_R using hBall_ex
  obtain ⟨s, hs⟩ := hKD_cpt.elim_finite_subcover (fun p : Set.range D => Metric.ball p.1 (δ p))
    (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos _)⟩)
  let U : Set M := ⋃ p ∈ s, Metric.ball p.1 (δ p)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hU_disj : Disjoint U Z := by
    rw [Set.disjoint_left]; intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨p, _, hxp⟩; exact hδ_Z p hxp
  have hU_small : HasControlDiameter r R₂ U := by
    intro x hx y hy
    rcases Set.mem_iUnion₂.mp hx with ⟨p, _, hxp⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨q, _, hyq⟩
    have h1 := hδ_r p x hxp
    have h2 := hδ_R p x hxp
    have h3 := hδ_r q y hyq
    have h4 : dist (r p.1) (r q.1) < R₁ (r p.1) := hsmall p.1 p.2 q.1 q.2
    rw [hHalf] at h4
    have h5 : η₀ ≤ R₂ (r p.1) := hxmin p.2
    have h6 : R₂ (r p.1) < R₂ (r x) + η₀ / 10 := by linarith [(abs_lt.mp h2).1]
    have h7 : dist (r x) (r y) ≤ dist (r x) (r p.1) + dist (r p.1) (r q.1) + dist (r q.1) (r y) := by
      linarith [dist_triangle (r x) (r p.1) (r q.1), dist_triangle (r x) (r q.1) (r y)]
    rw [dist_comm (r q.1) (r y)] at h7
    linarith
  obtain ⟨ε, hε, hh⟩ :=
    Poincare4DModern.Outer.exists_close_loop_homotopy_manifold hr (δ := R₂) hU_open γ
      (fun z => hs ⟨boundaryS1ToD2 z, hD z⟩)
  refine ⟨ε, hε, fun γ' hClose => ?_⟩
  obtain ⟨H, hH0, hH1, hHO, _⟩ := hh γ' hClose
  let rev (t : unitInterval) : unitInterval := ⟨1 - t.1, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
  have hrev : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let H' : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => H (rev p.1, p.2),
      H.continuous.comp ((hrev.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨D', hD', hsub⟩ := SwarmV5.swarm_glue_disc_and_boundary_homotopy D γ' H'
    (fun z => by change H (rev 0, z) = γ' z; rw [show rev 0 = 1 from Subtype.ext (by norm_num [rev]), hH1])
    (fun z => by change H (rev 1, z) = D (boundaryS1ToD2 z); rw [show rev 1 = 0 from Subtype.ext (by norm_num [rev]), hH0, hD])
  have hDsub : Set.range D' ⊆ U := by
    rintro _ ⟨w, rfl⟩
    rcases hsub w with h | ⟨p, hp⟩
    · exact hs h
    · rw [← hp]; exact hHO (rev p.1) p.2
  exact ⟨D', hD', hU_disj.mono_left hDsub, hU_small.mono hDsub⟩

omit [SecondCountableTopology M] in
/-- Half-radius version of `SwarmV5.swarm_offset_filled_pairing_of_close_correspondence`. -/
theorem s31c_offset_filled_pairing_of_half_close_correspondence
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁) (E : CInfFramedDisc b₂)
    {r : M → HalfLine} (hr : Continuous r)
    {Z : Set M} (hZ : IsClosed Z) {R₁ R₂ : ControlRadius}
    (hHalf : ∀ t, R₁ t = (1 / 2 : ℝ) * R₂ t)
    {S : Set (ClosedD2 × ClosedD2)} {sgn : ClosedD2 × ClosedD2 → ℤ}
    (A : SwarmV5.SwarmFilledPairing r R₁ Z D.core E.core S sgn)
    (S' : ClosedD2 → ClosedD2 → Set (ClosedD2 × ClosedD2))
    (sgn' : ClosedD2 → ClosedD2 → ClosedD2 × ClosedD2 → ℤ)
    (hHit : ∀ v w (p : S' v w), SwarmV5.swarmDiscSlice D v p.1.1 = SwarmV5.swarmDiscSlice E w p.1.2)
    (hCorr : ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧
      ∀ v w : ClosedD2, ‖(v : Euc 2)‖ < ε → ‖(w : Euc 2)‖ < ε →
        ∃ e : S ≃ S' v w, (∀ p, sgn' v w (e p).1 = sgn p.1) ∧
          ∀ p, dist (e p).1 p.1 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v w : ClosedD2, ‖(v : Euc 2)‖ < ε → ‖(w : Euc 2)‖ < ε →
      Nonempty (SwarmV5.SwarmFilledPairing r R₂ Z (SwarmV5.swarmDiscSlice D v) (SwarmV5.swarmDiscSlice E w)
        (S' v w) (sgn' v w)) := by
  classical
  let γ (p : S) := whitneySegLoop D.core E.core p.1.1 (A.inv p).1.1
    p.1.2 (A.inv p).1.2 (A.hit p) (A.hit (A.inv p))
  choose F hF hc hsm using A.fill
  choose a ha hfill using fun p : S =>
    s31c_controlled_fill_stable_of_half hr hZ hHalf (γ p) (F p) (hF p) (hc p) (hsm p)
  choose b hb hloop using fun p : S => SwarmV5.swarm_whitneySegLoop_slice_uniform D E (ha p)
  let _ : Fintype S := A.finite.fintype
  let Rset : Finset ℝ := insert 1 (Finset.univ.image b)
  have hR : Rset.Nonempty := Finset.insert_nonempty _ _
  let τ := Rset.min' hR
  have hτ : 0 < τ := by
    rw [show τ = Rset.min' hR from rfl, Finset.lt_min'_iff]
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · norm_num
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz; exact hb p
  have hτb (p : S) : τ ≤ b p :=
    Finset.min'_le Rset _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
  obtain ⟨ε, hε, hcorr⟩ := hCorr τ hτ
  refine ⟨min ε τ, lt_min hε hτ, fun v w hv hw => ?_⟩
  obtain ⟨e, he, hnear⟩ := hcorr v w (hv.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
  let B := A.toSwarmFiniteOppositePairing.transport e he
  refine ⟨{ toSwarmFiniteOppositePairing := B, hit := hHit v w, fill := fun y => ?_ }⟩
  let p := e.symm y
  have hy : e p = y := e.apply_symm_apply y
  have hpair : e (A.inv p) = B.inv y := rfl
  let γ' := whitneySegLoop (SwarmV5.swarmDiscSlice D v) (SwarmV5.swarmDiscSlice E w)
    (e p).1.1 (e (A.inv p)).1.1 (e p).1.2 (e (A.inv p)).1.2
    (hHit v w (e p)) (hHit v w (e (A.inv p)))
  have hclose : ∀ z, dist (γ' z) (γ p z) < a p :=
    hloop p p.1 (A.inv p).1 (e p).1 (e (A.inv p)).1 v w
      (A.hit p) (A.hit (A.inv p)) (hHit v w (e p)) (hHit v w (e (A.inv p)))
      ((hnear p).trans_le (hτb p)) ((hnear (A.inv p)).trans_le (hτb p))
      (hv.trans_le ((min_le_right _ _).trans (hτb p)))
      (hw.trans_le ((min_le_right _ _).trans (hτb p)))
  obtain ⟨H, hH, hHclear, hHsmall⟩ := hfill p γ' hclose
  refine ⟨H, fun z => ?_, hHclear, hHsmall⟩
  rw [hH]; unfold γ'; simp only [hy, hpair]

private lemma s31c_finset_fold_min_spec {α : Type*} (s : Finset α) (base : ℝ) (f : α → ℝ)
    (hbase : 0 < base) (hf : ∀ a ∈ s, 0 < f a) :
    0 < s.fold min base f ∧ s.fold min base f ≤ base ∧ ∀ a ∈ s, s.fold min base f ≤ f a := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨hbase, le_rfl, fun a ha => (Finset.notMem_empty a ha).elim⟩
  | insert a s ha ih =>
    obtain ⟨h0, hle, hmem⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rw [Finset.fold_insert_idem]
    refine ⟨lt_min (hf a (Finset.mem_insert_self a s)) h0, (min_le_right _ _).trans hle, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hmem x hxs)

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s31c_empty_filledPairing
    {r : M → HalfLine} {η : ControlRadius} {Z : Set M}
    {f g : C(ClosedD2, M)} {sgn : ClosedD2 × ClosedD2 → ℤ}
    {S : Set (ClosedD2 × ClosedD2)} (hEmpty : S = ∅) :
    Nonempty (SwarmV5.SwarmFilledPairing r η Z f g S sgn) := by
  subst hEmpty
  exact ⟨{
    finite := Set.finite_empty
    inv := fun p => p.2.elim
    involutive := fun p => p.2.elim
    no_fixed := fun p => p.2.elim
    sign_abs := fun p => p.2.elim
    opposite := fun p => p.2.elim
    hit := fun p => p.2.elim
    fill := fun p => p.2.elim
  }⟩

set_option maxHeartbeats 800000 in
/-- **Pure `sep.M_B1` Sheet-Pairing Pre-Threshold Builder (`s31c_exists_sheet_pairing_thresh`)**:
Constructs `S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k` unconditionally! -/
theorem s31c_exists_sheet_pairing_thresh
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) :
    Nonempty (S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hZ_cl : IsClosed (v0Stage4Obs Qv) := v0Stage4Obs_isClosed Qv hLift
  -- Finite set of labels `m` whose `M_B1 m` framing meets `M_B1 k` framing.
  have hNear_fin : {m : Qv.Q.S.κ |
      (Set.range (sep.M_B1 m).disc.framing ∩ Set.range (sep.M_B1 k).disc.framing).Nonempty}.Finite := by
    have hK_cpt : IsCompact (Set.range (sep.M_B1 k).disc.framing) :=
      isCompact_range (sep.M_B1 k).disc.framing.continuous
    have hLF := s2b_sep_MB1_lf sep
    choose U hUz hUfin using hLF
    obtain ⟨s, hs⟩ := hK_cpt.elim_nhds_subcover U (fun x _ => hUz x)
    refine (s.finite_toSet.biUnion fun x _ => hUfin x).subset ?_
    rintro m ⟨y, hy_m, hy_k⟩
    obtain ⟨x, hx_s, hy_Ux⟩ := Set.mem_iUnion₂.mp (hs.2 hy_k)
    exact Set.mem_biUnion hx_s ⟨y, hy_m, hy_Ux⟩
  let F_near : Finset Qv.Q.S.κ := hNear_fin.toFinset
  have hNot_near : ∀ m : Qv.Q.S.κ, m ∉ F_near →
      Disjoint (Set.range (sep.M_B1 k).disc.framing) (Set.range (sep.M_B1 m).disc.framing) := fun m hm => by
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyk, hym⟩
    exact hm (hNear_fin.mem_toFinset.mpr ⟨y, hym, hyk⟩)
  -- Per-`m` inner margin `r_m ∈ (0, 1/8]` from `sep.hM1_hit_inner` + `sep.hM1_pair`.
  have hMargin_ex : ∀ m : Qv.Q.S.κ, ∃ r_m : ℝ, 0 < r_m ∧ r_m ≤ 1 / 8 ∧
      ∀ (u v : ClosedD2), ((k, true), u) ≠ ((m, true), v) →
        (sep.M_B1 k).disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 - 2 * r_m ∧ ‖(v : Euc 2)‖ < 1 / 2 - 2 * r_m := by
    intro m
    obtain ⟨pair, _⟩ := sep.hM1_pair k m true
    let S_m : Set (ClosedD2 × ClosedD2) :=
      {p | ((k, true), p.1) ≠ ((m, true), p.2) ∧ (sep.M_B1 k).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
    let _ : Fintype S_m := pair.finite.fintype
    let gap (p : S_m) : ℝ := min ((1 / 2 - ‖(p.1.1 : Euc 2)‖) / 4) ((1 / 2 - ‖(p.1.2 : Euc 2)‖) / 4)
    have hgap_pos : ∀ p ∈ (Finset.univ : Finset S_m), 0 < gap p := fun p _ => by
      obtain ⟨h1, h2⟩ := sep.hM1_hit_inner k m true p.1.1 p.1.2 p.2.1 p.2.2
      exact lt_min (by linarith) (by linarith)
    let r_m : ℝ := Finset.univ.fold min (1 / 8 : ℝ) gap
    obtain ⟨hr0, hrle, hrmem⟩ := s31c_finset_fold_min_spec Finset.univ (1 / 8) gap (by norm_num) hgap_pos
    refine ⟨r_m, hr0, hrle, fun u v hne hEq => ?_⟩
    have hle := hrmem ⟨(u, v), hne, hEq⟩ (Finset.mem_univ _)
    have h1 : r_m ≤ (1 / 2 - ‖(u : Euc 2)‖) / 4 := hle.trans (min_le_left _ _)
    have h2 : r_m ≤ (1 / 2 - ‖(v : Euc 2)‖) / 4 := hle.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  choose r_m hrm_pos hrm_le hrm_spec using hMargin_ex
  let r_hit : ℝ := F_near.fold min (1 / 8 : ℝ) r_m
  obtain ⟨hr_pos, hr_le18, hr_mem⟩ :=
    s31c_finset_fold_min_spec F_near (1 / 8) r_m (by norm_num) (fun m _ => hrm_pos m)
  have hr_lt14 : r_hit < 1 / 4 := by linarith
  -- Per-`m ∈ F_near` offset threshold `ε_m > 0` for innerness, transversality, and half-radius pairing!
  have hEps_m : ∀ m ∈ F_near, ∃ ε_m : ℝ, 0 < ε_m ∧
      (∀ o : ClosedD2, 0 < ‖(o : Euc 2)‖ → ‖(o : Euc 2)‖ < ε_m →
        (∀ u v : ClosedD2, SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 - r_hit ∧ ‖(v : Euc 2)‖ < 1 / 2 ∧
          IsManifoldTransverseAt 4
            (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
            (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r (s32cSixthCapRadius η_fill) (v0Stage4Obs Qv)
          (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o) (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 |
            SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
            (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
    intro m hm
    have hrm_ge : r_hit ≤ r_m m := hr_mem m hm
    obtain ⟨A_raw, _⟩ := sep.hM1_pair k m true
    by_cases hmk : m = k
    · subst m
      let S0 : Set (ClosedD2 × ClosedD2) :=
        {p | p.1 ≠ p.2 ∧ (sep.M_B1 k).disc.core p.1 = (sep.M_B1 k).disc.core p.2}
      have hS0_eq : S0 = {p : ClosedD2 × ClosedD2 |
          ((k, true), p.1) ≠ ((k, true), p.2) ∧
          (sep.M_B1 k).disc.core p.1 = (sep.M_B1 k).disc.core p.2} := by
        ext ⟨u, v⟩; simp [S0]
      let A : SwarmV5.SwarmFilledPairing r (extra05_r1WhitRadius η_fill) (v0Stage4Obs Qv)
          (sep.M_B1 k).disc.core (sep.M_B1 k).disc.core S0
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (sep.M_B1 k).disc) (discCoreMap4D (sep.M_B1 k).disc) p.1.1 p.2.1) :=
        hS0_eq.symm ▸ A_raw
      have hint : ∀ x y : ClosedD2, x ≠ y → (sep.M_B1 k).disc.core x = (sep.M_B1 k).disc.core y →
          ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1 := fun x y hxy hEq => by
        obtain ⟨h1, h2⟩ := sep.hM1_hit_inner k k true x y (by simp [hxy]) hEq
        exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩
      have htr : ∀ x y : ClosedD2, x ≠ y → (sep.M_B1 k).disc.core x = (sep.M_B1 k).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (sep.M_B1 k).disc)
            (discCoreMap4D (sep.M_B1 k).disc) x.1 y.1 ≠ 0 := fun x y hxy hEq =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          ((discCoreMap4D_eq_core _ _).trans (hEq.trans (discCoreMap4D_eq_core _ _).symm))).mpr
          (sep.hM1_hit_transv k k true x y (by simp [hxy]) hEq)
      let S' : ClosedD2 → ClosedD2 → Set (ClosedD2 × ClosedD2) := fun v w =>
        {p | (p.1 ≠ p.2 ∨ v.1 ≠ w.1) ∧
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc v p.1 = SwarmV5.swarmDiscSlice (sep.M_B1 k).disc w p.2}
      let sgn' : ClosedD2 → ClosedD2 → ClosedD2 × ClosedD2 → ℤ := fun v w p =>
        manifoldTransverseSign4D P.orient
          (discOffsetCore4D (sep.M_B1 k).disc v.1) (discOffsetCore4D (sep.M_B1 k).disc w.1) p.1.1 p.2.1
      have hSlice_eq (v : ClosedD2) (u : ClosedD2) :
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc v u = discOffsetCore4D (sep.M_B1 k).disc v.1 u.1 :=
        ((sep.M_B1 k).disc.extMap_eq (u, v)).symm
      obtain ⟨ε_pair, hεp0, hpair⟩ :=
        s31c_offset_filled_pairing_of_half_close_correspondence (sep.M_B1 k).disc (sep.M_B1 k).disc
          P.continuous_r hZ_cl (s32c_r1Whit_eq_half_sixth η_fill) A S' sgn' (fun _ _ p => p.2.2)
          (fun τ hτ => by
            obtain ⟨ε_c, hεc0, _, hc⟩ := SwarmV5.swarm_self_disc_parallelOffset_signs_close P.orient τ hτ
              (sep.M_B1 k).disc hint htr A.finite
            refine ⟨ε_c, hεc0, fun v w hv hw => ?_⟩
            obtain ⟨e, he_sgn, he_dist⟩ := hc v.1 w.1 hv hw
            have hEqSet : {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v.1 ≠ w.1) ∧
                discOffsetCore4D (sep.M_B1 k).disc v.1 p.1.1 = discOffsetCore4D (sep.M_B1 k).disc w.1 p.2.1} = S' v w := by
              ext ⟨u₁, u₂⟩; simp only [S', mem_ofPred_eq, hSlice_eq]
            let eCast : {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v.1 ≠ w.1) ∧
                discOffsetCore4D (sep.M_B1 k).disc v.1 p.1.1 = discOffsetCore4D (sep.M_B1 k).disc w.1 p.2.1} ≃ S' v w :=
              { toFun := fun q => ⟨q.1, hEqSet ▸ q.2⟩
                invFun := fun q => ⟨q.1, hEqSet.symm ▸ q.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact ⟨e.trans eCast, fun p => he_sgn p, fun p => he_dist p⟩)
      obtain ⟨ε_cl, hεcl0, _, hcl⟩ :=
        SwarmV5.swarm_self_disc_parallelOffset_signs_close P.orient r_hit hr_pos
          (sep.M_B1 k).disc hint htr A.finite
      refine ⟨min ε_pair ε_cl, lt_min hεp0 hεcl0, fun o ho_pos ho_lt => ?_⟩
      have ho_ne : o.1 ≠ (0 : Euc 2) := norm_pos_iff.mp ho_pos
      let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      have hz0_norm : ‖(z0 : Euc 2)‖ = 0 := norm_zero
      have hCore_slice : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc z0 = (sep.M_B1 k).disc.core := by
        ext u; rfl
      have hS'_eq : S' o z0 = {p : ClosedD2 × ClosedD2 |
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 k).disc.core p.2} := by
        ext ⟨u, v⟩; simp [S', z0, ho_ne, hCore_slice]
      have hsgn'_eq : sgn' o z0 = fun p => manifoldTransverseSign4D P.orient
          (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
          (discCoreMap4D (sep.M_B1 k).disc) p.1.1 p.2.1 := rfl
      refine ⟨fun u v hEq => ?_, ?_⟩
      · obtain ⟨e, he_sgn, he_dist⟩ := hcl o.1 0 (ho_lt.trans_le (min_le_right _ _)) (by rw [norm_zero]; exact hεcl0)
        have hmem : (u, v) ∈ {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ o.1 ≠ (0 : Euc 2)) ∧
            discOffsetCore4D (sep.M_B1 k).disc o.1 p.1.1 = discOffsetCore4D (sep.M_B1 k).disc 0 p.2.1} := by
          refine ⟨Or.inr ho_ne, ?_⟩
          rw [← hSlice_eq o u, ← hSlice_eq z0 v, hCore_slice]; exact hEq
        let p0 := e.symm ⟨(u, v), hmem⟩
        have hep0 : (e p0).1 = (u, v) := congrArg Subtype.val (e.apply_symm_apply ⟨(u, v), hmem⟩)
        have hdist : dist (u, v) p0.1 < r_hit := by rw [← hep0]; exact he_dist p0
        have hd1 : ‖(u : Euc 2) - (p0.1.1 : Euc 2)‖ < r_hit := by
          simpa [Prod.dist_eq, Subtype.dist_eq, dist_eq_norm] using (max_lt_iff.mp hdist).1
        have hd2 : ‖(v : Euc 2) - (p0.1.2 : Euc 2)‖ < r_hit := by
          simpa [Prod.dist_eq, Subtype.dist_eq, dist_eq_norm] using (max_lt_iff.mp hdist).2
        obtain ⟨hp1, hp2⟩ := hrm_spec k p0.1.1 p0.1.2 (by simp [p0.2.1]) p0.2.2
        have hu_lt : ‖(u : Euc 2)‖ < 1 / 2 - r_hit := by
          have htri := norm_add_le ((u : Euc 2) - (p0.1.1 : Euc 2)) (p0.1.1 : Euc 2)
          rw [sub_add_cancel] at htri; linarith
        have hv_lt : ‖(v : Euc 2)‖ < 1 / 2 := by
          have htri := norm_add_le ((v : Euc 2) - (p0.1.2 : Euc 2)) (p0.1.2 : Euc 2)
          rw [sub_add_cancel] at htri; linarith
        have hsgn_ne : manifoldTransverseSign4D P.orient
            (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
            (discCoreMap4D (sep.M_B1 k).disc) u.1 v.1 ≠ 0 := by
          have h1 := he_sgn p0
          have h2 : (e p0).1.1.1 = u.1 := congrArg (fun q => q.1.1) hep0
          have h3 : (e p0).1.2.1 = v.1 := congrArg (fun q => q.2.1) hep0
          rw [h2, h3] at h1
          change manifoldTransverseSign4D P.orient (discOffsetCore4D (sep.M_B1 k).disc o.1)
            (discOffsetCore4D (sep.M_B1 k).disc 0) u.1 v.1 ≠ 0
          rw [h1]; exact htr p0.1.1 p0.1.2 p0.2.1 p0.2.2
        exact ⟨hu_lt, hv_lt, (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (((sep.M_B1 k).disc.extMap_eq (u, o)).trans (hEq.trans (discCoreMap4D_eq_core _ v).symm))).mp hsgn_ne⟩
      · obtain ⟨P_out⟩ := hpair o z0 (ho_lt.trans_le (min_le_left _ _)) (by rw [hz0_norm]; exact hεp0)
        rw [hCore_slice, hS'_eq, hsgn'_eq] at P_out
        exact ⟨P_out⟩
    · -- Distinct labels `m ≠ k`
      let S0 : Set (ClosedD2 × ClosedD2) :=
        {p | (sep.M_B1 k).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
      have hS0_eq : S0 = {p : ClosedD2 × ClosedD2 |
          ((k, true), p.1) ≠ ((m, true), p.2) ∧
          (sep.M_B1 k).disc.core p.1 = (sep.M_B1 m).disc.core p.2} := by
        ext ⟨u, v⟩; simp [S0, Ne.symm hmk]
      let A : SwarmV5.SwarmFilledPairing r (extra05_r1WhitRadius η_fill) (v0Stage4Obs Qv)
          (sep.M_B1 k).disc.core (sep.M_B1 m).disc.core S0
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (sep.M_B1 k).disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1) :=
        hS0_eq.symm ▸ A_raw
      have hint : ∀ x y : ClosedD2, (sep.M_B1 k).disc.core x = (sep.M_B1 m).disc.core y →
          ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1 := fun x y hEq => by
        obtain ⟨h1, h2⟩ := sep.hM1_hit_inner k m true x y (by simp [Ne.symm hmk]) hEq
        exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩
      have htr : ∀ x y : ClosedD2, (sep.M_B1 k).disc.core x = (sep.M_B1 m).disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D (sep.M_B1 k).disc)
            (discCoreMap4D (sep.M_B1 m).disc) x.1 y.1 ≠ 0 := fun x y hEq =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          ((discCoreMap4D_eq_core _ _).trans (hEq.trans (discCoreMap4D_eq_core _ _).symm))).mpr
          (sep.hM1_hit_transv k m true x y (by simp [Ne.symm hmk]) hEq)
      let S' : ClosedD2 → ClosedD2 → Set (ClosedD2 × ClosedD2) := fun v w =>
        {p | SwarmV5.swarmDiscSlice (sep.M_B1 k).disc v p.1 = SwarmV5.swarmDiscSlice (sep.M_B1 m).disc w p.2}
      let sgn' : ClosedD2 → ClosedD2 → ClosedD2 × ClosedD2 → ℤ := fun v w p =>
        manifoldTransverseSign4D P.orient
          (discOffsetCore4D (sep.M_B1 k).disc v.1) (discOffsetCore4D (sep.M_B1 m).disc w.1) p.1.1 p.2.1
      have hSlice_k (v : ClosedD2) (u : ClosedD2) :
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc v u = discOffsetCore4D (sep.M_B1 k).disc v.1 u.1 :=
        ((sep.M_B1 k).disc.extMap_eq (u, v)).symm
      have hSlice_m (w : ClosedD2) (u : ClosedD2) :
          SwarmV5.swarmDiscSlice (sep.M_B1 m).disc w u = discOffsetCore4D (sep.M_B1 m).disc w.1 u.1 :=
        ((sep.M_B1 m).disc.extMap_eq (u, w)).symm
      obtain ⟨ε_pair, hεp0, hpair⟩ :=
        s31c_offset_filled_pairing_of_half_close_correspondence (sep.M_B1 k).disc (sep.M_B1 m).disc
          P.continuous_r hZ_cl (s32c_r1Whit_eq_half_sixth η_fill) A S' sgn' (fun _ _ p => p.2)
          (fun τ hτ => by
            obtain ⟨ε_c, hεc0, _, hc⟩ := SwarmV5.swarm_distinct_disc_parallelOffset_signs_close P.orient τ hτ
              (sep.M_B1 k).disc (sep.M_B1 m).disc hint htr A.finite
            refine ⟨ε_c, hεc0, fun v w hv hw => ?_⟩
            obtain ⟨e, he_sgn, he_dist⟩ := hc v.1 w.1 hv hw
            have hEqSet : {p : ClosedD2 × ClosedD2 |
                discOffsetCore4D (sep.M_B1 k).disc v.1 p.1.1 = discOffsetCore4D (sep.M_B1 m).disc w.1 p.2.1} = S' v w := by
              ext ⟨u₁, u₂⟩; simp only [S', mem_ofPred_eq, hSlice_k, hSlice_m]
            let eCast : {p : ClosedD2 × ClosedD2 |
                discOffsetCore4D (sep.M_B1 k).disc v.1 p.1.1 = discOffsetCore4D (sep.M_B1 m).disc w.1 p.2.1} ≃ S' v w :=
              { toFun := fun q => ⟨q.1, hEqSet ▸ q.2⟩
                invFun := fun q => ⟨q.1, hEqSet.symm ▸ q.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact ⟨e.trans eCast, fun p => he_sgn p, fun p => he_dist p⟩)
      obtain ⟨ε_cl, hεcl0, _, hcl⟩ :=
        SwarmV5.swarm_distinct_disc_parallelOffset_signs_close P.orient r_hit hr_pos
          (sep.M_B1 k).disc (sep.M_B1 m).disc hint htr A.finite
      refine ⟨min ε_pair ε_cl, lt_min hεp0 hεcl0, fun o _ ho_lt => ?_⟩
      let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
      have hz0_norm : ‖(z0 : Euc 2)‖ = 0 := norm_zero
      have hCore_slice : SwarmV5.swarmDiscSlice (sep.M_B1 m).disc z0 = (sep.M_B1 m).disc.core := by
        ext u; rfl
      have hS'_eq : S' o z0 = {p : ClosedD2 × ClosedD2 |
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 m).disc.core p.2} := by
        ext ⟨u, v⟩; simp [S', hCore_slice]
      have hsgn'_eq : sgn' o z0 = fun p => manifoldTransverseSign4D P.orient
          (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
          (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1 := rfl
      refine ⟨fun u v hEq => ?_, ?_⟩
      · obtain ⟨e, he_sgn, he_dist⟩ := hcl o.1 0 (ho_lt.trans_le (min_le_right _ _)) (by rw [norm_zero]; exact hεcl0)
        have hmem : (u, v) ∈ {p : ClosedD2 × ClosedD2 |
            discOffsetCore4D (sep.M_B1 k).disc o.1 p.1.1 = discOffsetCore4D (sep.M_B1 m).disc 0 p.2.1} := by
          change discOffsetCore4D (sep.M_B1 k).disc o.1 u.1 = discOffsetCore4D (sep.M_B1 m).disc 0 v.1
          rw [← hSlice_k o u, ← hSlice_m z0 v, hCore_slice]; exact hEq
        let p0 := e.symm ⟨(u, v), hmem⟩
        have hep0 : (e p0).1 = (u, v) := congrArg Subtype.val (e.apply_symm_apply ⟨(u, v), hmem⟩)
        have hdist : dist (u, v) p0.1 < r_hit := by rw [← hep0]; exact he_dist p0
        have hd1 : ‖(u : Euc 2) - (p0.1.1 : Euc 2)‖ < r_hit := by
          simpa [Prod.dist_eq, Subtype.dist_eq, dist_eq_norm] using (max_lt_iff.mp hdist).1
        have hd2 : ‖(v : Euc 2) - (p0.1.2 : Euc 2)‖ < r_hit := by
          simpa [Prod.dist_eq, Subtype.dist_eq, dist_eq_norm] using (max_lt_iff.mp hdist).2
        obtain ⟨hp1, hp2⟩ := hrm_spec m p0.1.1 p0.1.2 (by simp [Ne.symm hmk]) p0.2
        have hu_lt : ‖(u : Euc 2)‖ < 1 / 2 - r_hit := by
          have htri := norm_add_le ((u : Euc 2) - (p0.1.1 : Euc 2)) (p0.1.1 : Euc 2)
          rw [sub_add_cancel] at htri; linarith
        have hv_lt : ‖(v : Euc 2)‖ < 1 / 2 := by
          have htri := norm_add_le ((v : Euc 2) - (p0.1.2 : Euc 2)) (p0.1.2 : Euc 2)
          rw [sub_add_cancel] at htri; linarith
        have hsgn_ne : manifoldTransverseSign4D P.orient
            (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
            (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 ≠ 0 := by
          have h1 := he_sgn p0
          have h2 : (e p0).1.1.1 = u.1 := congrArg (fun q => q.1.1) hep0
          have h3 : (e p0).1.2.1 = v.1 := congrArg (fun q => q.2.1) hep0
          rw [h2, h3] at h1
          change manifoldTransverseSign4D P.orient (discOffsetCore4D (sep.M_B1 k).disc o.1)
            (discOffsetCore4D (sep.M_B1 m).disc 0) u.1 v.1 ≠ 0
          rw [h1]; exact htr p0.1.1 p0.1.2 p0.2
        exact ⟨hu_lt, hv_lt, (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (((sep.M_B1 k).disc.extMap_eq (u, o)).trans (hEq.trans (discCoreMap4D_eq_core _ v).symm))).mp hsgn_ne⟩
      · obtain ⟨P_out⟩ := hpair o z0 (ho_lt.trans_le (min_le_left _ _)) (by rw [hz0_norm]; exact hεp0)
        rw [hCore_slice, hS'_eq, hsgn'_eq] at P_out
        exact ⟨P_out⟩
  -- `v0Stage4Obs Qv` clearance threshold `ε_obs > 0` on `{‖u‖ ≤ 1/2 - r_hit}`.
  have hEps_obs : ∃ ε_obs : ℝ, 0 < ε_obs ∧
      ∀ o : ClosedD2, ‖(o : Euc 2)‖ < ε_obs →
        Disjoint (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o ''
          {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r_hit}) (v0Stage4Obs Qv) := by
    let K_u : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r_hit}
    have hKu_cpt : IsCompact K_u := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    have hSlice : K_u ×ˢ ({z0} : Set ClosedD2) ⊆ (sep.M_B1 k).disc.framing ⁻¹' (v0Stage4Obs Qv)ᶜ := by
      rintro ⟨u, o⟩ ⟨hu, ho⟩
      rcases Set.mem_singleton_iff.mp ho with rfl
      change ‖(u : Euc 2)‖ ≤ 1 / 2 - r_hit at hu
      exact Set.disjoint_left.mp (sep.hMB1_inner_clear_v0Stage4Obs k)
        ⟨u, lt_of_le_of_lt hu (by linarith), rfl⟩
    obtain ⟨U_u, U_o, _, hUo_open, hKu_sub, hz0_Uo, hProd⟩ :=
      generalized_tube_lemma hKu_cpt isCompact_singleton
        (hZ_cl.isOpen_compl.preimage (sep.M_B1 k).disc.framing.continuous) hSlice
    obtain ⟨ε_obs, hεobs_pos, hεobs_sub⟩ := Metric.isOpen_iff.mp hUo_open z0 (hz0_Uo rfl)
    refine ⟨ε_obs, hεobs_pos, fun o ho => ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
    have ho_U : o ∈ U_o := hεobs_sub (by simpa [Metric.mem_ball, Subtype.dist_eq, z0] using ho)
    exact hProd (Set.mk_mem_prod (hKu_sub hu) ho_U)
  obtain ⟨ε_obs, hεobs_pos, hObs_ok⟩ := hEps_obs
  let ε_fn (m : Qv.Q.S.κ) : ℝ := if hm : m ∈ F_near then Classical.choose (hEps_m m hm) else 1
  have hεfn_pos : ∀ m ∈ F_near, 0 < ε_fn m := fun m hm => by
    simp only [ε_fn, hm, ↓reduceDIte]; exact (Classical.choose_spec (hEps_m m hm)).1
  let ε_sheet : ℝ := F_near.fold min (min (1 / 4 : ℝ) ε_obs) ε_fn
  obtain ⟨hεs_pos, hεs_base, hεs_mem⟩ :=
    s31c_finset_fold_min_spec F_near (min (1 / 4) ε_obs) ε_fn (lt_min (by norm_num) hεobs_pos) hεfn_pos
  have hεs_le14 : ε_sheet ≤ 1 / 4 := hεs_base.trans (min_le_left _ _)
  have hεs_le_obs : ε_sheet ≤ ε_obs := hεs_base.trans (min_le_right _ _)
  exact ⟨{
    r_hit := r_hit
    ε_sheet := ε_sheet
    hr_pos := hr_pos
    hr_lt := hr_lt14
    hε_pos := hεs_pos
    hε_le := hεs_le14
    hSlice_clear_obs := fun o ho => hObs_ok o (ho.trans_le hεs_le_obs)
    hSlice_hit_inner := fun m o ho0 ho u v hEq => by
      by_cases hm : m ∈ F_near
      · have hle : ε_sheet ≤ Classical.choose (hEps_m m hm) := by
          have h := hεs_mem m hm; simp only [ε_fn, hm, ↓reduceDIte] at h; exact h
        have h := ((Classical.choose_spec (hEps_m m hm)).2 o ho0 (ho.trans_le hle)).1 u v hEq
        exact ⟨h.1, h.2.1⟩
      · exfalso
        exact Set.disjoint_left.mp (hNot_near m hm) ⟨(u, o), rfl⟩ ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
    hSlice_hit_transv := fun m o ho0 ho u v hEq => by
      by_cases hm : m ∈ F_near
      · have hle : ε_sheet ≤ Classical.choose (hEps_m m hm) := by
          have h := hεs_mem m hm; simp only [ε_fn, hm, ↓reduceDIte] at h; exact h
        exact (((Classical.choose_spec (hEps_m m hm)).2 o ho0 (ho.trans_le hle)).1 u v hEq).2.2
      · exfalso
        exact Set.disjoint_left.mp (hNot_near m hm) ⟨(u, o), rfl⟩ ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
    hSlice_pair := fun m o ho0 ho => by
      by_cases hm : m ∈ F_near
      · have hle : ε_sheet ≤ Classical.choose (hEps_m m hm) := by
          have h := hεs_mem m hm; simp only [ε_fn, hm, ↓reduceDIte] at h; exact h
        exact ((Classical.choose_spec (hEps_m m hm)).2 o ho0 (ho.trans_le hle)).2
      · refine s31c_empty_filledPairing (Set.eq_empty_iff_forall_notMem.mpr fun ⟨u, v⟩ hEq => ?_)
        exact Set.disjoint_left.mp (hNot_near m hm) ⟨(u, o), rfl⟩ ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
  }⟩

end S31CSheetPairingThresh

/-! ## Section 2: Joint Smoothness of `s31cLocalChartPush`, Open Local Inverse & Shifted Base-Graph Pullback -/

section S31CShiftedBaseGraphPullback

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

/-- Joint `C^∞` smoothness of `(δ, z) ↦ s31cLocalChartPush C χ δ (F₀ z)` on
`Ioo (-1/32) (1/32) ×ˢ U_F0`. -/
lemma s31c_localChartPush_joint_contMDiff
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {χ : Euc4 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_out : ∀ z : Euc4, 3 ≤ ‖z‖ → χ z = 0)
    {F₀ : Euc4 → M} {U_F0 : Set Euc4} (hUF0_open : IsOpen U_F0)
    (hF0_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ U_F0) :
    ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
      (fun p : ℝ × Euc4 => s31cLocalChartPush C χ p.1 (F₀ p.2))
      (Set.Ioo (-(1 / 32 : ℝ)) (1 / 32) ×ˢ U_F0) := by
  have hK3_cl : IsClosed (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :=
    ((isCompact_closedBall (0 : Euc4) 3).image_of_continuousOn
      ((C.scaledEmbed_continuousOn hR.le).mono (Metric.closedBall_subset_closedBall (by norm_num)))).isClosed
  have hU35_open : IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)) :=
    v0Chart_isOpen_scaledEmbed_ball C (by norm_num) (by nlinarith [C.scale_pos])
  intro ⟨δ₀, z₀⟩ ⟨hδ₀, hz₀⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hF0_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ z₀ :=
    hF0_cd.contMDiffAt (hUF0_open.mem_nhds hz₀)
  have hSnd_at : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun p : ℝ × Euc4 => F₀ p.2) (δ₀, z₀) :=
    hF0_at.comp (δ₀, z₀) contDiff_snd.contMDiff.contMDiffAt
  by_cases hx : F₀ z₀ ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)
  · rcases hx with ⟨w₀, hw₀, hw₀_eq⟩
    have hnhds : (fun p : ℝ × Euc4 => F₀ p.2) ⁻¹' (C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)) ∈ 𝓝 (δ₀, z₀) :=
      hSnd_at.continuousAt.preimage_mem_nhds (hU35_open.mem_nhds ⟨w₀, hw₀, hw₀_eq⟩)
    have hUn_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (v0ChartUnscale C) (F₀ z₀) := by
      have hsrc : F₀ z₀ ∈ C.e.source := by
        rw [← hw₀_eq]
        refine C.e.map_target (C.closedBall_subset_target ?_)
        rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [mem_ball_zero_iff.mp hw₀, C.scale_pos]
      have he := (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
        (C.e.open_source.mem_nhds hsrc)
      exact (((contDiff_id.sub contDiff_const).const_smul C.scale⁻¹).contMDiff.contMDiffAt).comp _ he
    have hUnF_md : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
        (v0ChartUnscale C ∘ fun p : ℝ × Euc4 => F₀ p.2) (δ₀, z₀) :=
      hUn_at.comp (δ₀, z₀) hSnd_at
    have hUnF_cd : ContDiffAt ℝ ∞ (fun p : ℝ × Euc4 => v0ChartUnscale C (F₀ p.2)) (δ₀, z₀) :=
      contMDiffAt_iff_contDiffAt.mp hUnF_md
    have hsc_sm : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
        (fun p : ℝ × Euc4 => s31cLocalScale1 χ p.1 (v0ChartUnscale C (F₀ p.2))) (δ₀, z₀) :=
      ((contDiff_s31cLocalScale1_joint hχ_cd).contDiffAt.comp (δ₀, z₀)
        (contDiffAt_fst.prodMk hUnF_cd)).contMDiffAt
    have hw₀4 : w₀ ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (7 / 2 : ℝ) ≤ 4) hw₀)
    have hval_b4 : s31cLocalScale1 χ δ₀ (v0ChartUnscale C (F₀ z₀)) ∈ Metric.ball (0 : Euc4) 4 := by
      rw [← hw₀_eq, v0ChartUnscale_scaledEmbed C hR.le hw₀4, mem_ball_zero_iff]
      have hsq : ‖s31cLocalScale1 χ δ₀ w₀‖ ^ 2 < 4 ^ 2 := by
        rw [v0_euc4_norm_sq_split, s31cLocalScale1_fst, s31cLocalScale1_snd, norm_smul, Real.norm_eq_abs]
        have h1 : |1 - δ₀ * χ w₀| ≤ 33 / 32 := by
          rw [abs_le]
          obtain ⟨hc0, hc1⟩ := hχ_bd w₀
          rcases hδ₀ with ⟨hd1, hd2⟩
          constructor <;> nlinarith
        have hsq_c : |1 - δ₀ * χ w₀| ^ 2 ≤ (33 / 32 : ℝ) ^ 2 := by nlinarith [abs_nonneg (1 - δ₀ * χ w₀)]
        have hw_sq := v0_euc4_norm_sq_split w₀
        have hw_lt : ‖w₀‖ < 7 / 2 := mem_ball_zero_iff.mp hw₀
        have h1_nn : 0 ≤ ‖euc4FstCLM w₀‖ ^ 2 := sq_nonneg _
        have h2_nn : 0 ≤ ‖euc4SndCLM w₀‖ ^ 2 := sq_nonneg _
        have hmul : (|1 - δ₀ * χ w₀| * ‖euc4FstCLM w₀‖) ^ 2 ≤ (33 / 32 : ℝ) ^ 2 * ‖euc4FstCLM w₀‖ ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq_c h1_nn
        nlinarith [norm_nonneg w₀]
      nlinarith [norm_nonneg (s31cLocalScale1 χ δ₀ w₀)]
    have hC_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed
        (s31cLocalScale1 χ δ₀ (v0ChartUnscale C (F₀ z₀))) :=
      (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hval_b4)
    have hcomp_sm := hC_sm.comp (δ₀, z₀) hsc_sm
    refine hcomp_sm.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with p ⟨w, hw35, hwEq⟩
    dsimp only at hwEq
    have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (7 / 2 : ℝ) ≤ 4) hw35)
    change s31cLocalChartPush C χ p.1 (F₀ p.2) = C.scaledEmbed (s31cLocalScale1 χ p.1 (v0ChartUnscale C (F₀ p.2)))
    rw [← hwEq, s31cLocalChartPush_scaledEmbed C hR χ p.1 hw4, v0ChartUnscale_scaledEmbed C hR.le hw4]
  · have hnot3 : F₀ z₀ ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
      hx (Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 7 / 2)) h3)
    have hnhds : (fun p : ℝ × Euc4 => F₀ p.2) ⁻¹' (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3)ᶜ ∈ 𝓝 (δ₀, z₀) :=
      hSnd_at.continuousAt.preimage_mem_nhds (hK3_cl.isOpen_compl.mem_nhds hnot3)
    refine hSnd_at.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with p hp
    exact s31cLocalChartPush_eq_self_outside C χ hχ_out p.1 hp

/-- Smooth inverse `F₀_inv` on the open image `F₀ '' U` of an injective regular `F₀ : Euc4 → M`. -/
lemma s31c_exists_open_localInv
    {F₀ : Euc4 → M} {U : Set Euc4} (hU_open : IsOpen U)
    (hF0_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ U)
    (hF0_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z))
    (hF0_inj : Set.InjOn F₀ U) :
    ∃ F₀_inv : M → Euc4,
      IsOpen (F₀ '' U) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀_inv (F₀ '' U) ∧
      (∀ z ∈ U, F₀_inv (F₀ z) = z) ∧
      (∀ x ∈ F₀ '' U, F₀ (F₀_inv x) = x) := by
  classical
  have hOpen : IsOpen (F₀ '' U) := (s31c_isOpen_image_and_locInj_of_bij_fderiv hU_open hF0_cd hF0_bij).1
  let F₀_inv : M → Euc4 := fun x => if hx : x ∈ F₀ '' U then Classical.choose hx else 0
  have hLeft : ∀ z ∈ U, F₀_inv (F₀ z) = z := fun z hz => by
    have hmem : F₀ z ∈ F₀ '' U := ⟨z, hz, rfl⟩
    simp only [F₀_inv, hmem, ↓reduceDIte]
    exact hF0_inj (Classical.choose_spec hmem).1 hz (Classical.choose_spec hmem).2
  have hRight : ∀ x ∈ F₀ '' U, F₀ (F₀_inv x) = x := fun x hx => by
    simp only [F₀_inv, hx, ↓reduceDIte]; exact (Classical.choose_spec hx).2
  refine ⟨F₀_inv, hOpen, fun x hx => ?_, hLeft, hRight⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases hx with ⟨z, hz, rfl⟩
  let e := chartAt Euc4 (F₀ z)
  have hsrc : F₀ z ∈ e.source := mem_chart_source Euc4 (F₀ z)
  have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F₀ z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F₀ z)) hsrc
  have hcomp_cd : ContDiffAt ℝ ∞ (e ∘ F₀) z :=
    contMDiffAt_iff_contDiffAt.mp (he_at.comp z (hF0_cd.contMDiffAt (hU_open.mem_nhds hz)))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F₀) z).toLinearMap (hF0_bij z hz)).toContinuousLinearEquiv
  have hL : HasFDerivAt (e ∘ F₀) (L : Euc4 →L[ℝ] Euc4) z := by
    have hEq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F₀) z := ContinuousLinearMap.ext fun _ => rfl
    rw [hEq]; exact (hcomp_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hcomp_cd.toOpenPartialHomeomorph (e ∘ F₀) hL (by simp)
  have hz_src : z ∈ ph.source := hcomp_cd.mem_toOpenPartialHomeomorph_source hL (by simp)
  have hph_coe : ∀ w, ph w = e (F₀ w) := fun w =>
    congrFun (hcomp_cd.toOpenPartialHomeomorph_coe hL (by simp)) w
  have hsymm_cd : ContDiffAt ℝ ∞ ph.symm (e (F₀ z)) :=
    hcomp_cd.to_localInverse hL (by simp)
  have hloc_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ph.symm ∘ e) (F₀ z) :=
    hsymm_cd.contMDiffAt.comp (F₀ z) he_at
  refine hloc_sm.congr_of_eventuallyEq ?_
  have hW_open : IsOpen (U ∩ ph.source ∩ F₀ ⁻¹' e.source) :=
    (hF0_cd.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
      (hU_open.inter ph.open_source) e.open_source
  have hFW_open : IsOpen (F₀ '' (U ∩ ph.source ∩ F₀ ⁻¹' e.source)) :=
    (s31c_isOpen_image_and_locInj_of_bij_fderiv hW_open
      (hF0_cd.mono (Set.inter_subset_left.trans Set.inter_subset_left))
      (fun w hw => hF0_bij w hw.1.1)).1
  filter_upwards [hFW_open.mem_nhds ⟨z, ⟨⟨hz, hz_src⟩, hsrc⟩, rfl⟩] with y hy
  rcases hy with ⟨w, ⟨⟨hwU, hw_ph⟩, _⟩, rfl⟩
  rw [hLeft w hwU]
  change w = ph.symm (e (F₀ w))
  rw [← hph_coe w, ph.left_inv hw_ph]

set_option maxHeartbeats 800000 in
/-- **Shifted Base-Graph Pullback Threshold (`s31c_exists_shifted_baseGraph_thresh`)**:
Given an injective regular base chart `F₀ : Euc4 → M` on open `U_F0 ⊇ A_ret × closedBall 0 (1 + 2 * ε_1)`
whose intersection with closed `S_neck` is the exact vertical fiber `{u = x₀}`, produces `δ_graph > 0`
such that for EVERY `δ ∈ [0, δ_graph]` and EVERY `Ψ_δ : SmoothDiffeo4D M` matching
`s31cLocalChartPush C χ δ`, there exist globally smooth `a_δ : Euc 2 → Euc 2` (`‖a_δ v - x₀‖ ≤ r_lim`)
and a global `SmoothEucDiffeo 2` `V_δ` (`V_δ.symm '' closedBall 0 (1 + ε_1) ⊆ closedBall 0 (1 + 3*ε_1/2)`)
straightening `Ψ_δ '' S_neck` inside `F₀ '' (A_ret × closedBall 0 (1 + ε_1))` to the EXACT graph `u = a_δ v`! -/
theorem s31c_exists_shifted_baseGraph_thresh
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {χ : Euc4 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_out : ∀ z : Euc4, 3 ≤ ‖z‖ → χ z = 0)
    {F₀ : Euc4 → M} {U_F0 : Set Euc4} (hUF0_open : IsOpen U_F0)
    (hF0_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ U_F0)
    (hF0_bij : ∀ z ∈ U_F0, Function.Bijective (fderiv ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z))
    (hF0_inj : Set.InjOn F₀ U_F0)
    {A_ret : Set (Euc 2)} (hAret_cpt : IsCompact A_ret)
    {x₀ : Euc 2} {δ₀ ε_1 r_lim : ℝ}
    (hδ₀_pos : 0 < δ₀) (hε1_pos : 0 < ε_1) (hrlim_pos : 0 < r_lim)
    (hBox_sub : Metric.closedBall x₀ (2 * δ₀) ⊆ A_ret)
    (hSlab_sub : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_1)) ⊆ U_F0)
    {S_neck : Set M} (hSneck_cl : IsClosed S_neck)
    (hGraph_F0 : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_1 →
      (F₀ (euc2ProdToEuc4 (u, v)) ∈ S_neck ↔ u = x₀)) :
    ∃ δ_graph : ℝ, 0 < δ_graph ∧ δ_graph ≤ 1 / 64 ∧
      ∀ (δ : ℝ), 0 ≤ δ → δ ≤ δ_graph →
        ∀ (Ψ_δ : SmoothDiffeo4D M), (∀ x, Ψ_δ x = s31cLocalChartPush C χ δ x) →
          ∃ (a_δ : Euc 2 → Euc 2) (V_δ : SmoothEucDiffeo 2),
            ContDiff ℝ ∞ a_δ ∧
            (∀ v : Euc 2, ‖a_δ v - x₀‖ ≤ r_lim) ∧
            (∀ v : Euc 2, ‖v‖ ≤ 1 + ε_1 → ‖V_δ.toEquiv.symm v‖ ≤ 1 + (3 / 2) * ε_1) ∧
            (∀ v : Euc 2, ‖v‖ ≤ 1 + ε_1 →
              F₀ (euc2ProdToEuc4 (a_δ v, v)) = Ψ_δ (F₀ (euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v)))) ∧
            (∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_1 →
              (F₀ (euc2ProdToEuc4 (u, v)) ∈ Ψ_δ '' S_neck ↔ u = a_δ v)) := by
  classical
  obtain ⟨F₀_inv, hVF0_open, hF0inv_cd, hF0_left, hF0_right⟩ :=
    s31c_exists_open_localInv hUF0_open hF0_cd hF0_bij hF0_inj
  have hx₀_A : x₀ ∈ A_ret := hBox_sub (mem_closedBall_self (by linarith))
  -- Step 1: Joint smooth pullback `H(δ, z) := F₀_inv (s31cLocalChartPush C χ δ (F₀ z))` near `{0} × K_slab`.
  let K_slab : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_1))
  have hKslab_cpt : IsCompact K_slab :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε_1))).image euc2ProdToEuc4CLM.continuous
  have hP_sm : ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
      (fun p : ℝ × Euc4 => s31cLocalChartPush C χ p.1 (F₀ p.2))
      (Set.Ioo (-(1 / 32 : ℝ)) (1 / 32) ×ˢ U_F0) :=
    s31c_localChartPush_joint_contMDiff C hR hχ_cd hχ_bd hχ_out hUF0_open hF0_cd
  have hP_open : IsOpen ((Set.Ioo (-(1 / 32 : ℝ)) (1 / 32) ×ˢ U_F0) ∩
      (fun p : ℝ × Euc4 => s31cLocalChartPush C χ p.1 (F₀ p.2)) ⁻¹' (F₀ '' U_F0)) :=
    hP_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod hUF0_open) hVF0_open
  have hSlice0 : ({(0 : ℝ)} : Set ℝ) ×ˢ K_slab ⊆ (Set.Ioo (-(1 / 32 : ℝ)) (1 / 32) ×ˢ U_F0) ∩
      (fun p : ℝ × Euc4 => s31cLocalChartPush C χ p.1 (F₀ p.2)) ⁻¹' (F₀ '' U_F0) := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    rcases Set.mem_singleton_iff.mp ht with rfl
    refine ⟨⟨⟨by norm_num, by norm_num⟩, hSlab_sub hz⟩, ?_⟩
    change s31cLocalChartPush C χ 0 (F₀ z) ∈ F₀ '' U_F0
    rw [s31cLocalChartPush_zero]; exact ⟨z, hSlab_sub hz, rfl⟩
  obtain ⟨U_δ, W_1, hUδ_open, hW1_open, h0_Uδ, hKslab_W1, hProd1⟩ :=
    generalized_tube_lemma isCompact_singleton hKslab_cpt hP_open hSlice0
  obtain ⟨δ_1_raw, hδ1raw_pos, hδ1raw_sub⟩ := Metric.isOpen_iff.mp hUδ_open 0 (h0_Uδ rfl)
  let δ_1 : ℝ := min (1 / 64) (δ_1_raw / 2)
  have hδ1_pos : 0 < δ_1 := lt_min (by norm_num) (half_pos hδ1raw_pos)
  have hδ1_le64 : δ_1 ≤ 1 / 64 := min_le_left _ _
  have hIoo_sub : Set.Ioo (-δ_1) δ_1 ⊆ U_δ := fun t ht => hδ1raw_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hle : δ_1 ≤ δ_1_raw / 2 := min_le_right _ _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  let H : ℝ × Euc4 → Euc4 := fun p => F₀_inv (s31cLocalChartPush C χ p.1 (F₀ p.2))
  have hH_cd : ContDiffOn ℝ ∞ H (Set.Ioo (-δ_1) δ_1 ×ˢ W_1) := fun p hp => by
    have hp1 := hProd1 (Set.mk_mem_prod (hIoo_sub hp.1) hp.2)
    have hP_at := hP_sm.contMDiffAt ((isOpen_Ioo.prod hUF0_open).mem_nhds hp1.1)
    have hInv_at := hF0inv_cd.contMDiffAt (hVF0_open.mem_nhds hp1.2)
    exact (contMDiffAt_iff_contDiffAt.mp (hInv_at.comp p hP_at)).contDiffWithinAt
  have hH_zero : ∀ z ∈ W_1, H (0, z) = z := fun z hz => by
    have hzU : z ∈ U_F0 := (hProd1 (Set.mk_mem_prod (h0_Uδ rfl) hz)).1.2
    change F₀_inv (s31cLocalChartPush C χ 0 (F₀ z)) = z
    rw [s31cLocalChartPush_zero, hF0_left z hzU]
  -- Step 2: Cutoff `β` on `Euc 2` (`= 1` on `closedBall 0 (1 + 3*ε_1/2)`, `= 0` outside `ball 0 (1 + 7*ε_1/4)`).
  obtain ⟨β, hβ_cd, _, hβ_one, hβ_zero⟩ := exists_smooth_cutoff_between_compact_open
    (isCompact_closedBall (0 : Euc 2) (1 + (3 / 2) * ε_1))
    (Metric.isOpen_ball (x := (0 : Euc 2)) (ε := 1 + (7 / 4) * ε_1))
    (Metric.closedBall_subset_ball (by linarith))
  let g_V : ℝ × Euc 2 → Euc 2 := fun p =>
    β p.2 • (euc4SndCLM (H (p.1, euc2ProdToEuc4 (x₀, p.2))) - p.2)
  let g_U : ℝ × Euc 2 → Euc 2 := fun p =>
    β p.2 • (euc4FstCLM (H (p.1, euc2ProdToEuc4 (x₀, p.2))) - x₀)
  have hgv_cd : ContDiffOn ℝ ∞ g_V (Set.Ioo (-δ_1) δ_1 ×ˢ Set.univ) := fun ⟨t, w⟩ ⟨ht, _⟩ => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hw : ‖w‖ < 1 + (15 / 8) * ε_1
    · have hw_W1 : euc2ProdToEuc4 (x₀, w) ∈ W_1 :=
        hKslab_W1 ⟨(x₀, w), ⟨hx₀_A, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
      have hH_at : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => H (p.1, euc2ProdToEuc4 (x₀, p.2))) (t, w) :=
        (hH_cd.contDiffAt ((isOpen_Ioo.prod hW1_open).mem_nhds ⟨ht, hw_W1⟩)).comp (t, w)
          (contDiff_fst.prodMk (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_snd))).contDiffAt
      exact (hβ_cd.comp contDiff_snd).contDiffAt.smul ((euc4SndCLM.contDiff.contDiffAt.comp _ hH_at).sub contDiff_snd.contDiffAt)
    · push Not at hw
      refine (contDiffAt_const (c := (0 : Euc 2))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds
        (show 1 + (7 / 4) * ε_1 < ‖w‖ by linarith)] with q hq
      change 1 + (7 / 4) * ε_1 < ‖q.2‖ at hq
      have hnot : q.2 ∉ Metric.ball (0 : Euc 2) (1 + (7 / 4) * ε_1) := by
        rw [mem_ball_zero_iff]; linarith
      simp [g_V, hβ_zero q.2 hnot]
  have hgu_cd : ContDiffOn ℝ ∞ g_U (Set.Ioo (-δ_1) δ_1 ×ˢ Set.univ) := fun ⟨t, w⟩ ⟨ht, _⟩ => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hw : ‖w‖ < 1 + (15 / 8) * ε_1
    · have hw_W1 : euc2ProdToEuc4 (x₀, w) ∈ W_1 :=
        hKslab_W1 ⟨(x₀, w), ⟨hx₀_A, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
      have hH_at : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => H (p.1, euc2ProdToEuc4 (x₀, p.2))) (t, w) :=
        (hH_cd.contDiffAt ((isOpen_Ioo.prod hW1_open).mem_nhds ⟨ht, hw_W1⟩)).comp (t, w)
          (contDiff_fst.prodMk (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_snd))).contDiffAt
      exact (hβ_cd.comp contDiff_snd).contDiffAt.smul ((euc4FstCLM.contDiff.contDiffAt.comp _ hH_at).sub contDiffAt_const)
    · push Not at hw
      refine (contDiffAt_const (c := (0 : Euc 2))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds
        (show 1 + (7 / 4) * ε_1 < ‖w‖ by linarith)] with q hq
      change 1 + (7 / 4) * ε_1 < ‖q.2‖ at hq
      have hnot : q.2 ∉ Metric.ball (0 : Euc 2) (1 + (7 / 4) * ε_1) := by
        rw [mem_ball_zero_iff]; linarith
      simp [g_U, hβ_zero q.2 hnot]
  have hgv_zero : ∀ w : Euc 2, g_V (0, w) = 0 := fun w => by
    by_cases hw : ‖w‖ < 1 + (15 / 8) * ε_1
    · have hw_W1 : euc2ProdToEuc4 (x₀, w) ∈ W_1 :=
        hKslab_W1 ⟨(x₀, w), ⟨hx₀_A, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
      simp [g_V, hH_zero _ hw_W1, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    · push Not at hw
      have hnot : w ∉ Metric.ball (0 : Euc 2) (1 + (7 / 4) * ε_1) := by rw [mem_ball_zero_iff]; linarith
      simp [g_V, hβ_zero w hnot]
  have hgu_zero : ∀ w : Euc 2, g_U (0, w) = 0 := fun w => by
    by_cases hw : ‖w‖ < 1 + (15 / 8) * ε_1
    · have hw_W1 : euc2ProdToEuc4 (x₀, w) ∈ W_1 :=
        hKslab_W1 ⟨(x₀, w), ⟨hx₀_A, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
      simp [g_U, hH_zero _ hw_W1, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    · push Not at hw
      have hnot : w ∉ Metric.ball (0 : Euc 2) (1 + (7 / 4) * ε_1) := by rw [mem_ball_zero_iff]; linarith
      simp [g_U, hβ_zero w hnot]
  -- Bound `‖fderiv (g_V t) w‖ ≤ 1/2`, `‖g_V t w‖ ≤ ε_1 / 4`, `‖g_U t w‖ ≤ r_lim` for small `t` via tube lemma!
  let i2 : Euc 2 →L[ℝ] ℝ × Euc 2 := ContinuousLinearMap.inr ℝ ℝ (Euc 2)
  have hfd_eq (t : ℝ) (ht : t ∈ Set.Ioo (-δ_1) δ_1) (w : Euc 2) :
      fderiv ℝ (fun v => g_V (t, v)) w = (fderiv ℝ g_V (t, w)).comp i2 := by
    have h1 : HasFDerivAt (fun v : Euc 2 => (t, v)) i2 w :=
      (hasFDerivAt_const t w).prodMk (hasFDerivAt_id w)
    have h2 : HasFDerivAt g_V (fderiv ℝ g_V (t, w)) (t, w) :=
      ((hgv_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).differentiableAt (by simp)).hasFDerivAt
    exact (h2.comp w h1).fderiv
  have hfd_zero (w : Euc 2) : (fderiv ℝ g_V (0, w)).comp i2 = 0 := by
    rw [← hfd_eq 0 ⟨neg_lt_zero.mpr hδ1_pos, hδ1_pos⟩ w]
    have heq : (fun v : Euc 2 => g_V (0, v)) = fun _ => (0 : Euc 2) := funext hgv_zero
    rw [heq]; exact (hasFDerivAt_const (0 : Euc 2) w).fderiv
  have hOpen_bds : IsOpen ((Set.Ioo (-δ_1) δ_1 ×ˢ Set.univ) ∩
      {p : ℝ × Euc 2 | ‖(fderiv ℝ g_V p).comp i2‖ < 1 / 2 ∧ ‖g_V p‖ < ε_1 / 4 ∧ ‖g_U p‖ < r_lim}) := by
    have hfd_cont : ContinuousOn (fun p => ‖(fderiv ℝ g_V p).comp i2‖) (Set.Ioo (-δ_1) δ_1 ×ˢ Set.univ) :=
      ((ContinuousLinearMap.compL ℝ (Euc 2) (ℝ × Euc 2) (Euc 2)).flip i2).continuous.comp_continuousOn
        (hgv_cd.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by simp)) |>.norm
    have h1 := hfd_cont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (isOpen_Iio (a := (1 / 2 : ℝ)))
    have h2 := hgv_cd.continuousOn.norm.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (isOpen_Iio (a := ε_1 / 4))
    have h3 := hgu_cd.continuousOn.norm.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (isOpen_Iio (a := r_lim))
    have hEq : (Set.Ioo (-δ_1) δ_1 ×ˢ Set.univ) ∩
        {p | ‖(fderiv ℝ g_V p).comp i2‖ < 1 / 2 ∧ ‖g_V p‖ < ε_1 / 4 ∧ ‖g_U p‖ < r_lim} =
        ((Set.Ioo (-δ_1) δ_1 ×ˢ Set.univ) ∩ {p | ‖(fderiv ℝ g_V p).comp i2‖ < 1 / 2}) ∩
        (((Set.Ioo (-δ_1) δ_1 ×ˢ Set.univ) ∩ {p | ‖g_V p‖ < ε_1 / 4}) ∩
         ((Set.Ioo (-δ_1) δ_1 ×ˢ Set.univ) ∩ {p | ‖g_U p‖ < r_lim})) := by
      ext p; simp only [Set.mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hEq]; exact h1.inter (h2.inter h3)
  have hSlice_bds : ({(0 : ℝ)} : Set ℝ) ×ˢ Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_1) ⊆
      (Set.Ioo (-δ_1) δ_1 ×ˢ Set.univ) ∩
      {p : ℝ × Euc 2 | ‖(fderiv ℝ g_V p).comp i2‖ < 1 / 2 ∧ ‖g_V p‖ < ε_1 / 4 ∧ ‖g_U p‖ < r_lim} := by
    rintro ⟨t, w⟩ ⟨ht, _⟩
    rcases Set.mem_singleton_iff.mp ht with rfl
    refine ⟨⟨⟨neg_lt_zero.mpr hδ1_pos, hδ1_pos⟩, trivial⟩, ?_, ?_, ?_⟩
    · rw [hfd_zero w, norm_zero]; norm_num
    · rw [hgv_zero w, norm_zero]; positivity
    · rw [hgu_zero w, norm_zero]; exact hrlim_pos
  obtain ⟨U_δ2, _, hUδ2_open, _, h0_Uδ2, hB_sub, hProd2⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : Euc 2) (1 + (7 / 4) * ε_1))
      hOpen_bds hSlice_bds
  obtain ⟨δ_2_raw, hδ2raw_pos, hδ2raw_sub⟩ := Metric.isOpen_iff.mp hUδ2_open 0 (h0_Uδ2 rfl)
  let δ_2 : ℝ := min (δ_1 / 2) (δ_2_raw / 2)
  have hδ2_pos : 0 < δ_2 := lt_min (half_pos hδ1_pos) (half_pos hδ2raw_pos)
  -- Step 3: Two compact tube-lemma thresholds `δ_far, δ_near` for the `(→)` uniqueness direction!
  have hK3_cpt : IsCompact (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :=
    (isCompact_closedBall (0 : Euc4) 3).image_of_continuousOn
      ((C.scaledEmbed_continuousOn hR.le).mono (Metric.closedBall_subset_closedBall (by norm_num)))
  have hPush_cont : ContinuousOn (fun p : ℝ × M => s31cLocalChartPush C χ p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    s31cLocalChartPush_continuousOn_Icc C hR hχ_cd hχ_bd hχ_out
  have hTubePush : ∀ {A B : Set M}, IsCompact A → IsClosed B → Disjoint A B →
      ∃ δ_ab : ℝ, 0 < δ_ab ∧ δ_ab ≤ 1 / 2 ∧
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ_ab → Disjoint (s31cLocalChartPush C χ δ '' A) B := by
    intro A B hAcpt hBcl hAB
    have hLoc : ∀ a ∈ A, ∃ (δ_a : ℝ) (U_a : Set M), 0 < δ_a ∧ IsOpen U_a ∧ a ∈ U_a ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ δ_a → ∀ x ∈ U_a, s31cLocalChartPush C χ t x ∉ B := by
      intro a ha
      have haBc : a ∈ Bᶜ := Set.disjoint_left.mp hAB ha
      have hcw := hPush_cont (0, a) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
      rw [ContinuousWithinAt, s31cLocalChartPush_zero] at hcw
      have hpre : (fun p : ℝ × M => s31cLocalChartPush C χ p.1 p.2) ⁻¹' Bᶜ ∈
          𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.univ] (0, a) := hcw (hBcl.isOpen_compl.mem_nhds haBc)
      rw [mem_nhdsWithin] at hpre
      obtain ⟨W, hW_open, h0a_W, hW_sub⟩ := hpre
      rw [isOpen_prod_iff] at hW_open
      obtain ⟨Vt, Vx, hVt_open, hVx_open, h0_Vt, ha_Vx, hV_sub⟩ := hW_open 0 a h0a_W
      obtain ⟨δ_a, hδa_pos, hδa_sub⟩ := Metric.isOpen_iff.mp hVt_open 0 h0_Vt
      refine ⟨min (1 / 2) (δ_a / 2), Vx, lt_min (by norm_num) (half_pos hδa_pos), hVx_open, ha_Vx,
        fun t ht0 htle x hx => ?_⟩
      have ht_Vt : t ∈ Vt := hδa_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
        exact lt_of_le_of_lt (htle.trans (min_le_right _ _)) (half_lt_self hδa_pos))
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, (htle.trans (min_le_left _ _)).trans (by norm_num)⟩
      have hmem_in : (t, x) ∈ W ∩ (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
        ⟨hV_sub ⟨ht_Vt, hx⟩, ⟨ht_Icc, trivial⟩⟩
      exact hW_sub hmem_in
    choose δ_a U_a hδa_pos hUa_open ha_Ua hUa_ok using fun a : A => hLoc a.1 a.2
    obtain ⟨s, hs⟩ := hAcpt.elim_finite_subcover U_a hUa_open
      (fun a ha => Set.mem_iUnion.mpr ⟨⟨a, ha⟩, ha_Ua ⟨a, ha⟩⟩)
    let δ_ab : ℝ := s.fold min (1 / 2 : ℝ) δ_a
    obtain ⟨h0, hle, hmem⟩ := s31c_finset_fold_min_spec s (1 / 2) δ_a (by norm_num) (fun a _ => hδa_pos a)
    refine ⟨δ_ab, h0, hle, fun δ hδ0 hδle => ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨a, haA, rfl⟩
    obtain ⟨p, hp_s, ha_Up⟩ := Set.mem_iUnion₂.mp (hs haA)
    exact hUa_ok p δ hδ0 (hδle.trans (hmem p hp_s)) a ha_Up
  -- `K_far` & `K_S`
  let K_far : Set M := F₀ '' (euc2ProdToEuc4 '' ((A_ret \ Metric.ball x₀ δ₀) ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε_1)))
  have hKfar_cl : IsClosed K_far := by
    have hK_cpt : IsCompact (euc2ProdToEuc4 '' ((A_ret \ Metric.ball x₀ δ₀) ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε_1))) :=
      ((hAret_cpt.diff Metric.isOpen_ball).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    refine (hK_cpt.image_of_continuousOn (hF0_cd.continuousOn.mono ?_)).isClosed
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hSlab_sub ⟨(u, v), ⟨hu.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv])⟩, rfl⟩
  let K_S : Set M := S_neck ∩ (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3)
  have hKS_cpt : IsCompact K_S := hK3_cpt.of_isClosed_subset (hSneck_cl.inter hK3_cpt.isClosed) Set.inter_subset_right
  have hKS_disj_far : Disjoint K_S K_far := by
    rw [Set.disjoint_left]
    rintro _ ⟨hyS, _⟩ ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, huOut⟩, hv⟩, rfl⟩, hyEq⟩
    rw [← hyEq] at hyS
    have hux0 : u = x₀ := (hGraph_F0 u huA v (by linarith [mem_closedBall_zero_iff.mp hv])).mp hyS
    exact huOut (hux0 ▸ Metric.mem_ball_self hδ₀_pos)
  obtain ⟨δ_far, hδfar_pos, _, hδfar_ok⟩ := hTubePush hKS_cpt hKfar_cl hKS_disj_far
  -- `K_near`, `W_near` & `K_S_out`
  let K_near : Set M := F₀ '' (euc2ProdToEuc4 '' (Metric.closedBall x₀ δ₀ ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε_1)))
  have hKnear_cl : IsClosed K_near := by
    have hK_cpt : IsCompact (euc2ProdToEuc4 '' (Metric.closedBall x₀ δ₀ ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε_1))) :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    refine (hK_cpt.image_of_continuousOn (hF0_cd.continuousOn.mono ?_)).isClosed
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hSlab_sub ⟨(u, v), ⟨hBox_sub (Metric.closedBall_subset_closedBall (by linarith) hu),
      mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv])⟩, rfl⟩
  let U_near : Set Euc4 := euc2ProdToEuc4 '' (Metric.ball x₀ (2 * δ₀) ×ˢ Metric.ball (0 : Euc 2) (1 + (3 / 2) * ε_1))
  have hUnear_open : IsOpen U_near := by
    have hEq : U_near = euc4ToEuc2Prod ⁻¹' (Metric.ball x₀ (2 * δ₀) ×ˢ Metric.ball (0 : Euc 2) (1 + (3 / 2) * ε_1)) := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, huv, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using huv
      · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    rw [hEq]; exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage euc4ToEuc2Prod_contDiff.continuous
  have hUnear_sub : U_near ⊆ U_F0 := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hSlab_sub ⟨(u, v), ⟨hBox_sub (Metric.ball_subset_closedBall hu),
      mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hv])⟩, rfl⟩
  let W_near : Set M := F₀ '' U_near
  have hWnear_open : IsOpen W_near :=
    (s31c_isOpen_image_and_locInj_of_bij_fderiv hUnear_open (hF0_cd.mono hUnear_sub)
      (fun z hz => hF0_bij z (hUnear_sub hz))).1
  have hKnear_sub_W : K_near ⊆ W_near := Set.image_mono <| Set.image_mono <|
    Set.prod_mono (Metric.closedBall_subset_ball (by linarith)) (Metric.closedBall_subset_ball (by linarith))
  let K_S_out : Set M := K_S \ W_near
  have hKSout_cpt : IsCompact K_S_out := hKS_cpt.diff hWnear_open
  have hKSout_disj_near : Disjoint K_S_out K_near :=
    Set.disjoint_left.mpr fun y hy hkn => hy.2 (hKnear_sub_W hkn)
  obtain ⟨δ_near, hδnear_pos, _, hδnear_ok⟩ := hTubePush hKSout_cpt hKnear_cl hKSout_disj_near
  -- Step 4: Final threshold `δ_graph := min δ_2 (min δ_far δ_near)`!
  let δ_graph : ℝ := min δ_2 (min δ_far δ_near)
  have hδg_pos : 0 < δ_graph := lt_min hδ2_pos (lt_min hδfar_pos hδnear_pos)
  have hδg_le64 : δ_graph ≤ 1 / 64 :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
  refine ⟨δ_graph, hδg_pos, hδg_le64, fun δ hδ0 hδle Ψ_δ hΨ_eq => ?_⟩
  have hδ_lt1 : δ < δ_1 := lt_of_le_of_lt (hδle.trans ((min_le_left _ _).trans (min_le_left _ _))) (half_lt_self hδ1_pos)
  have hδ_Ioo : δ ∈ Set.Ioo (-δ_1) δ_1 := ⟨by linarith, hδ_lt1⟩
  have hδ_Uδ2 : δ ∈ U_δ2 := hδ2raw_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ0]
    exact lt_of_le_of_lt (hδle.trans ((min_le_left _ _).trans (min_le_right _ _))) (half_lt_self hδ2raw_pos))
  have hgvδ_cd : ContDiff ℝ ∞ (fun w : Euc 2 => g_V (δ, w)) :=
    contDiff_iff_contDiffAt.mpr fun w =>
      (hgv_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hδ_Ioo, trivial⟩)).comp w
        (contDiff_const.prodMk contDiff_id).contDiffAt
  have hguδ_cd : ContDiff ℝ ∞ (fun w : Euc 2 => g_U (δ, w)) :=
    contDiff_iff_contDiffAt.mpr fun w =>
      (hgu_cd.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hδ_Ioo, trivial⟩)).comp w
        (contDiff_const.prodMk contDiff_id).contDiffAt
  have hgvδ_lip : ∀ w : Euc 2, ‖fderiv ℝ (fun v => g_V (δ, v)) w‖ ≤ 1 / 2 := fun w => by
    by_cases hw : w ∈ Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_1)
    · rw [hfd_eq δ hδ_Ioo w]
      exact (hProd2 (Set.mk_mem_prod hδ_Uδ2 (hB_sub hw))).2.1.le
    · have hgt : 1 + (7 / 4) * ε_1 < ‖w‖ := by simpa [mem_closedBall_zero_iff] using hw
      have hev : (fun v => g_V (δ, v)) =ᶠ[𝓝 w] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with v hv
        have hnot : v ∉ Metric.ball (0 : Euc 2) (1 + (7 / 4) * ε_1) := by rw [mem_ball_zero_iff]; linarith
        simp [g_V, hβ_zero v hnot]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; norm_num
  have hgvδ_bd : ∀ w : Euc 2, ‖g_V (δ, w)‖ ≤ ε_1 / 4 := fun w => by
    by_cases hw : w ∈ Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_1)
    · exact (hProd2 (Set.mk_mem_prod hδ_Uδ2 (hB_sub hw))).2.2.1.le
    · have hnot : w ∉ Metric.ball (0 : Euc 2) (1 + (7 / 4) * ε_1) := fun h => hw (Metric.ball_subset_closedBall h)
      simp [g_V, hβ_zero w hnot]; positivity
  have hguδ_bd : ∀ w : Euc 2, ‖g_U (δ, w)‖ ≤ r_lim := fun w => by
    by_cases hw : w ∈ Metric.closedBall (0 : Euc 2) (1 + (7 / 4) * ε_1)
    · exact (hProd2 (Set.mk_mem_prod hδ_Uδ2 (hB_sub hw))).2.2.2.le
    · have hnot : w ∉ Metric.ball (0 : Euc 2) (1 + (7 / 4) * ε_1) := fun h => hw (Metric.ball_subset_closedBall h)
      simp [g_U, hβ_zero w hnot]; exact hrlim_pos.le
  let V_δ : SmoothEucDiffeo 2 := banachContractionDiffeoEuc (fun w => g_V (δ, w)) hgvδ_cd hgvδ_lip
  let a_δ : Euc 2 → Euc 2 := fun v => x₀ + g_U (δ, V_δ.toEquiv.symm v)
  have haδ_cd : ContDiff ℝ ∞ a_δ := contDiff_const.add (hguδ_cd.comp V_δ.contDiff_invFun)
  have haδ_bd : ∀ v : Euc 2, ‖a_δ v - x₀‖ ≤ r_lim := fun v => by
    dsimp only [a_δ]; rw [add_sub_cancel_left]; exact hguδ_bd _
  have hVsymm_norm : ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_1 → ‖V_δ.toEquiv.symm v‖ ≤ 1 + (3 / 2) * ε_1 := fun v hv => by
    set w := V_δ.toEquiv.symm v
    have hVw : w + g_V (δ, w) = v := V_δ.toEquiv.apply_symm_apply v
    have h1 : w = v - g_V (δ, w) := eq_sub_of_add_eq hVw
    rw [h1]
    have htri := norm_sub_le v (g_V (δ, w))
    linarith [hgvδ_bd w]
  have hH_on_ball : ∀ w : Euc 2, ‖w‖ ≤ 1 + (3 / 2) * ε_1 →
      H (δ, euc2ProdToEuc4 (x₀, w)) = euc2ProdToEuc4 (x₀ + g_U (δ, w), V_δ.toEquiv w) := fun w hw => by
    have hβ1 : β w = 1 := hβ_one w (mem_closedBall_zero_iff.mpr hw)
    have hfst : euc4FstCLM (H (δ, euc2ProdToEuc4 (x₀, w))) = x₀ + g_U (δ, w) := by
      simp [g_U, hβ1]
    have hsnd : euc4SndCLM (H (δ, euc2ProdToEuc4 (x₀, w))) = V_δ.toEquiv w := by
      change euc4SndCLM (H (δ, euc2ProdToEuc4 (x₀, w))) = w + g_V (δ, w)
      simp [g_V, hβ1]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (H (δ, euc2ProdToEuc4 (x₀, w)))]
    exact congrArg euc2ProdToEuc4 (Prod.ext hfst hsnd)
  have hEq_push : ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_1 →
      F₀ (euc2ProdToEuc4 (a_δ v, v)) = Ψ_δ (F₀ (euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v))) := fun v hv => by
    set w := V_δ.toEquiv.symm v
    have hw : ‖w‖ ≤ 1 + (3 / 2) * ε_1 := hVsymm_norm v hv
    have hw_W1 : euc2ProdToEuc4 (x₀, w) ∈ W_1 :=
      hKslab_W1 ⟨(x₀, w), ⟨hx₀_A, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    have hP_in := (hProd1 (Set.mk_mem_prod (hIoo_sub hδ_Ioo) hw_W1)).2
    have h1 := hH_on_ball w hw
    rw [V_δ.toEquiv.apply_symm_apply v] at h1
    change F₀ (euc2ProdToEuc4 (x₀ + g_U (δ, w), v)) = Ψ_δ (F₀ (euc2ProdToEuc4 (x₀, w)))
    rw [← h1, hΨ_eq]
    exact hF0_right _ hP_in
  refine ⟨a_δ, V_δ, haδ_cd, haδ_bd, hVsymm_norm, hEq_push, fun u huA v hv => ⟨fun hmem => ?_, fun huEq => ?_⟩⟩
  · -- `(→)`: `F₀ (u, v) = Ψ_δ y` with `y ∈ S_neck` forces `u = a_δ v`!
    rcases hmem with ⟨y, hyS, hyEq⟩
    have hu_ball : u ∈ Metric.ball x₀ δ₀ := by
      by_contra huOut
      have hfar : F₀ (euc2ProdToEuc4 (u, v)) ∈ K_far :=
        ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨huA, huOut⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩
      by_cases hy3 : y ∈ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3
      · have hδ_far : δ ≤ δ_far := hδle.trans ((min_le_right _ _).trans (min_le_left _ _))
        exact Set.disjoint_left.mp (hδfar_ok δ hδ0 hδ_far) ⟨y, ⟨hyS, hy3⟩, (hΨ_eq y).symm.trans hyEq⟩ hfar
      · rw [hΨ_eq y, s31cLocalChartPush_eq_self_outside C χ hχ_out δ hy3] at hyEq
        rw [hyEq] at hyS
        exact huOut ((hGraph_F0 u huA v (by linarith)).mp hyS ▸ Metric.mem_ball_self hδ₀_pos)
    have hnear : F₀ (euc2ProdToEuc4 (u, v)) ∈ K_near :=
      ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨Metric.ball_subset_closedBall hu_ball, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩
    have hy_Wnear : y ∈ W_near := by
      by_cases hy3 : y ∈ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3
      · by_contra hyNotW
        have hδ_near : δ ≤ δ_near := hδle.trans ((min_le_right _ _).trans (min_le_right _ _))
        exact Set.disjoint_left.mp (hδnear_ok δ hδ0 hδ_near)
          ⟨y, ⟨⟨hyS, hy3⟩, hyNotW⟩, (hΨ_eq y).symm.trans hyEq⟩ hnear
      · rw [hΨ_eq y, s31cLocalChartPush_eq_self_outside C χ hχ_out δ hy3] at hyEq
        rw [hyEq]; exact hKnear_sub_W hnear
    rcases hy_Wnear with ⟨_, ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, rfl⟩
    have hu'_A : u' ∈ A_ret := hBox_sub (Metric.ball_subset_closedBall hu')
    have hv'_lt : ‖v'‖ < 1 + (3 / 2) * ε_1 := mem_ball_zero_iff.mp hv'
    have hu'_eq : u' = x₀ := (hGraph_F0 u' hu'_A v' (by linarith)).mp hyS
    subst u'
    have huv_U : euc2ProdToEuc4 (u, v) ∈ U_F0 :=
      hSlab_sub ⟨(u, v), ⟨huA, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    have hH_eq : H (δ, euc2ProdToEuc4 (x₀, v')) = euc2ProdToEuc4 (u, v) := by
      change F₀_inv (s31cLocalChartPush C χ δ (F₀ (euc2ProdToEuc4 (x₀, v')))) = _
      rw [← hΨ_eq, hyEq, hF0_left _ huv_U]
    rw [hH_on_ball v' hv'_lt.le] at hH_eq
    have h1 := congrArg euc4FstCLM hH_eq
    have h2 := congrArg euc4SndCLM hH_eq
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hv'_symm : v' = V_δ.toEquiv.symm v := by rw [← h2, V_δ.toEquiv.symm_apply_apply]
    rw [← h1, hv'_symm]
  · -- `(←)`: `u = a_δ v` implies `F₀ (a_δ v, v) = Ψ_δ (F₀ (x₀, V_δ⁻¹ v)) ∈ Ψ_δ '' S_neck`!
    subst huEq
    refine ⟨F₀ (euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v)), ?_, (hEq_push v hv).symm⟩
    exact (hGraph_F0 x₀ hx₀_A (V_δ.toEquiv.symm v) (by linarith [hVsymm_norm v hv])).mpr rfl

end S31CShiftedBaseGraphPullback

#print axioms Poincare4DModern.Core.s31c_controlled_fill_stable_of_half
#print axioms Poincare4DModern.Core.s31c_offset_filled_pairing_of_half_close_correspondence
#print axioms Poincare4DModern.Core.s31c_exists_sheet_pairing_thresh
#print axioms Poincare4DModern.Core.s31c_localChartPush_joint_contMDiff
#print axioms Poincare4DModern.Core.s31c_exists_open_localInv
#print axioms Poincare4DModern.Core.s31c_exists_shifted_baseGraph_thresh

end Poincare4DModern.Core
