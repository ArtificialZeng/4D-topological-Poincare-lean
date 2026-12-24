import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B0_ScaleBudget4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00A1: Sheet Pairing Thresholds
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00A1_SheetThresh4D`)

Self-contained scale budget, strict-half filling stability, and pre-threshold builder for `S31S`:
1. `(1/6 + 1/12 + 1/72 = 19/72 ≤ 1)` weighted control-diameter union (`s31s_union_sixth_twelfth_r1Cap`)
   and strict-half filling stability (`s31s_controlled_fill_stable_of_half`,
   `s31s_offset_filled_pairing_of_half_close_correspondence`).
2. `S31SSheetPairingThresh` and unconditional builder `s31s_exists_sheet_pairing_thresh`: purely from
   `sep.M_B1`, yields `(r_hit, ε_sheet)` so every nonzero normal slice `0 < ‖o‖ < ε_sheet` clears
   `v0Stage4Obs Qv` on `{‖u‖ ≤ 1/2 - r_hit}`, has finite self/mutual double points, and carries
   inner transverse `s31sSixthCapRadius η_fill`-controlled `SwarmFilledPairing`s against every
   `(sep.M_B1 m).disc.core`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Scaled Control Radius & Strict-Half Filling Stability -/

section S31SPairingScaleAndStability

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

def s31sScaledControlRadius (c : ℝ) (hc : 0 < c) (R : ControlRadius) : ControlRadius where
  toFun t := c * R t
  continuous_toFun := continuous_const.mul R.continuous_toFun
  pos t := mul_pos hc (R.pos t)

def s31sSixthCapRadius (η_fill : ControlRadius) : ControlRadius :=
  s31sScaledControlRadius (1 / 6 : ℝ) (by norm_num) (extra05_r1CapRadius η_fill)

lemma s31s_r1Whit_eq_half_sixth (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1WhitRadius η_fill t = (1 / 2 : ℝ) * s31sSixthCapRadius η_fill t := by
  change extra05_r1WhitRadius η_fill t = (1 / 2 : ℝ) * ((1 / 6 : ℝ) * extra05_r1CapRadius η_fill t)
  rw [extra05E_r1WhitRadius_eq_div, extra05E_r1CapRadius_eq_div]; ring

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
theorem s31s_union_sixth_twelfth_r1Cap
    {r : M → HalfLine} (η_fill : ControlRadius) {A B : Set M}
    (hA : HasControlDiameter r (s31sSixthCapRadius η_fill) A)
    (hB : HasControlDiameter r (extra05_r1WhitRadius η_fill) B)
    (hAB : (A ∩ B).Nonempty) :
    HasControlDiameter r (extra05_r1CapRadius η_fill) (A ∪ B) :=
  extra05E_hasControlDiameter_union_weighted
    (extra05E_r1CapRadius_one_lipschitz η_fill)
    (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num : (0 : ℝ) ≤ 1 / 12)
    (fun _ => le_rfl)
    (fun t => le_of_eq (by rw [extra05E_r1WhitRadius_eq_div, extra05E_r1CapRadius_eq_div]; ring))
    (by norm_num : (1 / 6 : ℝ) + 1 / 12 + 1 / 6 * (1 / 12) ≤ 1)
    hA hB hAB

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
theorem s31s_controlled_fill_stable_of_half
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
        simpa [Real.dist_eq] using hB₃ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)⟩
  choose δ hδ_pos hδ_Z hδ_r hδ_R using hBall_ex
  obtain ⟨s, hs⟩ := hKD_cpt.elim_finite_subcover (fun p : Set.range D => Metric.ball p.1 (δ p))
    (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos _)⟩)
  let U : Set M := ⋃ p ∈ s, Metric.ball p.1 (δ p)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hU_disj : Disjoint U Z := Set.disjoint_left.mpr fun x hx => by
    rcases Set.mem_iUnion₂.mp hx with ⟨p, _, hxp⟩; exact hδ_Z p hxp
  have hU_small : HasControlDiameter r R₂ U := by
    intro x hx y hy
    rcases Set.mem_iUnion₂.mp hx with ⟨p, _, hxp⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨q, _, hyq⟩
    have h1 := hδ_r p x hxp
    have h2 := (abs_lt.mp (hδ_R p x hxp)).1
    have h3 := hδ_r q y hyq
    have h4 := hsmall p.1 p.2 q.1 q.2; rw [hHalf] at h4
    have h5 : η₀ ≤ R₂ (r p.1) := hxmin p.2
    linarith [dist_triangle (r x) (r p.1) (r q.1), dist_triangle (r x) (r q.1) (r y),
      dist_comm (r q.1) (r y)]
  obtain ⟨ε, hε, hh⟩ := Poincare4DModern.Outer.exists_close_loop_homotopy_manifold hr (δ := R₂)
    hU_open γ (fun z => hs ⟨boundaryS1ToD2 z, hD z⟩)
  refine ⟨ε, hε, fun γ' hClose => ?_⟩
  obtain ⟨H, hH0, hH1, hHO, _⟩ := hh γ' hClose
  let rev (t : unitInterval) : unitInterval := ⟨1 - t.1, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
  have hrev : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let H' : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => H (rev p.1, p.2), H.continuous.comp ((hrev.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨D', hD', hsub⟩ := SwarmV5.swarm_glue_disc_and_boundary_homotopy D γ' H'
    (fun z => by change H (rev 0, z) = γ' z; rw [show rev 0 = 1 from Subtype.ext (by norm_num [rev]), hH1])
    (fun z => by change H (rev 1, z) = _; rw [show rev 1 = 0 from Subtype.ext (by norm_num [rev]), hH0, hD])
  have hDsub : Set.range D' ⊆ U := by
    rintro _ ⟨w, rfl⟩
    rcases hsub w with h | ⟨p, hp⟩
    · exact hs h
    · rw [← hp]; exact hHO (rev p.1) p.2
  exact ⟨D', hD', hU_disj.mono_left hDsub, hU_small.mono hDsub⟩

omit [SecondCountableTopology M] in
theorem s31s_offset_filled_pairing_of_half_close_correspondence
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
        ∃ e : S ≃ S' v w, (∀ p, sgn' v w (e p).1 = sgn p.1) ∧ ∀ p, dist (e p).1 p.1 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v w : ClosedD2, ‖(v : Euc 2)‖ < ε → ‖(w : Euc 2)‖ < ε →
      Nonempty (SwarmV5.SwarmFilledPairing r R₂ Z (SwarmV5.swarmDiscSlice D v)
        (SwarmV5.swarmDiscSlice E w) (S' v w) (sgn' v w)) := by
  classical
  let γ (p : S) := whitneySegLoop D.core E.core p.1.1 (A.inv p).1.1 p.1.2 (A.inv p).1.2 (A.hit p) (A.hit (A.inv p))
  choose F hF hc hsm using A.fill
  choose a ha hfill using fun p : S => s31s_controlled_fill_stable_of_half hr hZ hHalf (γ p) (F p) (hF p) (hc p) (hsm p)
  choose b hb hloop using fun p : S => SwarmV5.swarm_whitneySegLoop_slice_uniform D E (ha p)
  let _ : Fintype S := A.finite.fintype
  let R : Finset ℝ := insert 1 (Finset.univ.image b)
  let τ := R.min' (Finset.insert_nonempty _ _)
  have hτ : 0 < τ := (Finset.lt_min'_iff R (Finset.insert_nonempty _ _)).mpr fun z hz => by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · norm_num
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz; exact hb p
  have hτb (p : S) : τ ≤ b p :=
    Finset.min'_le R _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
  obtain ⟨ε, hε, hcorr⟩ := hCorr τ hτ
  refine ⟨min ε τ, lt_min hε hτ, fun v w hv hw => ?_⟩
  obtain ⟨e, he, hnear⟩ := hcorr v w (hv.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))
  let B := A.toSwarmFiniteOppositePairing.transport e he
  refine ⟨{ toSwarmFiniteOppositePairing := B, hit := hHit v w, fill := fun y => ?_ }⟩
  let p := e.symm y
  have hy : e p = y := e.apply_symm_apply y
  have hpair : e (A.inv p) = B.inv y := rfl
  let γ' := whitneySegLoop (SwarmV5.swarmDiscSlice D v) (SwarmV5.swarmDiscSlice E w)
    (e p).1.1 (e (A.inv p)).1.1 (e p).1.2 (e (A.inv p)).1.2 (hHit v w (e p)) (hHit v w (e (A.inv p)))
  obtain ⟨H, hH, hHclear, hHsmall⟩ := hfill p γ' (hloop p p.1 (A.inv p).1 (e p).1 (e (A.inv p)).1 v w
    (A.hit p) (A.hit (A.inv p)) (hHit v w (e p)) (hHit v w (e (A.inv p)))
    ((hnear p).trans_le (hτb p)) ((hnear (A.inv p)).trans_le (hτb p))
    (hv.trans_le ((min_le_right _ _).trans (hτb p))) (hw.trans_le ((min_le_right _ _).trans (hτb p))))
  exact ⟨H, fun z => by rw [hH]; unfold γ'; simp only [hy, hpair], hHclear, hHsmall⟩

end S31SPairingScaleAndStability

/-! ## Section 2: Pre-Threshold `S31SSheetPairingThresh` & Unconditional Builder -/

section S31SSheetThresh

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Purely `sep.M_B1`-determined thresholds `(r_hit, ε_sheet)` certifying that for every nonzero
normal offset `0 < ‖o‖ < ε_sheet`, `swarmDiscSlice (sep.M_B1 k).disc o` clears `v0Stage4Obs Qv`
on `{‖u‖ ≤ 1/2 - r_hit}`, has finite self/mutual double points, and has inner transverse
`η_sixth`-controlled `SwarmFilledPairing`s against every `(sep.M_B1 m).disc.core`. -/
structure S31SSheetPairingThresh
    {η η_cap η_pre2 η_sep : ControlRadius} (η_sixth : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) where
  r_hit : ℝ
  ε_sheet : ℝ
  hr_pos : 0 < r_hit
  hr_lt : r_hit < 1 / 4
  hε_pos : 0 < ε_sheet
  hε_le : ε_sheet ≤ 1 / 4
  hSlice_clear_obs : ∀ (o : ClosedD2), ‖(o : Euc 2)‖ < ε_sheet →
    Disjoint (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o ''
      {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r_hit}) (v0Stage4Obs Qv)
  hSlice_fin_self : ∀ (o₁ o₂ : ClosedD2), ‖(o₁ : Euc 2)‖ < ε_sheet → ‖(o₂ : Euc 2)‖ < ε_sheet →
    {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ o₁.1 ≠ o₂.1) ∧
      SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o₁ p.1 =
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o₂ p.2}.Finite
  hSlice_hit_inner : ∀ (m : Qv.Q.S.κ) (o : ClosedD2), 0 < ‖(o : Euc 2)‖ → ‖(o : Euc 2)‖ < ε_sheet →
    ∀ u v : ClosedD2, SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 - r_hit ∧ ‖(v : Euc 2)‖ < 1 / 2
  hSlice_hit_transv : ∀ (m : Qv.Q.S.κ) (o : ClosedD2), 0 < ‖(o : Euc 2)‖ → ‖(o : Euc 2)‖ < ε_sheet →
    ∀ u v : ClosedD2, SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 m).disc.core v →
      IsManifoldTransverseAt 4
        (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
        (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1
  hSlice_pair : ∀ (m : Qv.Q.S.κ) (o : ClosedD2), 0 < ‖(o : Euc 2)‖ → ‖(o : Euc 2)‖ < ε_sheet →
    Nonempty (SwarmV5.SwarmFilledPairing r η_sixth (v0Stage4Obs Qv)
      (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o) (sep.M_B1 m).disc.core
      {p : ClosedD2 × ClosedD2 |
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 m).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
        (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))

private lemma s31s_single_pair_sheet_thresh
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k m : Qv.Q.S.κ) :
    ∃ (r_m ε_m : ℝ), 0 < r_m ∧ r_m < 1 / 4 ∧ 0 < ε_m ∧ ε_m ≤ 1 / 4 ∧
      (k = m → ∀ (o₁ o₂ : ClosedD2), ‖(o₁ : Euc 2)‖ < ε_m → ‖(o₂ : Euc 2)‖ < ε_m →
        {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ o₁.1 ≠ o₂.1) ∧
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o₁ p.1 =
            SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o₂ p.2}.Finite) ∧
      ∀ (o : ClosedD2), 0 < ‖(o : Euc 2)‖ → ‖(o : Euc 2)‖ < ε_m →
        (∀ u v : ClosedD2, SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 - r_m ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4
            (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
            (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r (s31sSixthCapRadius η_fill) (v0Stage4Obs Qv)
          (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o) (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 |
            SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
            (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)) := by
  classical
  have hZ_cl : IsClosed (v0Stage4Obs Qv) := v0Stage4Obs_isClosed Qv hLift
  obtain ⟨A0, _⟩ := sep.hM1_pair k m true
  let S_orig : Set (ClosedD2 × ClosedD2) :=
    {p | ((k, true), p.1) ≠ ((m, true), p.2) ∧ (sep.M_B1 k).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
  have hS_fin : S_orig.Finite := A0.finite
  have hrm_ex : ∃ r_m : ℝ, 0 < r_m ∧ r_m < 1 / 4 ∧
      ∀ p ∈ S_orig, ‖(p.1 : Euc 2)‖ + 2 * r_m < 1 / 2 ∧ ‖(p.2 : Euc 2)‖ + 2 * r_m < 1 / 2 := by
    by_cases hne : S_orig.Nonempty
    · let Sf := hS_fin.toFinset
      have hSf_ne : Sf.Nonempty := by rcases hne with ⟨p, hp⟩; exact ⟨p, hS_fin.mem_toFinset.mpr hp⟩
      let gap := Sf.inf' hSf_ne fun p => min (1 / 2 - ‖(p.1 : Euc 2)‖) (1 / 2 - ‖(p.2 : Euc 2)‖)
      have hgap_pos : 0 < gap := (Finset.lt_inf'_iff hSf_ne).mpr fun p hp => by
        obtain ⟨h1, h2⟩ := sep.hM1_hit_inner k m true p.1 p.2 (hS_fin.mem_toFinset.mp hp).1 (hS_fin.mem_toFinset.mp hp).2
        exact lt_min (by linarith) (by linarith)
      refine ⟨min (gap / 3) (1 / 8), lt_min (by linarith) (by norm_num),
        lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun p hp => ?_⟩
      have hle := Finset.inf'_le (fun q : ClosedD2 × ClosedD2 =>
        min (1 / 2 - ‖(q.1 : Euc 2)‖) (1 / 2 - ‖(q.2 : Euc 2)‖)) (hS_fin.mem_toFinset.mpr hp)
      have hrm_le : min (gap / 3) (1 / 8) ≤ gap / 3 := min_le_left _ _
      exact ⟨by linarith [hle.trans (min_le_left _ _)], by linarith [hle.trans (min_le_right _ _)]⟩
    · exact ⟨1 / 8, by norm_num, by norm_num, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨r_m, hrm0, hrm_lt, hrm_gap⟩ := hrm_ex
  let zz : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hSl_eq (o u : ClosedD2) :
      SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = discOffsetCore4D (sep.M_B1 k).disc o.1 u.1 :=
    ((sep.M_B1 k).disc.extMap_eq (u, o)).symm
  have hM_zero (v : ClosedD2) :
      discOffsetCore4D (sep.M_B1 m).disc 0 v.1 = (sep.M_B1 m).disc.core v :=
    (sep.M_B1 m).disc.extMap_eq (v, zz)
  have hBound_of_dist : ∀ (u v : ClosedD2) (p : S_orig),
      dist (u, v) p.1 < r_m → ‖(u : Euc 2)‖ < 1 / 2 - r_m ∧ ‖(v : Euc 2)‖ < 1 / 2 := fun u v p hd => by
    have hd1 : dist u p.1.1 < r_m := (max_lt_iff.mp (by simpa [Prod.dist_eq] using hd)).1
    have hd2 : dist v p.1.2 < r_m := (max_lt_iff.mp (by simpa [Prod.dist_eq] using hd)).2
    obtain ⟨hp1, hp2⟩ := hrm_gap p.1 p.2
    have h1 := norm_sub_norm_le (u : Euc 2) (p.1.1 : Euc 2)
    have h2 := norm_sub_norm_le (v : Euc 2) (p.1.2 : Euc 2)
    rw [Subtype.dist_eq, dist_eq_norm] at hd1 hd2
    exact ⟨by linarith, by linarith⟩
  by_cases hkm : k = m
  · subst hkm
    let S_self : Set (ClosedD2 × ClosedD2) :=
      {p | p.1 ≠ p.2 ∧ (sep.M_B1 k).disc.core p.1 = (sep.M_B1 k).disc.core p.2}
    have hSeq : S_orig = S_self := by ext p; simp [S_orig, S_self]
    have A : SwarmV5.SwarmFilledPairing r (extra05_r1WhitRadius η_fill) (v0Stage4Obs Qv)
        (sep.M_B1 k).disc.core (sep.M_B1 k).disc.core S_self
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (sep.M_B1 k).disc) (discCoreMap4D (sep.M_B1 k).disc) p.1.1 p.2.1) := hSeq ▸ A0
    let S' (v w : ClosedD2) : Set (ClosedD2 × ClosedD2) :=
      {p | (p.1 ≠ p.2 ∨ v.1 ≠ w.1) ∧
        discOffsetCore4D (sep.M_B1 k).disc v.1 p.1.1 = discOffsetCore4D (sep.M_B1 k).disc w.1 p.2.1}
    let sgn' (v w : ClosedD2) (p : ClosedD2 × ClosedD2) : ℤ :=
      manifoldTransverseSign4D P.orient
        (discOffsetCore4D (sep.M_B1 k).disc v.1) (discOffsetCore4D (sep.M_B1 k).disc w.1) p.1.1 p.2.1
    have hHit (v w : ClosedD2) (p : S' v w) :
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc v p.1.1 = SwarmV5.swarmDiscSlice (sep.M_B1 k).disc w p.1.2 := by
      rw [hSl_eq, hSl_eq]; exact p.2.2
    have hTr_nz (x y : ClosedD2) (hxy : x ≠ y) (he : (sep.M_B1 k).disc.core x = (sep.M_B1 k).disc.core y) :
        manifoldTransverseSign4D P.orient (discCoreMap4D (sep.M_B1 k).disc)
          (discCoreMap4D (sep.M_B1 k).disc) x.1 y.1 ≠ 0 :=
      (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (((sep.M_B1 k).disc.extMap_eq (x, zz)).trans (he.trans ((sep.M_B1 k).disc.extMap_eq (y, zz)).symm))).mpr
        (sep.hM1_hit_transv k k true x y (by simp [hxy]) he)
    have hInner_open (x y : ClosedD2) (hxy : x ≠ y) (he : (sep.M_B1 k).disc.core x = (sep.M_B1 k).disc.core y) :
        ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1 := by
      obtain ⟨h1, h2⟩ := sep.hM1_hit_inner k k true x y (by simp [hxy]) he
      exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩
    obtain ⟨ε_pair, hεp0, hpair_slice⟩ :=
      s31s_offset_filled_pairing_of_half_close_correspondence (sep.M_B1 k).disc (sep.M_B1 k).disc
        P.continuous_r hZ_cl (s31s_r1Whit_eq_half_sixth η_fill) A S' sgn' hHit
        (fun τ hτ => by
          obtain ⟨ε_c, hεc0, _, heq⟩ := SwarmV5.swarm_self_disc_parallelOffset_signs_close
            P.orient τ hτ (sep.M_B1 k).disc hInner_open hTr_nz A.finite
          exact ⟨ε_c, hεc0, fun v w hv hw => heq v.1 w.1 hv hw⟩)
    obtain ⟨ε_rm, hεrm0, _, hrm_close⟩ := SwarmV5.swarm_self_disc_parallelOffset_signs_close
      P.orient r_m hrm0 (sep.M_B1 k).disc hInner_open hTr_nz A.finite
    let ε_m := min (min ε_pair ε_rm) (1 / 4)
    refine ⟨r_m, ε_m, hrm0, hrm_lt, lt_min (lt_min hεp0 hεrm0) (by norm_num), min_le_right _ _,
      fun _ o₁ o₂ ho₁ ho₂ => ?_, fun o ho0 ho_lt => ?_⟩
    · obtain ⟨e_fin, _, _⟩ := hrm_close o₁.1 o₂.1
        (ho₁.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        (ho₂.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hEqSet : {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ o₁.1 ≠ o₂.1) ∧
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o₁ p.1 = SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o₂ p.2} =
          S' o₁ o₂ := by ext p; simp only [S', mem_ofPred_eq, hSl_eq]
      rw [hEqSet]
      have : Finite S_self := A.finite.to_subtype
      have : Finite (S' o₁ o₂) := Finite.of_equiv S_self e_fin
      exact Set.toFinite _
    · have ho_ne : (o : Euc 2) ≠ 0 := norm_pos_iff.mp ho0
      obtain ⟨B_sl⟩ := hpair_slice o zz
        (ho_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) (by simpa [zz] using hεp0)
      obtain ⟨e_rm, _, hdist_rm⟩ := hrm_close o.1 zz.1
        (ho_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (by simpa [zz] using hεrm0)
      have hSet_eq : S' o zz = {p : ClosedD2 × ClosedD2 |
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 k).disc.core p.2} := by
        ext p
        change ((p.1 ≠ p.2 ∨ o.1 ≠ 0) ∧
          discOffsetCore4D (sep.M_B1 k).disc o.1 p.1.1 = discOffsetCore4D (sep.M_B1 k).disc 0 p.2.1) ↔
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 k).disc.core p.2
        rw [← hSl_eq, hM_zero]
        exact ⟨fun h => h.2, fun h => ⟨Or.inr ho_ne, h⟩⟩
      have hInner_o (u v : ClosedD2) (hEq : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 k).disc.core v) :
          ‖(u : Euc 2)‖ < 1 / 2 - r_m ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
        let q : S' o zz := ⟨(u, v), hSet_eq.symm ▸ hEq⟩
        let p := e_rm.symm q
        have hdp := hdist_rm p; rw [e_rm.apply_symm_apply q] at hdp
        exact hBound_of_dist u v ⟨p.1, hSeq.symm ▸ p.2⟩ hdp
      have hTransv_o (u v : ClosedD2) (hEq : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 k).disc.core v) :
          IsManifoldTransverseAt 4
            (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
            (discCoreMap4D (sep.M_B1 k).disc) u.1 v.1 := by
        have hnz : sgn' o zz (u, v) ≠ 0 := fun hz => by
          have habs := B_sl.sign_abs ⟨(u, v), hSet_eq.symm ▸ hEq⟩; rw [hz] at habs; norm_num at habs
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          ((hSl_eq o u).symm.trans (hEq.trans (discCoreMap4D_eq_core (sep.M_B1 k).disc v).symm))).mp hnz
      let e : S' o zz ≃ {p : ClosedD2 × ClosedD2 |
          SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 k).disc.core p.2} :=
        ⟨fun p => ⟨p.1, hSet_eq ▸ p.2⟩, fun p => ⟨p.1, hSet_eq.symm ▸ p.2⟩, fun _ => rfl, fun _ => rfl⟩
      refine ⟨hInner_o, hTransv_o, ⟨{
        toSwarmFiniteOppositePairing := B_sl.toSwarmFiniteOppositePairing.transport e (fun _ => rfl)
        hit := fun p => p.2
        fill := fun y => by
          obtain ⟨F, hF, hFC, hFS⟩ := B_sl.fill (e.symm y)
          exact ⟨F, fun z => (hF z).trans (congrFun (congrArg DFunLike.coe
            (SwarmV5.swarm_whitneySegLoop_eq_of_central (fun _ _ => rfl) (fun _ _ => rfl)
              ((hInner_o _ _ (e (e.symm y)).2).1.le.trans (by linarith))
              ((hInner_o _ _ (e (B_sl.inv (e.symm y))).2).1.le.trans (by linarith))
              (hInner_o _ _ (e (e.symm y)).2).2.le (hInner_o _ _ (e (B_sl.inv (e.symm y))).2).2.le
              (B_sl.hit _) (B_sl.hit _) (e (e.symm y)).2 (e (B_sl.inv (e.symm y))).2)) z), hFC, hFS⟩ }⟩⟩
  · let S_dist : Set (ClosedD2 × ClosedD2) := {p | (sep.M_B1 k).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
    have hSeq : S_orig = S_dist := by ext p; simp [S_orig, S_dist, hkm]
    have A : SwarmV5.SwarmFilledPairing r (extra05_r1WhitRadius η_fill) (v0Stage4Obs Qv)
        (sep.M_B1 k).disc.core (sep.M_B1 m).disc.core S_dist
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (sep.M_B1 k).disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1) := hSeq ▸ A0
    let S' (v w : ClosedD2) : Set (ClosedD2 × ClosedD2) :=
      {p | discOffsetCore4D (sep.M_B1 k).disc v.1 p.1.1 = discOffsetCore4D (sep.M_B1 m).disc w.1 p.2.1}
    let sgn' (v w : ClosedD2) (p : ClosedD2 × ClosedD2) : ℤ :=
      manifoldTransverseSign4D P.orient
        (discOffsetCore4D (sep.M_B1 k).disc v.1) (discOffsetCore4D (sep.M_B1 m).disc w.1) p.1.1 p.2.1
    have hHit (v w : ClosedD2) (p : S' v w) :
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc v p.1.1 = SwarmV5.swarmDiscSlice (sep.M_B1 m).disc w p.1.2 := by
      change (sep.M_B1 k).disc.framing (p.1.1, v) = (sep.M_B1 m).disc.framing (p.1.2, w)
      rw [← (sep.M_B1 k).disc.extMap_eq, ← (sep.M_B1 m).disc.extMap_eq]; exact p.2
    have hTr_nz (x y : ClosedD2) (he : (sep.M_B1 k).disc.core x = (sep.M_B1 m).disc.core y) :
        manifoldTransverseSign4D P.orient (discCoreMap4D (sep.M_B1 k).disc)
          (discCoreMap4D (sep.M_B1 m).disc) x.1 y.1 ≠ 0 :=
      (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (((sep.M_B1 k).disc.extMap_eq (x, zz)).trans (he.trans ((sep.M_B1 m).disc.extMap_eq (y, zz)).symm))).mpr
        (sep.hM1_hit_transv k m true x y (by simp [hkm]) he)
    have hInner_open (x y : ClosedD2) (he : (sep.M_B1 k).disc.core x = (sep.M_B1 m).disc.core y) :
        ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1 := by
      obtain ⟨h1, h2⟩ := sep.hM1_hit_inner k m true x y (by simp [hkm]) he
      exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩
    obtain ⟨ε_pair, hεp0, hpair_slice⟩ :=
      s31s_offset_filled_pairing_of_half_close_correspondence (sep.M_B1 k).disc (sep.M_B1 m).disc
        P.continuous_r hZ_cl (s31s_r1Whit_eq_half_sixth η_fill) A S' sgn' hHit
        (fun τ hτ => by
          obtain ⟨ε_c, hεc0, _, heq⟩ := SwarmV5.swarm_distinct_disc_parallelOffset_signs_close
            P.orient τ hτ (sep.M_B1 k).disc (sep.M_B1 m).disc hInner_open hTr_nz A.finite
          exact ⟨ε_c, hεc0, fun v w hv hw => heq v.1 w.1 hv hw⟩)
    obtain ⟨ε_rm, hεrm0, _, hrm_close⟩ := SwarmV5.swarm_distinct_disc_parallelOffset_signs_close
      P.orient r_m hrm0 (sep.M_B1 k).disc (sep.M_B1 m).disc hInner_open hTr_nz A.finite
    let ε_m := min (min ε_pair ε_rm) (1 / 4)
    refine ⟨r_m, ε_m, hrm0, hrm_lt, lt_min (lt_min hεp0 hεrm0) (by norm_num), min_le_right _ _,
      fun h => (hkm h).elim, fun o _ ho_lt => ?_⟩
    obtain ⟨B_sl⟩ := hpair_slice o zz
      (ho_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) (by simpa [zz] using hεp0)
    obtain ⟨e_rm, _, hdist_rm⟩ := hrm_close o.1 zz.1
      (ho_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (by simpa [zz] using hεrm0)
    have hSet_eq : S' o zz = {p : ClosedD2 × ClosedD2 |
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 m).disc.core p.2} := by
      ext p
      change (discOffsetCore4D (sep.M_B1 k).disc o.1 p.1.1 = discOffsetCore4D (sep.M_B1 m).disc 0 p.2.1) ↔
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 m).disc.core p.2
      rw [← hSl_eq, hM_zero]
    have hInner_o (u v : ClosedD2) (hEq : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 m).disc.core v) :
        ‖(u : Euc 2)‖ < 1 / 2 - r_m ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
      let q : S' o zz := ⟨(u, v), hSet_eq.symm ▸ hEq⟩
      let p := e_rm.symm q
      have hdp := hdist_rm p; rw [e_rm.apply_symm_apply q] at hdp
      exact hBound_of_dist u v ⟨p.1, hSeq.symm ▸ p.2⟩ hdp
    have hTransv_o (u v : ClosedD2) (hEq : SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 m).disc.core v) :
        IsManifoldTransverseAt 4
          (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
          (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1 := by
      have hnz : sgn' o zz (u, v) ≠ 0 := fun hz => by
        have habs := B_sl.sign_abs ⟨(u, v), hSet_eq.symm ▸ hEq⟩; rw [hz] at habs; norm_num at habs
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        ((hSl_eq o u).symm.trans (hEq.trans (discCoreMap4D_eq_core (sep.M_B1 m).disc v).symm))).mp hnz
    let e : S' o zz ≃ {p : ClosedD2 × ClosedD2 |
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 m).disc.core p.2} :=
      ⟨fun p => ⟨p.1, hSet_eq ▸ p.2⟩, fun p => ⟨p.1, hSet_eq.symm ▸ p.2⟩, fun _ => rfl, fun _ => rfl⟩
    refine ⟨hInner_o, hTransv_o, ⟨{
      toSwarmFiniteOppositePairing := B_sl.toSwarmFiniteOppositePairing.transport e (fun _ => rfl)
      hit := fun p => p.2
      fill := fun y => by
        obtain ⟨F, hF, hFC, hFS⟩ := B_sl.fill (e.symm y)
        exact ⟨F, fun z => (hF z).trans (congrFun (congrArg DFunLike.coe
          (SwarmV5.swarm_whitneySegLoop_eq_of_central (fun _ _ => rfl) (fun _ _ => rfl)
            ((hInner_o _ _ (e (e.symm y)).2).1.le.trans (by linarith))
            ((hInner_o _ _ (e (B_sl.inv (e.symm y))).2).1.le.trans (by linarith))
            (hInner_o _ _ (e (e.symm y)).2).2.le (hInner_o _ _ (e (B_sl.inv (e.symm y))).2).2.le
            (B_sl.hit _) (B_sl.hit _) (e (e.symm y)).2 (e (B_sl.inv (e.symm y))).2)) z), hFC, hFS⟩ }⟩⟩

omit [SecondCountableTopology M] in
private lemma s31s_exists_slice_clear_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {Z : Set M} (hZ_cl : IsClosed Z) {r_rad : ℝ}
    (hCore : Disjoint (C.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_rad}) Z) :
    ∃ ε_obs : ℝ, 0 < ε_obs ∧ ∀ o : ClosedD2, ‖(o : Euc 2)‖ < ε_obs →
      Disjoint (SwarmV5.swarmDiscSlice C.disc o '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_rad}) Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S_bad : Set StandardHandle := {p | ‖(p.1 : Euc 2)‖ ≤ r_rad ∧ C.disc.framing p ∈ Z}
  have hSbad_cpt : IsCompact S_bad :=
    ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (hZ_cl.preimage C.disc.framing.continuous)).isCompact
  by_cases hne : S_bad.Nonempty
  · obtain ⟨pmin, hpmin, hmin⟩ := hSbad_cpt.exists_isMinOn hne
      ((continuous_subtype_val.comp continuous_snd).norm).continuousOn
    have hv_pos : 0 < ‖(pmin.2 : Euc 2)‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 => by
      have hv0 : pmin.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (norm_eq_zero.mp h0.symm)
      have hcore_eq : C.disc.core pmin.1 = C.disc.framing pmin := by
        change C.disc.framing (pmin.1, ⟨0, mem_closedBall_self zero_le_one⟩) = _; rw [← hv0]
      exact Set.disjoint_left.mp hCore ⟨pmin.1, hpmin.1, hcore_eq⟩ hpmin.2
    refine ⟨‖(pmin.2 : Euc 2)‖, hv_pos, fun o ho => Set.disjoint_left.mpr fun _ ⟨u, hu, huEq⟩ hObs => ?_⟩
    rw [← huEq] at hObs
    have hle := hmin (show (u, o) ∈ S_bad from ⟨hu, hObs⟩)
    exact not_lt_of_ge hle ho
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun o _ => Set.disjoint_left.mpr fun _ ⟨u, hu, huEq⟩ hObs => by
      rw [← huEq] at hObs; have hm : (u, o) ∈ S_bad := ⟨hu, hObs⟩; rw [hne] at hm; exact hm⟩

set_option maxHeartbeats 600000 in
/-- Unconditional builder for `S31SSheetPairingThresh`. -/
theorem s31s_exists_sheet_pairing_thresh
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) :
    Nonempty (S31SSheetPairingThresh (s31sSixthCapRadius η_fill) Qv hLift S1 sep k) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hKk_cpt : IsCompact (Set.range (sep.M_B1 k).disc.framing) :=
    isCompact_range (sep.M_B1 k).disc.framing.continuous
  have hNear_fin : {m : Qv.Q.S.κ |
      (Set.range (sep.M_B1 k).disc.framing ∩ Set.range (sep.M_B1 m).disc.framing).Nonempty}.Finite := by
    choose U hU_nhds hU_fin using extra05E_sep_MB1_lf sep
    obtain ⟨t, ht_cov⟩ := hKk_cpt.elim_nhds_subcover' (fun x _ => U x) (fun x _ => hU_nhds x)
    refine (t.finite_toSet.biUnion fun x _ => hU_fin x.1).subset fun m ⟨y, hyk, hym⟩ => ?_
    obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (ht_cov hyk)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt, y, hym, hyU⟩
  let S_near : Finset Qv.Q.S.κ := insert k hNear_fin.toFinset
  have hk_near : k ∈ S_near := Finset.mem_insert_self _ _
  have hNear_ne : S_near.Nonempty := ⟨k, hk_near⟩
  choose r_m ε_m hrm0 hrm_lt hεm0 hεm_le hfin_m hspec_m using fun m : Qv.Q.S.κ =>
    s31s_single_pair_sheet_thresh Qv hLift S1 sep k m
  let r_hit : ℝ := S_near.inf' hNear_ne r_m
  let ε_near : ℝ := S_near.inf' hNear_ne ε_m
  have hr_pos : 0 < r_hit := (Finset.lt_inf'_iff hNear_ne).mpr fun m _ => hrm0 m
  have hr_lt : r_hit < 1 / 4 := (Finset.inf'_le r_m hk_near).trans_lt (hrm_lt k)
  have hεn_pos : 0 < ε_near := (Finset.lt_inf'_iff hNear_ne).mpr fun m _ => hεm0 m
  have hεn_le : ε_near ≤ 1 / 4 := (Finset.inf'_le ε_m hk_near).trans (hεm_le k)
  have hCore_clear_obs : Disjoint ((sep.M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r_hit})
      (v0Stage4Obs Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ (((hW | hCol) | hBdy) | hNS)
    · exact Set.disjoint_left.mp (sep.M_B1 k).disc.disjoint_K ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hW
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.validMB1.hOuterCollarCore k m) ⟨u, rfl⟩ (Set.image_subset_range _ _ hm)
    · have hu' : ‖(u : Euc 2)‖ < 1 / 2 := by change ‖(u : Euc 2)‖ ≤ 1 / 2 - r_hit at hu; linarith
      rcases Set.mem_iUnion.mp hBdy with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.hMB1_inner_clear_capBdy k m) ⟨u, hu', rfl⟩ hm
    · have hu' : ‖(u : Euc 2)‖ < 1 / 2 := by change ‖(u : Euc 2)‖ ≤ 1 / 2 - r_hit at hu; linarith
      rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab k m) ⟨u, hu', rfl⟩ hm
  obtain ⟨ε_obs, hεobs0, hobs_clear⟩ :=
    s31s_exists_slice_clear_closed (sep.M_B1 k) (v0Stage4Obs_isClosed Qv hLift) hCore_clear_obs
  let ε_sheet : ℝ := min ε_near ε_obs
  refine ⟨{
    r_hit := r_hit, ε_sheet := ε_sheet
    hr_pos := hr_pos, hr_lt := hr_lt
    hε_pos := lt_min hεn_pos hεobs0
    hε_le := (min_le_left _ _).trans hεn_le
    hSlice_clear_obs := fun o ho => hobs_clear o (ho.trans_le (min_le_right _ _))
    hSlice_fin_self := fun o₁ o₂ h₁ h₂ => hfin_m k rfl o₁ o₂
      (h₁.trans_le ((min_le_left _ _).trans (Finset.inf'_le ε_m hk_near)))
      (h₂.trans_le ((min_le_left _ _).trans (Finset.inf'_le ε_m hk_near)))
    hSlice_hit_inner := fun m o ho0 ho u v hEq => by
      by_cases hm : m ∈ S_near
      · obtain ⟨h1, h2⟩ := (hspec_m m o ho0 (ho.trans_le ((min_le_left _ _).trans (Finset.inf'_le ε_m hm)))).1 u v hEq
        exact ⟨lt_of_lt_of_le h1 (sub_le_sub_left (Finset.inf'_le r_m hm) _), h2⟩
      · exfalso; apply hm; refine Finset.mem_insert_of_mem (hNear_fin.mem_toFinset.mpr ?_)
        exact ⟨SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u, ⟨(u, o), rfl⟩,
          hEq ▸ ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
    hSlice_hit_transv := fun m o ho0 ho u v hEq => by
      by_cases hm : m ∈ S_near
      · exact (hspec_m m o ho0 (ho.trans_le ((min_le_left _ _).trans (Finset.inf'_le ε_m hm)))).2.1 u v hEq
      · exfalso; apply hm; refine Finset.mem_insert_of_mem (hNear_fin.mem_toFinset.mpr ?_)
        exact ⟨SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u, ⟨(u, o), rfl⟩,
          hEq ▸ ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
    hSlice_pair := fun m o ho0 ho => by
      by_cases hm : m ∈ S_near
      · exact (hspec_m m o ho0 (ho.trans_le ((min_le_left _ _).trans (Finset.inf'_le ε_m hm)))).2.2
      · have hemp : {p : ClosedD2 × ClosedD2 |
            SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 m).disc.core p.2} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun p hp => hm (Finset.mem_insert_of_mem
            (hNear_fin.mem_toFinset.mpr ⟨SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1,
              ⟨(p.1, o), rfl⟩, hp ▸ ⟨(p.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩))
        refine ⟨{
          finite := hemp ▸ Set.finite_empty
          inv := fun p => (hemp ▸ p.2 : p.1 ∈ (∅ : Set _)).elim
          involutive := fun p => (hemp ▸ p.2 : p.1 ∈ (∅ : Set _)).elim
          no_fixed := fun p => (hemp ▸ p.2 : p.1 ∈ (∅ : Set _)).elim
          opposite := fun p => (hemp ▸ p.2 : p.1 ∈ (∅ : Set _)).elim
          sign_abs := fun p => (hemp ▸ p.2 : p.1 ∈ (∅ : Set _)).elim
          hit := fun p => p.2
          fill := fun p => (hemp ▸ p.2 : p.1 ∈ (∅ : Set _)).elim }⟩ }⟩

end S31SSheetThresh

#print axioms s31s_union_sixth_twelfth_r1Cap
#print axioms s31s_controlled_fill_stable_of_half
#print axioms s31s_offset_filled_pairing_of_half_close_correspondence
#print axioms s31s_exists_sheet_pairing_thresh

end Poincare4DModern.Core
