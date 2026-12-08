import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_90_ActualDistinctSourceRim4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_82_ThreePieceIncomingJoin4D
import Batteries.Tactic.OpenPrivate

/-!
Two regular source flank collars can be chosen inside any small parameter
neighborhood of an actual selected crossing, with their complete closed
normal disks clear of the old attaching wall and Stage-1 bodies.
The construction works on the original generic source, regardless of the
partner type, including a self-hit. It constructs neither the intervening
finger push nor a source-to-donor connecting annulus.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private annularSourceRoom from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_90_ActualDistinctSourceRim4D

section RelativeSource
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

def cdxSolUltra_sourceBand (u : Euc2) (d : ℝ) : Set ClosedD2 :=
  {w | d ≤ ‖w.1-u‖ ∧ ‖w.1-u‖ ≤ (3/2)*d}

/-- An exact two-flank local collar construction with the original source
coordinates on both rims. The full closed collars, not just the core
circles, are mutually disjoint. -/
theorem cdxSolUltra_twoFlank_sourceCollars
    (C : SmoothCap4D b) (u v : Euc2) {d : ℝ} (hd : 0 < d)
    (hU : ‖u‖ + (3/2)*d < 1) (hV : ‖v‖ + (3/2)*d < 1)
    (hSep : Disjoint (cdxSolUltra_sourceBand u d) (cdxSolUltra_sourceBand v d))
    (hInj : InjOn C.disc.core
      (cdxSolUltra_sourceBand u d ∪ cdxSolUltra_sourceBand v d))
    {Z : Set M} (hZ : IsClosed Z)
    (hClear : ∀ w ∈ cdxSolUltra_sourceBand u d ∪ cdxSolUltra_sourceBand v d,
      C.disc.core w ∉ Z) :
    ∃ (q₀ q₁ : ℝ) (A₀ A₁ : Cdx25B2RegularAnnulus M),
      0 < q₀ ∧ q₀ ≤ 1/2 ∧ 0 < q₁ ∧ q₁ ≤ 1/2 ∧
      A₀.F = C.disc.extMap ∘ affDisc4D u d ∘ scaleV4D q₀ ∧
      A₁.F = C.disc.extMap ∘ affDisc4D v d ∘ scaleV4D q₁ ∧
      A₀.F '' cdx25B_annulus ∪ A₁.F '' cdx25B_annulus ⊆ range C.disc.framing ∧
      Disjoint (A₀.F '' cdx25B_annulus ∪ A₁.F '' cdx25B_annulus) Z ∧
      Disjoint (A₀.F '' cdx25B_annulus) (A₁.F '' cdx25B_annulus) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let B := C.disc.core '' cdxSolUltra_sourceBand v d
  have hBcl : IsClosed B := (((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
    (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact.image
      C.disc.core.continuous).isClosed
  have hc₀ (w : ClosedD2) (hlo : d ≤ ‖w.1-u‖) (hhi : ‖w.1-u‖ ≤ (3/2)*d) :
      C.disc.core w ∉ Z ∪ B := by
    rintro (h | ⟨w',hw',he⟩)
    · exact hClear w (Or.inl ⟨hlo,hhi⟩) h
    · have hEq := hInj (Or.inl ⟨hlo,hhi⟩) (Or.inr hw') he.symm
      exact disjoint_left.mp hSep ⟨hlo,hhi⟩ (by rw [hEq]; exact hw')
  obtain ⟨q₀,A₀,hq₀,hq₀',hF₀,hSub₀,hD₀⟩ := annularSourceRoom C u hd hU (Z ∪ B)
    (hZ.union hBcl) (hInj.mono subset_union_left) hc₀
  have ha₀cl := (cdx25B_regular_annulus_compact A₀).isClosed
  have hc₁ (w : ClosedD2) (hlo : d ≤ ‖w.1-v‖) (hhi : ‖w.1-v‖ ≤ (3/2)*d) :
      C.disc.core w ∉ Z ∪ (A₀.F '' cdx25B_annulus) := by
    rintro (h|h)
    · exact hClear w (Or.inr ⟨hlo,hhi⟩) h
    · exact disjoint_left.mp hD₀ h (Or.inr ⟨w,⟨hlo,hhi⟩,rfl⟩)
  obtain ⟨q₁,A₁,hq₁,hq₁',hF₁,hSub₁,hD₁⟩ := annularSourceRoom C v hd hV
    (Z ∪ A₀.F '' cdx25B_annulus) (hZ.union ha₀cl) (hInj.mono subset_union_right) hc₁
  exact ⟨q₀,q₁,A₀,A₁,hq₀,hq₀',hq₁,hq₁',hF₀,hF₁,union_subset hSub₀ hSub₁,
    (hD₀.mono_right subset_union_left).union_left (hD₁.mono_right subset_union_left),
    (hD₁.mono_right subset_union_right).symm⟩

end RelativeSource

section ActualSelection
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- The two source flank rims may be placed arbitrarily near the actual
selected parameter. The normalized local vector can be chosen in any
direction. Their closed annular neighborhoods are mutually disjoint,
miss every old stage body and the full prepared B attaching wall, and
stay below the source branch's body diameter budget. -/
theorem cdxSolUltra_actual_selected_twoFlank_sourceCollars
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (p : S2BPuncIdx Sel) (e : Euc2) (he : ‖e‖ = 1) (cut : ℝ) (hcut : 0 < cut) :
    ∃ s : ℝ, 0 < s ∧ s < cut ∧
      let c₀ := p.2.1.1 + s • e
      let c₁ := p.2.1.1 - s • e
      let d := s / 4
      Disjoint (closedBall c₀ ((3/2)*d)) (closedBall c₁ ((3/2)*d)) ∧
      closedBall c₀ ((3/2)*d) ∪ closedBall c₁ ((3/2)*d) ⊆
        ball p.2.1.1 cut ∩ OpenD2 ∧
      ∃ (q₀ q₁ : ℝ) (A₀ A₁ : Cdx25B2RegularAnnulus M),
        0 < q₀ ∧ q₀ ≤ 1/2 ∧ 0 < q₁ ∧ q₁ ≤ 1/2 ∧
        A₀.F = (G.C p.1).disc.extMap ∘ affDisc4D c₀ d ∘ scaleV4D q₀ ∧
        A₁.F = (G.C p.1).disc.extMap ∘ affDisc4D c₁ d ∘ scaleV4D q₁ ∧
        Disjoint (A₀.F '' cdx25B_annulus) (A₁.F '' cdx25B_annulus) ∧
        Disjoint (A₀.F '' cdx25B_annulus ∪ A₁.F '' cdx25B_annulus)
          (s2bZopen Qv S1 ∪ s2bZcore sep p.1) ∧
        Disjoint (A₀.F '' cdx25B_annulus ∪ A₁.F '' cdx25B_annulus)
          (v6StepDKbB Qv) ∧
        HasControlDiameter r (extra05_r1WhitRadius η_fill)
          (A₀.F '' cdx25B_annulus ∪ A₁.F '' cdx25B_annulus) := by
  classical
  let C := G.C p.1
  let z : Euc2 := p.2.1.1
  obtain ⟨δ,ε,hδ,hε,_,hLocal⟩ := disc_framing_uniform_local_inj_v3 C.disc
  have hz : ‖z‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
  let s := min (cut/4) (min (δ/8) ((1-‖z‖)/4))
  have hs : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hsCut : s ≤ cut/4 := min_le_left _ _
  have hsδ : s ≤ δ/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hs1 : s ≤ (1-‖z‖)/4 := (min_le_right _ _).trans (min_le_right _ _)
  let c₀ := z + s • e
  let c₁ := z - s • e
  let d := s/4
  have hd : 0 < d := by dsimp [d]; positivity
  have hn : ‖s • e‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.le, he, mul_one]
  have hN₀ : ‖c₀-z‖ = s := by dsimp [c₀]; rw [add_sub_cancel_left,hn]
  have hN₁ : ‖c₁-z‖ = s := by
    dsimp [c₁]
    rw [show z - s • e - z = -(s • e) by abel, norm_neg,hn]
  have hU : ‖c₀‖ + (3/2)*d < 1 := by
    have h := norm_add_le z (s • e)
    rw [hn] at h
    dsimp [c₀,d]; linarith
  have hV : ‖c₁‖ + (3/2)*d < 1 := by
    have h := norm_sub_le z (s • e)
    rw [hn] at h
    dsimp [c₁,d]; linarith
  have hDist : ‖c₀-c₁‖ = 2*s := by
    rw [show c₀-c₁ = (2:ℝ) • (s • e) by
      dsimp [c₀,c₁]; rw [two_smul]; abel, norm_smul,hn]
    norm_num
  have hSep : Disjoint (closedBall c₀ ((3/2)*d)) (closedBall c₁ ((3/2)*d)) := by
    rw [disjoint_left]
    intro w hw₀ hw₁
    rw [mem_closedBall,dist_eq_norm] at hw₀ hw₁
    have h := norm_sub_le_norm_sub_add_norm_sub c₀ w c₁
    rw [norm_sub_rev c₀ w,hDist] at h
    dsimp [d] at *
    linarith
  have hNear (w : Euc2)
      (hw : w ∈ closedBall c₀ ((3/2)*d) ∪ closedBall c₁ ((3/2)*d)) :
      ‖w-z‖ ≤ s + (3/2)*d := by
    rcases hw with hw|hw
    · have h := norm_sub_le_norm_sub_add_norm_sub w c₀ z
      rw [hN₀] at h
      rw [mem_closedBall,dist_eq_norm] at hw
      linarith
    · have h := norm_sub_le_norm_sub_add_norm_sub w c₁ z
      rw [hN₁] at h
      rw [mem_closedBall,dist_eq_norm] at hw
      linarith
  have hRoom : closedBall c₀ ((3/2)*d) ∪ closedBall c₁ ((3/2)*d) ⊆ ball z cut ∩ OpenD2 := by
    intro w hw
    have hn' := hNear w hw
    have hnorm := norm_add_le (w-z) z
    rw [sub_add_cancel] at hnorm
    refine ⟨mem_ball.mpr ?_, mem_ball_zero_iff.mpr ?_⟩
    · rw [dist_eq_norm]; dsimp [d] at hn'; linarith
    · dsimp [d] at hn'; linarith
  have hBand (w : ClosedD2)
      (hw : w ∈ cdxSolUltra_sourceBand c₀ d ∪ cdxSolUltra_sourceBand c₁ d) :
      w.1 ∈ closedBall c₀ ((3/2)*d) ∪ closedBall c₁ ((3/2)*d) := by
    rcases hw with hw|hw
    · exact Or.inl (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw.2))
    · exact Or.inr (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw.2))
  have hInj : InjOn C.disc.core (cdxSolUltra_sourceBand c₀ d ∪ cdxSolUltra_sourceBand c₁ d) := by
    intro w hw w' hw' heq
    by_contra hne
    have hdist : ‖w.1-w'.1‖ < δ := by
      have h := norm_sub_le_norm_sub_add_norm_sub w.1 z w'.1
      rw [norm_sub_rev z w'.1] at h
      have h₀ := hNear w.1 (hBand w hw)
      have h₁ := hNear w'.1 (hBand w' hw')
      dsimp [d] at h₀ h₁
      linarith
    exact hLocal w w' 0 0 hdist (by simpa using hε) (by simpa using hε) (Or.inl hne)
      ((C.disc.extMap_eq (w,⟨0,mem_closedBall_self zero_le_one⟩)).trans
        (heq.trans (C.disc.extMap_eq (w',⟨0,mem_closedBall_self zero_le_one⟩)).symm))
  have hBSep : Disjoint (cdxSolUltra_sourceBand c₀ d) (cdxSolUltra_sourceBand c₁ d) :=
    disjoint_left.mpr fun w hw hw' => disjoint_left.mp hSep
      (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw.2))
      (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw'.2))
  let Z := s2bZopen Qv S1 ∪ s2bZcore sep p.1
  have hZcl : IsClosed Z :=
    (((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull) |>.union
        ((SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 p.1.1).union
          (s2b_isClosed_iUnion_MA1_exactDualCore sep))
  have hClear (w : ClosedD2) (hw : w ∈ cdxSolUltra_sourceBand c₀ d ∪ cdxSolUltra_sourceBand c₁ d) :
      C.disc.core w ∉ Z := by
    rintro (hm|hm)
    · exact G.open_disj p.1 w (hRoom (hBand w hw)).2 hm
    · exact disjoint_left.mp (G.core_disj p.1) ⟨w,rfl⟩ hm
  obtain ⟨q₀,q₁,A₀,A₁,hq₀,hq₀',hq₁,hq₁',hF₀,hF₁,hSub,hClear',hSep'⟩ :=
    cdxSolUltra_twoFlank_sourceCollars C c₀ c₁ hd hU hV hBSep hInj hZcl hClear
  have hWall : v6StepDKbB Qv ⊆ Z := by
    intro x hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l,Or.inr hl⟩)))))
  have hInit (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      HasControlDiameter r (extra05_r1WhitRadius η_fill)
        (range (s2bInitCap sep x).disc.framing) := by
    rcases x with ⟨k, ⟨j | j,h⟩⟩
    · exact (sep.hCpar_small k j h).1
    · exact (sep.hCpar_small k j h).2
  refine ⟨s,hs,by linarith, hSep,hRoom,q₀,q₁,A₀,A₁,hq₀,hq₀',hq₁,hq₁',hF₀,hF₁,
    hSep',hClear',hClear'.mono_right hWall,(hInit p.1).mono (hSub.trans (G.sub p.1))⟩

end ActualSelection

#print axioms cdxSolUltra_twoFlank_sourceCollars
#print axioms cdxSolUltra_actual_selected_twoFlank_sourceCollars

end Poincare4DModern.Core
