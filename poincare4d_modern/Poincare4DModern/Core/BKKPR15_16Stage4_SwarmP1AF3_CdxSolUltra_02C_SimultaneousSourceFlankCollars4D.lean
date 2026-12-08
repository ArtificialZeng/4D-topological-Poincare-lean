import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02A_ActualTwoFlankSourceCollars4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01A_ActualSelectionWallGuard4D

/-!
# Simultaneous relative two-flank source collars

For any open neighborhood of the selected center, choose both full framed
source collars in that neighborhood, not merely their core curves. Using
the actual locally finite clean transverse chart family gives simultaneous
closed flank carriers, pairwise disjoint across crossings, and a closed
union avoiding both M1 core families. These are pre-surgery collars in
the original source coordinates; no connector or new wall contact is
asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

/-- The selected two source flanks may be made inside ANY supplied open
room containing the selected core image. Both closed four-dimensional
annular collars, including every point of each rim, lie in the room
and in the original full framing. -/
theorem cdxSolUltra_selected_twoFlanks_relative_openRoom
    (p : S2BPuncIdx Sel) (e : Euc2) (he : ‖e‖ = 1) (cut : ℝ) (hcut : 0 < cut)
    (U : Set M) (hUroom : IsOpen U) (hCenter : (G.C p.1).disc.core p.2.1 ∈ U) :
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
        A₀.F '' cdx25B_annulus ∪ A₁.F '' cdx25B_annulus ⊆
          U ∩ range (G.C p.1).disc.framing := by
  classical
  let C := G.C p.1
  let z : Euc2 := p.2.1.1
  obtain ⟨δ,ε,hδ,hε,_,hLocal⟩ := disc_framing_uniform_local_inj_v3 C.disc
  have hz : ‖z‖ < 1 := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
  have hc : Continuous C.zeroSheetPush := C.disc.contMDiff_extMap.continuous.comp
    (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hzmem : C.zeroSheetPush z ∈ U := by
    rw [show C.zeroSheetPush z = C.disc.core p.2.1 from C.zeroSheetPush_eq_core p.2.1]
    exact hCenter
  obtain ⟨a,ha,hRoomA⟩ := Metric.isOpen_iff.mp (hUroom.preimage hc) z hzmem
  let cut' := min cut a
  have hcut' : 0 < cut' := lt_min hcut ha
  let s := min (cut'/4) (min (δ/8) ((1-‖z‖)/4))
  have hs : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hsCut : s ≤ cut'/4 := min_le_left _ _
  have hca : cut' ≤ cut := min_le_left _ _
  have hcb : cut' ≤ a := min_le_right _ _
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
  have hClear (w : ClosedD2) (hw : w ∈ cdxSolUltra_sourceBand c₀ d ∪ cdxSolUltra_sourceBand c₁ d) :
      C.disc.core w ∉ Uᶜ := by
    have hw' : w.1 ∈ ball z a := by
      rw [mem_ball,dist_eq_norm]
      have hh := hNear w.1 (hBand w hw)
      dsimp [d] at hh; linarith
    have h := hRoomA hw'
    change C.zeroSheetPush w.1 ∈ U at h
    rw [C.zeroSheetPush_eq_core w] at h
    exact fun hn => hn h
  obtain ⟨q₀,q₁,A₀,A₁,hq₀,hq₀',hq₁,hq₁',hF₀,hF₁,hSub,hClear',hSep'⟩ :=
    cdxSolUltra_twoFlank_sourceCollars C c₀ c₁ hd hU hV hBSep hInj hUroom.isClosed_compl hClear
  exact ⟨s,hs,by linarith,hSep,hRoom,q₀,q₁,A₀,A₁,hq₀,hq₀',hq₁,hq₁',hF₀,hF₁,hSep',
    fun _ h => ⟨by_contra fun hn => disjoint_left.mp hClear' h hn,hSub h⟩⟩

/-- All original selected crossings receive their two complete framed source
collars at once. The collection of crossing carriers is locally finite,
with pairwise disjoint compact members and a closed union avoiding the
exact M1 core obstacles and the full literal B wall. This yields a
controlled, globally closed pre-surgery obstacle suitable for simultaneous
later donor-cap threshold estimates. -/
theorem cdxSolUltra_simultaneous_twoFlank_sourceCollars
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (δ : ControlRadius) (e : S2BPuncIdx Sel → Euc2) (he : ∀ p, ‖e p‖ = 1)
    (cut : S2BPuncIdx Sel → ℝ) (hcut : ∀ p, 0 < cut p) :
    ∃ (s q₀ q₁ : S2BPuncIdx Sel → ℝ) (A₀ A₁ : S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
      let B (p : S2BPuncIdx Sel) := (A₀ p).F '' cdx25B_annulus ∪ (A₁ p).F '' cdx25B_annulus
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ p, B p) ∧
      (∀ m, Disjoint (⋃ p, B p)
        (range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (⋃ p, B p) (v6StepDKbB Qv) ∧
      ∀ p, 0 < s p ∧ s p < cut p ∧
        let c₀ := p.2.1.1 + s p • e p
        let c₁ := p.2.1.1 - s p • e p
        let d := s p / 4
        Disjoint (closedBall c₀ ((3/2)*d)) (closedBall c₁ ((3/2)*d)) ∧
        closedBall c₀ ((3/2)*d) ∪ closedBall c₁ ((3/2)*d) ⊆
          ball p.2.1.1 (cut p) ∩ OpenD2 ∧
        0 < q₀ p ∧ q₀ p ≤ 1/2 ∧ 0 < q₁ p ∧ q₁ p ≤ 1/2 ∧
        (A₀ p).F = (G.C p.1).disc.extMap ∘ affDisc4D c₀ d ∘ scaleV4D (q₀ p) ∧
        (A₁ p).F = (G.C p.1).disc.extMap ∘ affDisc4D c₁ d ∘ scaleV4D (q₁ p) ∧
        Disjoint ((A₀ p).F '' cdx25B_annulus) ((A₁ p).F '' cdx25B_annulus) ∧
        Disjoint (B p) (s2bZopen Qv S1 ∪ s2bZcore sep p.1 ∪
          s2bZcore sep (Sel.partner p.1 p.2).1) ∧
        B p ⊆ range (G.C p.1).disc.framing ∧
        HasControlDiameter r (extra05_r1WhitRadius η_fill) (B p) := by
  classical
  obtain ⟨U,T,hObs,hWall,hLF,hPair,_,_⟩ :=
    cdxSolUltra_actualSelection_controlledCleanCharts Sel hFull δ cut cut hcut hcut
  have hCenter (p : S2BPuncIdx Sel) :
      (G.C p.1).disc.core p.2.1 ∈ (T p).chart.imgOpenBall := by
    have h := (T p).chart.center_mem_imgOpenBall
    rwa [(T p).center_eq] at h
  have hFlanks (p : S2BPuncIdx Sel) :=
    cdxSolUltra_selected_twoFlanks_relative_openRoom p (e p) (he p) (cut p) (hcut p)
      (T p).chart.imgOpenBall (T p).chart.isOpen_imgOpenBall (hCenter p)
  choose s hs hs' hSep hRoom q₀ q₁ A₀ A₁ hq₀ hq₀' hq₁ hq₁' hF₀ hF₁ hD hSub using hFlanks
  let B (p : S2BPuncIdx Sel) := (A₀ p).F '' cdx25B_annulus ∪ (A₁ p).F '' cdx25B_annulus
  have hT (p : S2BPuncIdx Sel) : B p ⊆ (T p).chart.imgBall :=
    fun _ h => (T p).chart.imgOpenBall_subset_imgBall (hSub p h).1
  have hBLF : LocallyFinite B := hLF.subset hT
  have hBObs (p : S2BPuncIdx Sel) : Disjoint (B p)
      (s2bZopen Qv S1 ∪ s2bZcore sep p.1 ∪ s2bZcore sep (Sel.partner p.1 p.2).1) :=
    (hObs p).mono_left (hT p)
  have hInit (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (range (s2bInitCap sep x).disc.framing) := by
    rcases x with ⟨k, ⟨j | j,h⟩⟩
    · exact (sep.hCpar_small k j h).1
    · exact (sep.hCpar_small k j h).2
  refine ⟨s,q₀,q₁,A₀,A₁, ?_, hBLF, ?_, ?_, ?_, ?_⟩
  · intro p p' hne
    exact (hPair hne).mono (hT p) (hT p')
  · exact hBLF.isClosed_iUnion fun p =>
      ((cdx25B_regular_annulus_compact (A₀ p)).union
        (cdx25B_regular_annulus_compact (A₁ p))).isClosed
  · intro m
    apply disjoint_iUnion_left.mpr
    intro p
    exact (hBObs p).mono_right (fun _ h => Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m,h⟩))))
  · exact disjoint_iUnion_left.mpr fun p => (hWall p).mono_left (hT p)
  · intro p
    exact ⟨hs p,hs' p,hSep p,hRoom p,hq₀ p,hq₀' p,hq₁ p,hq₁' p,hF₀ p,hF₁ p,hD p,hBObs p,
      (hSub p).trans inter_subset_right,(hInit p.1).mono (((hSub p).trans inter_subset_right).trans (G.sub p.1))⟩

end ActualSelection

#print axioms cdxSolUltra_selected_twoFlanks_relative_openRoom
#print axioms cdxSolUltra_simultaneous_twoFlank_sourceCollars
end Poincare4DModern.Core
