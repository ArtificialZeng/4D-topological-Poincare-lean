import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02S1_KeptFramesAfterTransfer4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02E_FlankTransferOriginalHitAudit4D

/-! The collars outside the two moved flanks have the full closed normal
disk of the kept source map, on both end faces. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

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

private abbrev Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

private abbrev dir : Euc2 := WithLp.toLp 2 ![0,1]

private theorem site_spacing
    {c : Euc2} {s : ℝ} (hs : 0 < s) (w : Option Bool → ClosedD2)
    (h0 : (w none).1 = c) (hp : (w (some true)).1 = c + s • dir)
    (hm : (w (some false)).1 = c - s • dir) :
    (∀ b, dist (w b).1 c ≤ s) ∧
    ∀ i j, i ≠ j → s ≤ dist (w i).1 (w j).1 := by
  have he : ‖dir‖ = 1 := by rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]; simp
  have hn : ‖s • dir‖ = s := by rw [norm_smul,Real.norm_of_nonneg hs.le,he,mul_one]
  have d0 : dist (w (some true)).1 (w none).1 = s := by rw [hp,h0,dist_eq_norm,add_sub_cancel_left,hn]
  have d1 : dist (w (some false)).1 (w none).1 = s := by
    rw [hm,h0,dist_eq_norm,show c - s • dir - c = -(s • dir) by abel,norm_neg,hn]
  have d2 : dist (w (some true)).1 (w (some false)).1 = 2*s := by
    rw [hp,hm,dist_eq_norm,show c + s • dir - (c - s • dir) = (2:ℝ) • (s • dir) by rw [two_smul]; abel,
      norm_smul,hn,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · intro b
    rw [← h0]
    rcases b with (_|_|_) <;> first | exact d0.le | exact d1.le | simpa using hs.le
  · intro i j hne
    have d0' := (dist_comm (w none).1 (w (some true)).1).trans d0
    have d1' := (dist_comm (w none).1 (w (some false)).1).trans d1
    have d2' := (dist_comm (w (some false)).1 (w (some true)).1).trans d2
    rcases i with (_|_|_) <;> rcases j with (_|_|_) <;>
      first | exact False.elim (hne rfl) | exact d0.ge | exact d1.ge | exact d0'.ge | exact d1'.ge |
        (rw [d2]; linarith) | (rw [d2']; linarith)

omit [SecondCountableTopology M] in
private theorem annulus_of_kept_band {Kobs : Set M} {bd : FramedDiskBoundary M Kobs}
    (C : SmoothCap4D bd) (Kdom : Set ClosedD2) (u : Euc2) {d : ℝ} (hd : 0 < d)
    (hu : ‖u‖ + (3/2)*d < 1)
    (hBand : ∀ q : ClosedD2, d ≤ dist q.1 u → dist q.1 u ≤ (3/2)*d → q ∈ Kdom)
    (hInj : InjOn C.disc.extMap (handleToEuc4 '' {q : StandardHandle | q.1 ∈ Kdom})) :
    ∃ A : Cdx25B2RegularAnnulus M, A.F = C.disc.extMap ∘ affDisc4D u d ∧
      A.F '' cdx25B_annulus ⊆ C.disc.framing '' {q : StandardHandle | q.1.1 ∈ OpenD2 ∧ q.1 ∈ Kdom} := by
  let J := affDisc4D u d
  obtain ⟨V,hV,hbox,hreg⟩ := C.exists_open_bij_fderiv
  obtain ⟨hOpen,hcd,hbij⟩ := cdx25B2_precomp_regular isOpen_univ hV
    C.disc.contMDiff_extMap.contMDiffOn hreg (contDiff_affDisc4D u d).contDiffOn
    (fun z _ => affDisc4D_bijective_fderiv u hd.ne' z)
  have param (z : Euc4) (hz : z ∈ cdx25B_annulus) : ∃ q : StandardHandle,
      J z = handleToEuc4 q ∧ q.1.1 ∈ OpenD2 ∧ q.1 ∈ Kdom := by
    let a := u + d • (euc4ToEuc2Prod z).1
    have hn : ‖a‖ < 1 := (norm_add_le _ _).trans_lt (by
      rw [norm_smul,Real.norm_of_nonneg hd.le]; linarith [mul_le_mul_of_nonneg_left hz.2.1 hd.le])
    let q : StandardHandle := (⟨a,mem_closedBall_zero_iff.mpr hn.le⟩,
      ⟨(euc4ToEuc2Prod z).2,mem_closedBall_zero_iff.mpr hz.2.2⟩)
    have hdist : dist q.1.1 u = d * ‖(euc4ToEuc2Prod z).1‖ := by
      change dist a u = _
      rw [dist_eq_norm,show a - u = d • (euc4ToEuc2Prod z).1 by dsimp [a]; abel,norm_smul,Real.norm_of_nonneg hd.le]
    exact ⟨q,rfl,mem_ball_zero_iff.mpr hn,hBand q.1 (by rw [hdist]; linarith [mul_le_mul_of_nonneg_left hz.1 hd.le])
      (by rw [hdist]; linarith [mul_le_mul_of_nonneg_left hz.2.1 hd.le])⟩
  refine ⟨⟨_,_,hOpen,?_,hcd,hbij,?_⟩,rfl,?_⟩
  · intro z hz
    obtain ⟨q,he,_,_⟩ := param z hz
    refine ⟨trivial,hbox ?_⟩
    change ‖(euc4ToEuc2Prod (J z)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (J z)).2‖ ≤ 1
    rw [he,euc4ToEuc2Prod_handleToEuc4]
    exact ⟨mem_closedBall_zero_iff.mp q.1.2,mem_closedBall_zero_iff.mp q.2.2⟩
  · intro z hz y hy he
    obtain ⟨q,hq,_,hqK⟩ := param z hz
    obtain ⟨v,hv,_,hvK⟩ := param y hy
    exact (show LeftInverse (affDisc4DInv u d) J from affDisc4D_leftInv u hd.ne').injective
      (hInj ⟨q,hqK,hq.symm⟩ ⟨v,hvK,hv.symm⟩ he)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,hq,ho,hK⟩ := param z hz
    exact ⟨q,⟨ho,hK⟩,(C.disc.extMap_eq q).symm.trans (congrArg C.disc.extMap hq.symm)⟩

/-- Both pole-marked flanks of the wall-chart transfer carry regular source
collars with the full physical normal parameter. Each lies entirely in the
branch's separated kept body and misses its Stage-1 and wall obstacles. -/
theorem cdxAstraV3B_full_framed_transferred_flanks
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (D : CdxAstraV3BDonorFamily Sel) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (θ₀ e₀ limit : S2BPuncIdx Sel → ℝ) (hlimit : ∀ p, 0 < limit p) :
    let target (p : S2BPuncIdx Sel) := swCaseAAltRealWallChart Qv
      (cdxAstra25_partnerBase Sel p) (Real.arcsin (-(8*D.num.offset p)))
      (θ₀ p) (e₀ p) (WithLp.toLp 2 ![1,0,0,0])
    ∃ (C : ∀ x : Idx (sep := sep), SmoothCap4D (s2bParBdry x))
      (s : S2BPuncIdx Sel → ℝ) (w : S2BPuncIdx Sel → Option Bool → ClosedD2)
      (A : S2BPuncIdx Sel → Bool → Cdx25B2RegularAnnulus M),
      let kept := cdxAstraV3B_keptAfterTransfers Sel s w
      let B (x : Idx (sep := sep)) := (C x).disc.framing '' {q : StandardHandle | q.1 ∈ kept x}
      (∀ p, 0 < s p ∧ s p < limit p) ∧
      (∀ p : S2BPuncIdx Sel, (C p.1).disc.core p.2.1 = target p) ∧
      (∀ p b, (C p.1).disc.core (w p (some b)) = ((R b).torus p).torusMap (torusChordMap 0)) ∧
      (∀ p b, (A p b).F = (C p.1).disc.extMap ∘ affDisc4D (w p (some b)).1 (s p/4)) ∧
      (∀ p b, (A p b).F '' cdx25B_annulus ⊆ B p.1) ∧
      (∀ p b, Disjoint ((A p b).F '' cdx25B_annulus)
        ((S1.T p.1.1).stage.toThickened.thickening ∪ v0Stage4Obs Qv)) ∧
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ x, B x) ∧
      (∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (range (C x).disc.framing)) := by
  classical
  intro target
  let lim (p : S2BPuncIdx Sel) := min (limit p) ((1 - ‖p.2.1.1‖)/2)
  have hlim (p) : 0 < lim p := lt_min (hlimit p) (by
    have hu := (Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2
    linarith)
  obtain ⟨cut,hcut,hsep⟩ := cdxSolUltra_sourceFlank_separated_cutoffs lim hlim
  obtain ⟨C,s,w,hs,hw,hwall,hpole,hInj,hPair,hLF,hClosed,hObs,_,_,hDiam,_⟩ :=
    cdxAstraV3B_kept_frames_after_three_transfers hFull probe hClear hExt D R θ₀ e₀
      (fun p => cut p/2) (fun p => half_pos (hcut p).1)
  let kept := cdxAstraV3B_keptAfterTransfers Sel s w
  have layout (p) := site_spacing (hs p).1 (w p) (congrArg Subtype.val (hw p).1) (hw p).2.1 (hw p).2.2
  have atBand (p : S2BPuncIdx Sel) (b : Bool) (z : ClosedD2)
      (hlo : s p/4 ≤ dist z.1 (w p (some b)).1)
      (hhi : dist z.1 (w p (some b)).1 ≤ (3/2)*(s p/4)) : z ∈ kept p.1 := by
    intro v j
    let q : S2BPuncIdx Sel := ⟨p.1,v⟩
    change s q/4 ≤ ‖z.1 - (w q j).1‖
    rw [← dist_eq_norm]
    by_cases eq : v = p.2
    · have hq : q = p := by subst v; rfl
      rw [hq]
      by_cases hj : some b = j
      · rwa [← hj]
      · have h := (layout p).2 _ _ hj
        have htri := dist_triangle_left (w p (some b)).1 (w p j).1 z.1
        linarith [(hs p).1]
    · have h₀ := hsep p.1 p.2 v (Ne.symm eq)
      have h₁ := hsep p.1 v p.2 eq
      change 2*cut p < ‖p.2.1.1 - q.2.1.1‖ at h₀
      change 2*cut q < ‖q.2.1.1 - p.2.1.1‖ at h₁
      rw [← dist_eq_norm] at h₀ h₁
      rw [dist_comm] at h₁
      have hpc := (layout p).1 (some b)
      have hqc := (layout q).1 j
      have ht₁ := dist_triangle p.2.1.1 (w p (some b)).1 z.1
      have ht₂ := dist_triangle p.2.1.1 z.1 q.2.1.1
      have ht₃ := dist_triangle z.1 (w q j).1 q.2.1.1
      rw [dist_comm p.2.1.1 (w p (some b)).1,dist_comm (w p (some b)).1 z.1] at ht₁
      linarith [(hs p).2,(hs q).2]
  have room (p : S2BPuncIdx Sel) (b : Bool) : ‖(w p (some b)).1‖ + (3/2)*(s p/4) < 1 := by
    have hp := (layout p).1 (some b)
    rw [dist_eq_norm] at hp
    have hn := norm_sub_le_norm_sub_add_norm_sub (w p (some b)).1 p.2.1.1 0
    simp only [sub_zero] at hn
    have h : cut p ≤ (1 - ‖p.2.1.1‖)/2 := (hcut p).2.trans (min_le_right _ _)
    linarith only [hp,hn,h,(hs p).2,(hs p).1]
  choose A hA hSub using fun p b =>
    annulus_of_kept_band (C p.1) (kept p.1) (w p (some b)).1 (by linarith [(hs p).1] : 0 < s p/4)
      (room p b) (atBand p b) (hInj p.1)
  refine ⟨C,s,w,A,fun p => ⟨(hs p).1,?_⟩,hwall,hpole,hA,?_,?_,hPair,hLF,hClosed,hDiam⟩
  · exact ((hs p).2.trans (half_lt_self (hcut p).1)).trans_le ((hcut p).2.trans (min_le_left _ _))
  · exact fun p b => (hSub p b).trans (image_mono fun _ h => h.2)
  · exact fun p b => (hObs p.1).mono_left (hSub p b)

#print axioms cdxAstraV3B_full_framed_transferred_flanks
end Poincare4DModern.Core
