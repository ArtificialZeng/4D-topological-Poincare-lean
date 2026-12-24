import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_41_WideTerminalRoom4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual framed smooth terminal offset disks on the wide carrier
body, with uniform control and signed pairings. Their boundary is the
offset parent boundary, not the selected shell longitude; a continuation
into a truncated terminal disk must still be constructed. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section AffineShift
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/- Generic constant normal shift construction adapted from the read-only
Pillar-B offset-cap section, without importing the separate overlay. -/
/-- Constant normal offset + scale `(u, v) ↦ (u, w + s • v)` on `attachingRegion` (`‖w‖ + s ≤ 1`). -/
def cdxUltra25B_offsetBdy {K_obs : Set M} (b : FramedDiskBoundary M K_obs)
    (w : (Euc 2)) {s : ℝ} (hs_pos : 0 < s) (hws : ‖w‖ + s ≤ 1) :
    FramedDiskBoundary M K_obs where
  map := fun p => b.map ⟨(p.1.1, ⟨w + s • p.1.2.1, mem_closedBall_zero_iff.mpr (by
    calc ‖w + s • p.1.2.1‖ ≤ ‖w‖ + ‖s • p.1.2.1‖ := norm_add_le _ _
      _ = ‖w‖ + s * ‖p.1.2.1‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      _ ≤ ‖w‖ + s * 1 := add_le_add_right (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) hs_pos.le) _
      _ ≤ 1 := by linarith)⟩), p.2⟩
  isEmbedding := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : (Euc 2)) 1)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (((isCompact_sphere (0 : (Euc 2)) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
        IsClosed attachingRegion).isCompact)
    let sh : attachingRegion → attachingRegion := fun p =>
      ⟨(p.1.1, ⟨w + s • p.1.2.1, mem_closedBall_zero_iff.mpr (by
        calc ‖w + s • p.1.2.1‖ ≤ ‖w‖ + ‖s • p.1.2.1‖ := norm_add_le _ _
          _ = ‖w‖ + s * ‖p.1.2.1‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
          _ ≤ ‖w‖ + s * 1 := add_le_add_right (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) hs_pos.le) _
          _ ≤ 1 := by linarith)⟩), p.2⟩
    have hcont : Continuous sh :=
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_const.add ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).const_smul s)).subtype_mk _)).subtype_mk _
    have hinj : Injective sh := fun p₁ p₂ hEq => by
      have hp := congrArg Subtype.val hEq
      have h1 := (Prod.mk.inj hp).1
      have h2 := add_left_cancel (congrArg Subtype.val (Prod.mk.inj hp).2)
      exact Subtype.ext (Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) hs_pos.ne' h2)))
    exact b.isEmbedding.comp (hcont.isClosedEmbedding hinj).isEmbedding
  disjoint_obstacle := disjoint_left.mpr fun _ hmem hK => by
    rcases hmem with ⟨p, rfl⟩; exact disjoint_left.mp b.disjoint_obstacle (mem_range_self _) hK

/-- Constant normal offset + scale `(u, v) ↦ C.extMap (u, w + s • v)` of a `SmoothCap4D b`. -/
def cdxUltra25B_offsetCap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (w : (Euc 2)) {s : ℝ} (hs_pos : 0 < s) (hws : ‖w‖ + s ≤ 1) :
    SmoothCap4D (cdxUltra25B_offsetBdy b w hs_pos hws) := by
  let offH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨w + s • p.2.1, mem_closedBall_zero_iff.mpr (by
      calc ‖w + s • p.2.1‖ ≤ ‖w‖ + ‖s • p.2.1‖ := norm_add_le _ _
        _ = ‖w‖ + s * ‖p.2.1‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        _ ≤ ‖w‖ + s * 1 := add_le_add_right (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hs_pos.le) _
        _ ≤ 1 := by linarith)⟩)
  have hoffH_cont : Continuous offH :=
    continuous_fst.prodMk ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).const_smul s)).subtype_mk _)
  have hoffH_inj : Injective offH := fun p₁ p₂ hEq =>
    Prod.ext (Prod.mk.inj hEq).1 (Subtype.ext (smul_right_injective (Euc 2) hs_pos.ne'
      (add_left_cancel (congrArg Subtype.val (Prod.mk.inj hEq).2))))
  let offL : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (s • euc4SndCLM))
  let offE : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (0, w) + offL z
  have hoffE_apply (z : Euc4) : offE z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, w + s • (euc4ToEuc2Prod z).2) := by
    change euc2ProdToEuc4CLM (0, w) + euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, s • (euc4ToEuc2Prod z).2) = _
    rw [← map_add]
    change euc2ProdToEuc4CLM ((0, w) + ((euc4ToEuc2Prod z).1, s • (euc4ToEuc2Prod z).2)) =
      euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, w + s • (euc4ToEuc2Prod z).2)
    congr 1
    exact Prod.ext (zero_add _) rfl
  have hoffE_H (p : StandardHandle) : offE (handleToEuc4 p) = handleToEuc4 (offH p) := by
    rw [hoffE_apply]; simp [offH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hoffL_bij : Function.Bijective offL := by
    let invL : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (s⁻¹ • euc4SndCLM))
    refine ⟨LeftInverse.injective (g := invL) fun z => ?_, RightInverse.surjective (g := invL) fun z => ?_⟩
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod (invL (offL z)), ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      congr 1; ext i <;> simp [offL, invL, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4, hs_pos.ne']
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod (offL (invL z)), ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      congr 1; ext i <;> simp [offL, invL, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4, hs_pos.ne']
  let D' : CInfFramedDisc (cdxUltra25B_offsetBdy b w hs_pos hws) :=
    { framing := ⟨fun p => C.disc.framing (offH p), C.disc.framing.continuous.comp hoffH_cont⟩
      agrees_boundary := fun p => C.disc.agrees_boundary ⟨offH p.1, p.2⟩
      disjoint_K := disjoint_left.mpr fun _ hmem hK => by
        rcases hmem with ⟨p, rfl⟩; exact disjoint_left.mp C.disc.disjoint_K (mem_range_self (offH p)) hK
      locally_injective := fun p => by
        obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (offH p)
        exact ⟨offH ⁻¹' U, hoffH_cont.continuousAt.preimage_mem_nhds hU, fun x hx y hy h => hoffH_inj (hinj hx hy h)⟩
      extMap := C.disc.extMap ∘ offE
      contMDiff_extMap := C.disc.contMDiff_extMap.comp (contDiff_const.add offL.contDiff).contMDiff
      extMap_eq := fun p => by
        change C.disc.extMap (offE (handleToEuc4 p)) = C.disc.framing (offH p)
        rw [hoffE_H p, C.disc.extMap_eq] }
  refine { disc := D', bij_fderiv := fun p => ?_, open_disj_bdy := ?_ }
  · have hq := hoffE_H p
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (offH p))) ∘ C.disc.extMap)
        (handleToEuc4 (offH p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := C.disc.extMap (handleToEuc4 (offH p)))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hd1' : HasFDerivAt (chartAt Euc4 (C.disc.extMap (handleToEuc4 (offH p))) ∘ C.disc.extMap)
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (offH p))) ∘ C.disc.extMap) (handleToEuc4 (offH p)))
        (offE (handleToEuc4 p)) := hq.symm ▸ hd1.hasFDerivAt
    have hd2 : HasFDerivAt offE offL (handleToEuc4 p) := by
      change HasFDerivAt ((fun _ : Euc4 => euc2ProdToEuc4 (0, w)) + ⇑offL) offL (handleToEuc4 p)
      simpa using (hasFDerivAt_const (euc2ProdToEuc4 (0, w)) (handleToEuc4 p)).add offL.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (offE (handleToEuc4 p))) ∘
      C.disc.extMap) ∘ offE) (handleToEuc4 p))
    rw [hq, (hd1'.comp (handleToEuc4 p) hd2).fderiv]
    exact (C.bij_fderiv (offH p)).comp hoffL_bij
  · refine C.open_disj_bdy.mono ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩; exact ⟨offH p, hp, rfl⟩
    · rintro _ ⟨p, rfl⟩; exact mem_range_self _

lemma cdxUltra25B_offsetCap_coreMap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (w : (Euc 2)) {s : ℝ} (hs_pos : 0 < s) (hws : ‖w‖ + s ≤ 1) :
    discCoreMap4D (cdxUltra25B_offsetCap C w hs_pos hws).disc = discOffsetCore4D C.disc w := by
  funext u
  change C.disc.extMap (euc2ProdToEuc4 (0, w) + euc2ProdToEuc4CLM ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1,
    s • (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2)) = C.disc.extMap (euc2ProdToEuc4 (u, w))
  congr 1
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  change euc2ProdToEuc4CLM (0, w) + euc2ProdToEuc4CLM (u, 0) = euc2ProdToEuc4CLM (u, w)
  rw [← map_add]; simp

lemma cdxUltra25B_offsetCap_range_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (w : (Euc 2)) {s : ℝ} (hs_pos : 0 < s) (hws : ‖w‖ + s ≤ 1) :
    range (cdxUltra25B_offsetCap C w hs_pos hws).disc.framing ⊆ range C.disc.framing := by
  rintro _ ⟨p, rfl⟩; exact mem_range_self _

end AffineShift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Every sufficiently small nonzero signed normal offset, with small
positive width, supplies a smooth framed terminal disk. Full actual
carrier clearance, finite double points, inner cap-boundary clearance,
open exact-neck/slab clearance and all signed filled pairings are
proved together on the same disk. -/
theorem cdxUltra25B_exists_wide_terminal_offset_caps
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (B : CdxUltra25WideBodyData GN) :
    ∃ d : Qv.Q.S.κ → ℝ, (∀ l, 0 < d l ∧ d l ≤ 1/25) ∧
      ∀ (l : Qv.Q.S.κ) (v : ClosedD2) (s : ℝ) (hs : 0 < s)
        (hvs : ‖(v : Euc 2)‖ + s ≤ 1),
        ‖(v : Euc 2)‖ + s ≤ d l → (v : Euc 2) 1 ≠ 0 →
        let C := cdxUltra25B_offsetCap (sep.M_B1 l) v.1 hs hvs
        C.disc.doublePoints.Finite ∧
        HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C.disc.framing) ∧
        Disjoint (Set.range C.disc.framing) (cdxUltra25B_wideTerminalObs B) ∧
        Disjoint (C.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2}) (v0AllCapBdy Qv) ∧
        (∀ m, Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
        (∀ m (u w : ClosedD2), C.disc.core u = (sep.M_B1 m).disc.core w →
          ‖(u : Euc 2)‖ < 1/2 ∧ ‖(w : Euc 2)‖ < 1/2) ∧
        (∀ m (u w : ClosedD2), C.disc.core u = (sep.M_B1 m).disc.core w →
          IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 w.1) ∧
        (∀ m, Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
  obtain ⟨d₀,hd₀,hTube,hBdy,hNS⟩ := cdxUltra25B_exists_wide_terminal_room hFull B
  obtain ⟨e,he,hDP,_,hPair⟩ := r2b_sep_simultaneous_childA_thresholds (fun _ => le_rfl) Qv hLift sep
  let d := fun l => min (d₀ l) (e l)
  refine ⟨d,fun l => ⟨lt_min (hd₀ l).1 (he l).1,(min_le_left _ _).trans (hd₀ l).2⟩,?_⟩
  intro l v s hs hvs hd hn C
  have hvs0 : ‖(v : Euc 2)‖ + s ≤ d₀ l := hd.trans (min_le_left _ _)
  have hve : ‖(v : Euc 2)‖ < e l :=
    (lt_add_of_pos_right _ hs).trans_le (hd.trans (min_le_right _ _))
  have hvnz : 0 < ‖(v : Euc 2)‖ := norm_pos_iff.mpr (fun hv => hn (by rw [hv]; rfl))
  have hCoreMap : discCoreMap4D C.disc = discOffsetCore4D (sep.M_B1 l).disc v.1 :=
    cdxUltra25B_offsetCap_coreMap (sep.M_B1 l) v.1 hs hvs
  have hCore (u : ClosedD2) : C.disc.core u = (sep.M_B1 l).disc.framing (u,v) := by
    change (sep.M_B1 l).disc.framing (u,_) = _
    congr 1
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change v.1 + s • (0 : Euc 2) = v.1
      simp
  have hSlice : C.disc.core = SwarmV5.swarmDiscSlice (sep.M_B1 l).disc v :=
    ContinuousMap.ext hCore
  have hCoreEq (u : ClosedD2) : C.disc.core u = discOffsetCore4D (sep.M_B1 l).disc v.1 u.1 :=
    (hCore u).trans ((sep.M_B1 l).disc.extMap_eq (u,v)).symm
  have hFinite : C.disc.doublePoints.Finite := by
    refine (hDP l v hve).1.subset ?_
    rintro ⟨u,w⟩ ⟨hne,hh⟩
    exact ⟨hne,(hCoreEq u).symm.trans (hh.trans (hCoreEq w))⟩
  have hSub : Set.range C.disc.framing ⊆
      (sep.M_B1 l).disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ d₀ l} := by
    rintro _ ⟨p,rfl⟩
    have hNorm : ‖v.1 + s • p.2.1‖ ≤ ‖v.1‖ + s := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg hs.le]
      exact add_le_add_right (mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.mp p.2.2)) _
    let q : StandardHandle := (p.1,⟨v.1+s • p.2.1,mem_closedBall_zero_iff.mpr (hNorm.trans hvs)⟩)
    exact ⟨q,hNorm.trans hvs0,rfl⟩
  have hBdy' : Disjoint (C.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2}) (v0AllCapBdy Qv) :=
    (hBdy l).mono_left (by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨(u,v),⟨hu.le.trans (by norm_num),(le_add_of_nonneg_right hs.le).trans hvs0⟩,(hCore u).symm⟩)
  have hNS' (m : Qv.Q.S.κ) :
      Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ hh
    exact hNS l u v (mem_ball_zero_iff.mp hu)
      ((le_add_of_nonneg_right hs.le).trans hvs0) hn m ((hCore u) ▸ hh)
  refine ⟨hFinite,extra05E_sub25_childA_small η_fill (sep.validMB1.hSmall l)
      (cdxUltra25B_offsetCap_range_sub (sep.M_B1 l) v.1 hs hvs),
    (hTube l).mono_left hSub,hBdy',hNS',?_,?_,?_⟩
  · intro m u w hh
    exact (hPair l m v hvnz hve).1 u w ((hCoreEq u).symm.trans hh)
  · intro m u w hh
    rw [hCoreMap]
    exact (hPair l m v hvnz hve).2.1 u w ((hCoreEq u).symm.trans hh)
  · intro m
    rw [hCoreMap,hSlice]
    exact (hPair l m v hvnz hve).2.2

#print axioms cdxUltra25B_offsetBdy
#print axioms cdxUltra25B_offsetCap
#print axioms cdxUltra25B_offsetCap_coreMap
#print axioms cdxUltra25B_offsetCap_range_sub
#print axioms cdxUltra25B_exists_wide_terminal_offset_caps
end Poincare4DModern.Core
