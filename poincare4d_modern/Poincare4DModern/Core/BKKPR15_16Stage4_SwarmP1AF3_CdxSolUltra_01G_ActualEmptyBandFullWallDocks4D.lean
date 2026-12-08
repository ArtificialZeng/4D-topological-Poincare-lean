import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01D_SimultaneousFreshWallPatchRooms4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_07_EmptyBandRealWallDocks4D

/-!
Actual fixed-selection empty-band real-wall destinations. The full
tangential interval, including both exterior flanks, is now available
below both given donor banks. These are target boxes at fresh offsets,
not an ambient transfer of the selected source sheet or a tube seam.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
open private swAlphaBody04_arcsin_bounds from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwAlphaBody_04_PartnerCapGuidingArcAndAttachWall4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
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

/-- The actual fixed partner index is finite at each receiving corner.
Thus there is a positive common lower offset floor for the two already
assigned donor banks, independent of their number globally. -/
theorem cdxSolUltra_actual_twoBank_donorOffset_floor
    (R : Bool → CdxAstraV3BDonorFamily Sel) :
    ∃ floor : Qv.Q.S.κ → ℝ, (∀ l, 0 < floor l) ∧
      ∀ b (p : S2BPuncIdx Sel), floor (cdxAstra25_partnerBase Sel p) ≤ (R b).num.offset p := by
  classical
  let f (l : Qv.Q.S.κ) := (partnerBase_finite Sel l).toFinset
  let a (p : S2BPuncIdx Sel) := min ((R false).num.offset p) ((R true).num.offset p)
  let floor (l : Qv.Q.S.κ) := if h : (f l).Nonempty then (f l).inf' h a else 1
  have hapos (p : S2BPuncIdx Sel) : 0 < a p :=
    lt_min ((R false).num.offset_pos p) ((R true).num.offset_pos p)
  have hFloor0 (l : Qv.Q.S.κ) : 0 < floor l := by
    dsimp only [floor]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr (fun p _ => hapos p)
    · norm_num
  refine ⟨floor,hFloor0,?_⟩
  intro b p
  have hp : p ∈ f (cdxAstra25_partnerBase Sel p) := (partnerBase_finite Sel _).mem_toFinset.mpr rfl
  have hle : floor (cdxAstra25_partnerBase Sel p) ≤ a p := by
    dsimp only [floor]
    rw [dite_eq_left ⟨p,hp⟩]
    exact Finset.inf'_le a hp
  cases b
  · exact hle.trans (min_le_left _ _)
  · exact hle.trans (min_le_right _ _)

/-- With the given original G, Sel, and both assigned donor banks, the
fresh empty-band offsets give pairwise-disjoint locally finite real-wall
boxes. Their full tangential width and full normal disc avoid every
assigned full donor torus and all compiled static dock obstacles.
The exact wall formula holds even on each closed box boundary, and
the chart is smooth, regular and injective throughout its open chart
box (in particular at both strict exterior flank centers). -/
theorem cdxSolUltra_actual_selected_fullWall_emptyBand_docks
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (hExtra : SwM1DonorSepExtra sep)
    (sgn_e : S2BPuncIdx Sel → Bool) :
    let J := S2BPuncIdx Sel
    let lab : J → Qv.Q.S.κ := cdxAstra25_partnerBase Sel
    ∃ (α e δ : J → ℝ),
      (∀ p, 0 < α p ∧ α p ≤ 1/200) ∧
      (∀ p, e p = if sgn_e p then -(α p/2) else α p/2) ∧
      (∀ p, 0 < δ p ∧ δ p < 1/4) ∧
      let F : J → Euc4 → M := fun p => swCaseAAltRealWallChart Qv (lab p)
        (Real.arcsin (-(8 * α p))) (swarmParBeta + Real.pi) (e p)
      let B : J → Set M := fun p => F p '' sub24Seal07Box (δ p)
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧
      (∀ p, B p ⊆ (Qv.Q.cornerChart (lab p)).chart.imgBall) ∧
      (∀ p, Disjoint (B p) (sub24Seal07AllDockObstacles sep)) ∧
      (∀ p b q, Disjoint (B p) (((R b).torus q).torusMap '' swarmFullThickTorus4D)) ∧
      (∀ p (r_u w : ℝ) (n : ClosedD2), |r_u - 1| ≤ δ p → |w| ≤ 2 →
        F p (WithLp.toLp 2 ![r_u,w,n.1 0,n.1 1]) ∈ B p ∧
        (F p (WithLp.toLp 2 ![r_u,w,n.1 0,n.1 1]) ∈ v6StepDKbB Qv ↔
          r_u = 1 ∧ w ^ 2 + Real.sin (Real.arcsin (-(8 * α p))) ^ 2 ≤ 1)) ∧
      (∀ p (r_u : ℝ) (n : ClosedD2), |r_u - 1| ≤ δ p →
        F p (WithLp.toLp 2 ![r_u,3/2,n.1 0,n.1 1]) ∉ v6StepDKbB Qv ∧
        F p (WithLp.toLp 2 ![r_u,-(3/2),n.1 0,n.1 1]) ∉ v6StepDKbB Qv) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F p) sub24Seal06WallBox ∧
        (∀ z ∈ sub24Seal06WallBox, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (F p z) ∘ F p) z)) ∧
        Set.InjOn (F p) sub24Seal06WallBox) := by
  classical
  intro J lab
  obtain ⟨floor,hFloor0,hFloor⟩ := cdxSolUltra_actual_twoBank_donorOffset_floor R
  obtain ⟨α,e,δ,hα,he,hδ,hPw,hLF,hImg,hStatic,hAnyDonor,hIff⟩ :=
    sub24Seal07_exists_simultaneous_emptyBand_realWallDocks
      hFull hClear hExtra lab (partnerBase_finite Sel) floor hFloor0
      (fun _ => swarmParBeta + Real.pi) (fun _ => sub24Seal07_antipodalAngle_clear) sgn_e
  let F : J → Euc4 → M := fun p => swCaseAAltRealWallChart Qv (lab p)
    (Real.arcsin (-(8 * α p))) (swarmParBeta + Real.pi) (e p)
  let B (p : J) := F p '' sub24Seal07Box (δ p)
  have hDonor (p : J) (b : Bool) (q : J) :
      Disjoint (B p) (((R b).torus q).torusMap '' swarmFullThickTorus4D) := by
    let T := R b
    have hcanon : (T.torus q).torusMap =
        (SwarmV5.swarmLiftParTorus Qv hLift (lab q) false
          (T.num.offset_bd q) (T.num.width_pos q) (T.num.width_bd q)).torusMap :=
      funext (T.torus q).torusMap_eq
    change Disjoint (B p) ((T.torus q).torusMap '' swarmFullThickTorus4D)
    rw [hcanon]
    exact hAnyDonor p (lab q) false (T.num.offset q) (T.num.width q)
      (T.num.offset_pos q) (T.num.offset_le q) (T.num.width_pos q) (T.num.width_le q)
      (T.num.offset_bd q) (T.num.width_bd q) (fun _ => hFloor b q)
  have hPoint (p : J) (r_u w : ℝ) (n : ClosedD2)
      (hr : |r_u-1| ≤ δ p) (hw : |w| ≤ 2) :
      F p (WithLp.toLp 2 ![r_u,w,n.1 0,n.1 1]) ∈ B p := by
    refine ⟨_,⟨hr,hw,?_⟩,rfl⟩
    have hvec : (WithLp.toLp 2 ![n.1 0,n.1 1] : Euc2) = n.1 := by
      ext i; fin_cases i <;> rfl
    change (WithLp.toLp 2 ![n.1 0,n.1 1] : Euc2) ∈ ClosedD2
    rw [hvec]
    exact n.2
  have hFlank (p : J) (r_u w : ℝ) (n : ClosedD2)
      (hr : |r_u-1| ≤ δ p) (hw : |w| ≤ 2) (hw' : 1 < |w|) :
      F p (WithLp.toLp 2 ![r_u,w,n.1 0,n.1 1]) ∉ v6StepDKbB Qv := by
    intro h
    have hh := (hIff p r_u w n hr hw).mp h
    have hsq : 1 < w^2 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
    nlinarith [hh.2,sq_nonneg (Real.sin (Real.arcsin (-(8 * α p))))]
  have hReg (p : J) :
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F p) sub24Seal06WallBox ∧
        (∀ z ∈ sub24Seal06WallBox, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (F p z) ∘ F p) z)) ∧
        Set.InjOn (F p) sub24Seal06WallBox := by
    have hθ : |Real.arcsin (-(8 * α p))| ≤ 3/4 :=
      (swAlphaBody04_arcsin_bounds (by
        rw [abs_of_pos (hα p).1]
        exact (hα p).2.trans (by norm_num))).1
    have he0 : e p ≠ 0 := by
      rw [he p]; split_ifs <;> linarith [(hα p).1]
    have he14 : |e p| ≤ 1/4 := by
      rw [he p]
      split_ifs
      · rw [abs_neg,abs_of_pos (half_pos (hα p).1)]
        linarith [(hα p).2]
      · rw [abs_of_pos (half_pos (hα p).1)]
        linarith [(hα p).2]
    have hreg := sub24Seal06_realWallChart_regular_embedding Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint (lab p)
      (θ₀ := swarmParBeta + Real.pi) hθ he0 he14
    exact ⟨hreg.1,hreg.2.1,hreg.2.2.1⟩
  refine ⟨α,e,δ,hα,he,hδ,hPw,hLF,hImg,hStatic,hDonor,?_,?_,hReg⟩
  · intro p r_u w n hr hw
    exact ⟨hPoint p r_u w n hr hw,hIff p r_u w n hr hw⟩
  · intro p r_u n hr
    exact ⟨hFlank p r_u (3/2) n hr (by norm_num) (by norm_num),
      hFlank p r_u (-(3/2)) n hr (by norm_num) (by norm_num)⟩

#print axioms cdxSolUltra_actual_twoBank_donorOffset_floor
#print axioms cdxSolUltra_actual_selected_fullWall_emptyBand_docks

end Poincare4DModern.Core
