import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03C_KeptSourceTubeObstacles4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04D_AssignedFramedDisjointExteriorTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_06_NeckAngularGate4D

/-! Closed inner kept-source obstacle compatible with the full-framed
Stage-1 exterior tube factory. The full kept source and its actual attaching
seam are preserved, but ONLY the compact interior kept subset and other
Stage-1-clear obstacles are fed to the exterior tube factory. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

private abbrev I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

private theorem cdxSolUltra_rotAnti_far (t : ℝ) (ht : |t| ≤ 1 / 8) :
    1 ≤ ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 := by
  have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp ht, Real.pi_gt_three],
    by linarith [abs_le.mp ht, Real.pi_gt_three]⟩
  have hc0 : (rotAngle2D t torusAntiE0 - torusBaseE0) 0 = -(Real.cos t + 1) := by
    simp [rotAngle2D,torusAntiE0,torusBaseE0]; ring
  rw [euc2_norm_sq_expand,hc0]
  nlinarith [sq_nonneg ((rotAngle2D t torusAntiE0 - torusBaseE0) 1),sq_nonneg (Real.cos t)]

/-- A complete framed basis rim lives in the opposite angular sector,
never in the strict 5/16 neck. -/
theorem cdxSolUltra_model_basis_outside_strictNeck (side : Bool) (p : attachingRegion) :
    (if side then torusBasisBMap p else torusBasisAMap p) ∉ cdx24Neck516Domain := by
  have hnorm := mem_closedBall_zero_iff.mp p.1.2.2
  let t := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0
  let w := (1 / 8 : ℝ) * (p.1.2 : Euc2) 1
  have ht : |t| ≤ 1/8 := by
    dsimp only [t]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/8)]
    have hle : |(p.1.2 : Euc2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans hnorm
    linarith
  let e : BoundaryS1 := ⟨p.1.1.1,p.2⟩
  let a : BoundaryS1 := ⟨rotAngle2D t torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusAntiE0])⟩
  let vA : ClosedD2 := ⟨rotAngle2D w torusBaseE0,
    mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
  let vB : ClosedD2 := ⟨rotAngle2D w torusAntiE0,
    mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D,norm_torusAntiE0])⟩
  cases side
  · intro h
    have hn := ((cdx24P2_neck516_iff_angular e a vA).mp h).2
    change ‖e.1 - torusBaseE0‖ ^ 2 + ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 < _ at hn
    nlinarith [cdxSolUltra_rotAnti_far t ht,sq_nonneg ‖e.1 - torusBaseE0‖]
  · intro h
    have hn := ((cdx24P2_neck516_iff_angular a e vB).mp h).2
    change ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 + ‖e.1 - torusBaseE0‖ ^ 2 < _ at hn
    nlinarith [cdxSolUltra_rotAnti_far t ht,sq_nonneg ‖e.1 - torusBaseE0‖]

private theorem cdxSolUltra_parBdry_model_outside_neck
    (x : I (sep := sep)) (p : attachingRegion) :
    ∃ z ∈ modelPuncturedTorus4D, z ∉ cdx24Neck516Domain ∧
      (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 z = (s2bParBdry x).map p := by
  rcases x with ⟨k,⟨j | j,h⟩⟩
  · exact ⟨torusBasisAMap p,(torusBasis_mem_and_not_bdry.1 p).1,
      cdxSolUltra_model_basis_outside_strictNeck false p,rfl⟩
  · exact ⟨torusBasisBMap p,(torusBasis_mem_and_not_bdry.2 p).1,
      cdxSolUltra_model_basis_outside_strictNeck true p,rfl⟩

/-- Every actual Stage-2 parallel attaching rim is disjoint from the
strict neck of every original Stage-1 torus, even the same one. -/
theorem cdxSolUltra_actual_parBdry_disj_strictNeck
    (x : I (sep := sep)) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    Disjoint (range (s2bParBdry x).map) ((S1.t k).torusMap j '' cdx24Neck516Domain) := by
  have hSub (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
      (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]
    exact (subset_iUnion (fun i => (S1.t k).torusMap i '' modelPuncturedTorus4D) j).trans subset_union_right
  have hN : cdx24Neck516Domain ⊆ modelPuncturedTorus4D := fun _ h => h.1
  have hB : range (s2bParBdry x).map ⊆
      (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨z,hz,_,hEq⟩ := cdxSolUltra_parBdry_model_outside_neck x p
    exact ⟨z,hz,hEq⟩
  by_cases h : k = x.1
  · subst k
    by_cases hj : j = (s2bParBranchTorusIdx x).2.1
    · subst j
      rw [disjoint_left]
      rintro _ ⟨p,rfl⟩ ⟨z,hz,hEq⟩
      obtain ⟨w,hw,hOut,hEqw⟩ := cdxSolUltra_parBdry_model_outside_neck x p
      have he := (S1.t x.1).htor_inj (s2bParBranchTorusIdx x).2.1 hw (hN hz) (hEqw.trans hEq.symm)
      exact hOut (he.symm ▸ hz)
    · exact ((S1.t x.1).htor_pw (Ne.symm hj)).mono hB (image_mono hN)
  · exact (S1.stage1_pw (Ne.symm h)).mono (hB.trans (hSub _ _)) ((image_mono hN).trans (hSub _ _))

/-- A simultaneous choice of actual kept frames, preserving the full
attaching data, with a closed Stage-1-clear obstacle covering any chosen
compact interior subsection of the kept source domains. -/
theorem cdxSolUltra_keptSource_stage1Clear_innerObstacle
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (Kdom Kinner : I (sep := sep) → Set ClosedD2)
    (hClosed : ∀ x, IsClosed (Kdom x))
    (hOff : ∀ x u, u ∈ Kdom x → u ∉ Sel.P x)
    (hInnerClosed : ∀ x, IsClosed (Kinner x))
    (hInnerSub : ∀ x u, u ∈ Kinner x → u ∈ Kdom x ∧ (u : Euc 2) ∈ OpenD2) :
    ∃ C : ∀ x : I (sep := sep), SmoothCap4D (s2bParBdry x),
      let B (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
      let O (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle |
        (p.1 : Euc2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
      let B_inner (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kinner x}
      (∀ x u, (C x).disc.core u = (G.C x).disc.core u) ∧
      (∀ x, range (C x).disc.framing ⊆ range (G.C x).disc.framing) ∧
      (∀ x, InjOn (C x).disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1 ∈ Kdom x})) ∧
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ x, B x) ∧
      (∀ x, Disjoint (O x) (v6StepDKbB Qv)) ∧
      (∀ k, Disjoint (range (sep.M_A1 k).disc.core) (⋃ x, B x) ∧
        Disjoint (range (sep.M_B1 k).disc.core) (⋃ x, B x)) ∧
      (∀ k (j : Fin (S1.C k).g),
        Disjoint ((S1.t k).torusMap j '' cdx24Neck516Domain) (⋃ x, B x)) ∧
      (∀ x, B_inner x ⊆ B x) ∧ LocallyFinite B_inner ∧ IsClosed (⋃ x, B_inner x) ∧
      (∀ k, Disjoint (S1.T k).stage.toThickened.thickening (⋃ x, B_inner x)) := by
  classical
  let J := I (sep := sep)
  obtain ⟨U,hU,ht⟩ := cdxUltra25_thin_kept_base_family (G := G) hFull probe hClear Sel hExt Kdom hClosed hOff
  choose R ρ hR0 hR1 hρ0 hρ1 hT using fun x : J => (ht x).2
  let C (x : J) := (G.C x).thinNormal (hρ0 x) (hρ1 x) (hR0 x) (hR1 x)
  let B (x : J) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
  let O (x : J) := (C x).disc.framing '' {p : StandardHandle |
    (p.1 : Euc2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
  let B_inner (x : J) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kinner x}
  have hf := fun x : J => hT x (hρ0 x) (hρ1 x) (hR0 x) (hR1 x) le_rfl le_rfl
  have hBsub (x : J) : B x ⊆ range (G.C x).disc.framing :=
    (image_subset_range _ _).trans (hf x).1
  have hBLF : LocallyFinite B := G.lf.subset hBsub
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hBcompact (x : J) : IsCompact (B x) :=
    ((hClosed x).preimage continuous_fst).isCompact.image (C x).disc.framing.continuous
  have hBinner_sub (x : J) : B_inner x ⊆ B x :=
    image_mono (fun p hp => (hInnerSub x p.1 hp).1)
  have hBinner_O (x : J) : B_inner x ⊆ O x :=
    image_mono (fun p hp => ⟨(hInnerSub x p.1 hp).2,(hInnerSub x p.1 hp).1⟩)
  have hBinnerLF : LocallyFinite B_inner := hBLF.subset hBinner_sub
  refine ⟨C, fun x => (G.C x).thinNormal_core_eq (hρ0 x) (hρ1 x) (hR0 x) (hR1 x),
    fun x => (hf x).1, fun x => (hf x).2.1,
    fun x y hxy => (hU hxy).mono (hf x).2.2.1 (hf y).2.2.1,
    hBLF, hBLF.isClosed_iUnion (fun x => (hBcompact x).isClosed), ?_, ?_, ?_,
    hBinner_sub,hBinnerLF,hBinnerLF.isClosed_iUnion (fun x =>
      (((hInnerClosed x).preimage continuous_fst).isCompact.image (C x).disc.framing.continuous).isClosed),?_⟩
  · intro x
    exact (hf x).2.2.2.2.1.mono_right (fun _ h =>
      Or.inl (Or.inr (swCaseAAlt_v6StepDKbB_subset_v0AllCapBdy h)))
  · intro m
    exact ⟨disjoint_iUnion_right.mpr fun x => ((hf x).2.2.2.2.2.2.1 m).symm,
      disjoint_iUnion_right.mpr fun x => (((hf x).2.2.2.2.2.1 m).mono_right subset_union_right).symm⟩
  · intro k j
    apply disjoint_iUnion_right.mpr
    intro x
    have hNeckStage : (S1.t k).torusMap j '' cdx24Neck516Domain ⊆ (S1.T k).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]
      exact ((image_mono (fun _ h => h.1 : cdx24Neck516Domain ⊆ modelPuncturedTorus4D)).trans
        (subset_iUnion (fun i => (S1.t k).torusMap i '' modelPuncturedTorus4D) j)).trans subset_union_right
    by_cases h : k = x.1
    · subst k
      rw [disjoint_left]
      rintro z hz ⟨p,hp,rfl⟩
      by_cases hopen : (p.1 : Euc2) ∈ OpenD2
      · exact disjoint_left.mp (hf x).2.2.2.1 ⟨p,⟨hopen,hp⟩,rfl⟩ (hNeckStage hz)
      · have hn : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (le_of_not_gt fun hlt => hopen (mem_ball_zero_iff.mpr hlt))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hn⟩
        exact disjoint_left.mp (cdxSolUltra_actual_parBdry_disj_strictNeck x x.1 j)
          ⟨q,((C x).disc.agrees_boundary q).symm⟩ hz
    · exact ((hf x).2.2.2.2.2.2.2.2.mono_right
        ((hNeckStage).trans (SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 (Ne.symm h)))).symm
  · intro k
    apply disjoint_iUnion_right.mpr
    intro x
    by_cases h : k = x.1
    · subst k
      exact ((hf x).2.2.2.1.mono_left (hBinner_O x)).symm
    · exact ((hf x).2.2.2.2.2.2.2.2.mono (hBinner_sub x)
        (SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 (Ne.symm h))).symm

/-- Full-framed exterior annuli simultaneously avoiding the chosen inner
kept source obstacle and any additional Stage-1-clear closed obstacle
(for example the two-flank source collar family). The parent kept frames
are injective and mutually disjoint, and their original core maps and
attaching maps are unchanged throughout this choice. -/
theorem cdxSolUltra_keptSource_innerObstacle_framedExterior
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    (Kdom Kinner : I (sep := sep) → Set ClosedD2)
    (hClosed : ∀ x, IsClosed (Kdom x))
    (hOff : ∀ x u, u ∈ Kdom x → u ∉ Sel.P x)
    (hInnerClosed : ∀ x, IsClosed (Kinner x))
    (hInnerSub : ∀ x u, u ∈ Kinner x → u ∈ Kdom x ∧ (u : Euc 2) ∈ OpenD2)
    {Z : Set M} (hZ : IsClosed Z)
    (hZ_clear : ∀ k, Disjoint (S1.T k).stage.toThickened.thickening Z)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (flipW : Bool × S2BPuncIdx Sel → Bool)
    (ρ_cap : Bool × S2BPuncIdx Sel → ℝ) (hρcap : ∀ i, 0 < ρ_cap i) :
    ∃ (C : ∀ x : I (sep := sep), SmoothCap4D (s2bParBdry x))
      (A : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
      let B (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kdom x}
      let O (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle |
        (p.1 : Euc2) ∈ OpenD2 ∧ p.1 ∈ Kdom x}
      let B_inner (x : I (sep := sep)) := (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kinner x}
      let Z_full := Z ∪ ⋃ x, B_inner x
      (∀ x u, (C x).disc.core u = (G.C x).disc.core u) ∧
      (∀ x, range (C x).disc.framing ⊆ range (G.C x).disc.framing) ∧
      (∀ x, InjOn (C x).disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1 ∈ Kdom x})) ∧
      Pairwise (Disjoint on B) ∧ LocallyFinite B ∧ IsClosed (⋃ x, B x) ∧
      (∀ x, Disjoint (O x) (v6StepDKbB Qv)) ∧
      (∀ k, Disjoint (range (sep.M_A1 k).disc.core) (⋃ x, B x) ∧
        Disjoint (range (sep.M_B1 k).disc.core) (⋃ x, B x)) ∧
      (∀ k (j : Fin (S1.C k).g),
        Disjoint ((S1.t k).torusMap j '' cdx24Neck516Domain) (⋃ x, B x)) ∧
      (∀ x, B_inner x ⊆ B x) ∧ IsClosed Z_full ∧
      Pairwise (Disjoint on fun i => (A i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A i).F '' cdx25B_annulus) ∧
      (∀ i b p, Disjoint ((A i).F '' cdx25B_annulus)
        ((((R b).torus p).torusMap ∘ torusNormalScale (1/2)) '' modelPuncturedTorus4D)) ∧
      ∀ i : Bool × S2BPuncIdx Sel,
        let idx := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
        let k := idx.1
        let Φ_B := (S1.B.base k).F (S1.ρ k)
        ∃ (z : ClosedD2) (b_q : Bool) (a_exit : Euc 2) (δ_out ρ_pole R_lo R_hi : ℝ),
          Φ_B (euc2ProdToEuc4 (z.1, 0)) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
          0 < δ_out ∧ 0 < ρ_pole ∧ ρ_pole ≤ ρ_cap i ∧ 1 < R_lo ∧ R_lo < R_hi ∧ R_hi < 9 / 8 ∧
          (∀ u ∈ Metric.closedBall a_exit δ_out,
            (1 - 1 / 128 : ℝ) * (S1.δ k).1 idx.2.1 < ‖u - (S1.C k).u idx.2.1‖ ∧
            ‖u - (S1.C k).u idx.2.1‖ < (S1.δ k).1 idx.2.1 ∧
            1 / 4 < ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ ∧
            ‖sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u‖ < 1 / 4 + 1 / 1024) ∧
          (∀ q : attachingRegion,
            let u_q := a_exit + δ_out • tgReflY2D (flipW i) q.1.2.1
            (A i).F (handleToEuc4 q.1) = Φ_B (euc2ProdToEuc4 (u_q, R_lo • q.1.1.1)) ∧
            (A i).F (handleToEuc4 q.1) = (S1.t k).torusMap idx.2.1 (torusChordMap (euc2ProdToEuc4
              (sub24Prot_collarQInv b_q ((S1.C k).u idx.2.1) ((S1.δ k).1 idx.2.1) u_q,
                R_lo • q.1.1.1)))) ∧
          (∀ q : attachingRegion,
            (A i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              Φ_B (euc2ProdToEuc4 (z.1 + ρ_pole • tgReflY2D (flipW i) q.1.2.1,
                R_hi • q.1.1.1))) ∧
          (A i).F '' cdx25B_annulus ⊆ interior (S1.B.N k) ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            ((A i).F '' cdx25B_annulus) ∧
          Disjoint ((A i).F '' cdx25B_annulus)
            ((⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
              cdxAstraV3B_donorTubeObstacle sep ∪ Z_full) ∧
          Disjoint ((A i).F '' cdx25B_annulus) (v6StepDKbB Qv) := by
  obtain ⟨C,hCore,hSub,hInj,hPw,hLF,hBcl,hWall,hM1,hNeck,hIsub,_,hIcl,hIstage⟩ :=
    cdxSolUltra_keptSource_stage1Clear_innerObstacle (G := G) (Sel := Sel) hFull probe
      (v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear).1.1 hClear.1.2.1
      Kdom Kinner hClosed hOff hInnerClosed hInnerSub
  have hSt (k : Qv.Q.S.κ) : Disjoint (S1.T k).stage.toThickened.thickening
      (Z ∪ ⋃ x, (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kinner x}) :=
    (hZ_clear k).union_right (hIstage k)
  have hB (k : Qv.Q.S.κ) : Disjoint (S1.B.swarmRetainedBase S1.ρ k)
      (Z ∪ ⋃ x, (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kinner x}) := by
    apply (hSt k).mono_left
    rw [S1.stage1_thickening_eq]
    exact subset_union_left
  have hT (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (_ : S1.isParTorus k j) :
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
      (Z ∪ ⋃ x, (C x).disc.framing '' {p : StandardHandle | p.1 ∈ Kinner x}) := by
    apply (hSt k).mono_left
    rw [S1.stage1_thickening_eq]
    exact (subset_iUnion (fun j => (S1.t k).torusMap j '' modelPuncturedTorus4D) j).trans subset_union_right
  have hCar : oc.toF3S2.clean.carrierUnion ⊆
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) := subset_union_left.trans (subset_union_left.trans subset_union_left)
  obtain ⟨A,hApw,hALF,hAD,hAT⟩ := sub24Prot_04D_assigned_framed_disjoint_exterior_tubes
    R hCar hClear H flipW ρ_cap hρcap (hZ.union hIcl) hB hT
  exact ⟨C,A,hCore,hSub,hInj,hPw,hLF,hBcl,hWall,hM1,hNeck,hIsub,hZ.union hIcl,hApw,hALF,hAD,hAT⟩

#print axioms cdxSolUltra_model_basis_outside_strictNeck
#print axioms cdxSolUltra_actual_parBdry_disj_strictNeck
#print axioms cdxSolUltra_keptSource_stage1Clear_innerObstacle
#print axioms cdxSolUltra_keptSource_innerObstacle_framedExterior
end Poincare4DModern.Core
