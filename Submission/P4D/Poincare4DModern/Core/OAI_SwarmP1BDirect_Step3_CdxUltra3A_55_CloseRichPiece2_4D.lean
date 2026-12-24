import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_52_AnnularBuffer4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_53_BufferedRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_54_BufferedCutFit4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_72_HPGlobalPush4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2400000

noncomputable section
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
variable (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
variable (HP : M2RichHandlePrep P1 S_clean)

/-- Concrete input to final collar gluing and tubing, produced by the
actual global buffer-protected push. -/
structure CdxUltra3APushedBufferedData where
  b : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt
  bᵢ : CdxUltra3APlusTerm P1 → FramedDiskBoundary M OG.obstacleWExt
  C : ∀ a, SmoothCap4D (b a)
  I : ∀ a, SmoothCap4D (bᵢ a)
  J : ∀ a, SmoothCap4D (bᵢ a)
  η : CdxUltra3APlusTerm P1 → ℝ
  τ : CdxUltra3APlusTerm P1 → ℝ
  s : CdxUltra3APlusTerm P1 → ℝ
  κ : CdxUltra3APlusTerm P1 → ℝ
  hη : ∀ a, 0 < η a ∧ η a ≤ 1/32
  hτ : ∀ a, 1/2 ≤ τ a ∧ τ a < 1
  hs : ∀ a, 0 < s a ∧ s a < 1
  hκ : ∀ a, 0 < κ a ∧ κ a ≤ 1
  hCi : ∀ a, Injective (C a).disc.framing
  hCpw : Pairwise fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing)
  hAnn : ∀ a p, τ a ≤ ‖p.1.1‖ → (C a).disc.framing p =
    (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1))
  hCBdy : ∀ a k, a.1 ≠ k → Disjoint (range (b a).map) (P1.T6₁ k).baseCarrier
  hCP : ∀ a, Disjoint (range (C a).disc.framing) (cdxUltra3A_HPcapProtect P1 S_clean HP)
  hCS : ∀ a k i, Disjoint (range (C a).disc.framing) (S_clean k i).closedCarrier
  hCmix : ∀ a x, x ∈ range (C a).disc.framing → P1BStep3MixedChain r ε 3 3 x
    ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)
  hInit : ∀ a p, (I a).disc.framing p = (C a).disc.extMap
    (euc2ProdToEuc4 (τ a • p.1.1,κ a • p.2.1))
  hJi : ∀ a, Injective (J a).disc.framing
  hJpw : Pairwise fun a c => Disjoint (range (J a).disc.framing) (range (J c).disc.framing)
  hJAnn : ∀ a p, s a ≤ ‖p.1.1‖ → (J a).disc.framing p = (I a).disc.framing p
  hJKeep : ∀ a c x, x ∈ (C c).disc.core '' {u : ClosedD2 | τ c ≤ ‖u.1‖} →
    x ∈ range (J a).disc.framing → x ∈ range (I a).disc.framing
  hJP : ∀ a, Disjoint (range (J a).disc.framing) (cdxUltra3A_HPcapProtect P1 S_clean HP)
  hJS : ∀ a k i, Disjoint (range (J a).disc.framing) (S_clean k i).closedCarrier
  hJCore : ∀ a, range (J a).disc.core ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
    ⋃ h : CdxUltra3ARichHdl P1, (HP.F_patch' h).core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  hJHit : ∀ a h x, (J a).disc.core x ∈ range (HP.F_patch' h).core →
    ∃ u ∈ OpenD2, discCoreMap4D (HP.F_patch' h) u = (J a).disc.core x
  hJTr : ∀ a h (x : ClosedD2) u, u ∈ OpenD2 →
    IsManifoldTransverseAt 4 (discCoreMap4D (J a).disc) (discCoreMap4D (HP.F_patch' h)) x.1 u
  hJFin : ∀ h, {p : CdxUltra3APlusTerm P1 × ClosedD2 | (J p.1).disc.core p.2 ∈ range (HP.F_patch' h).core}.Finite
  hJmix : ∀ a x, x ∈ range (J a).disc.framing → P1BStep3MixedChain r ε 3 4 x
    ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)

/-- Unconditionally construct the buffered global push geometry from
rich Piece 1, its clean spheres, and the actual prepared handle data. -/
theorem cdxUltra3A_pushedBufferedData
    (hCol : P1BStep3CollarAndLShrunk C1)
    (hSfor : ∀ k i l, k ≠ l → Disjoint (S_clean k i).closedCarrier (P1.T6₁ l).baseCarrier)
    (hScap : ∀ k i l t, Disjoint (S_clean k i).closedCarrier (range (P1.cap7_pos l t).disc.disc.core))
    (hSmix : ∀ k i x, x ∈ (S_clean k i).closedCarrier → P1BStep3MixedChain r ε 4 6 x
      ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    Nonempty (CdxUltra3APushedBufferedData P1 S_clean HP) := by
  classical
  let A := CdxUltra3APlusTerm P1
  let H := CdxUltra3ARichHdl P1
  let ZB := ⋃ k, (P1.T6₁ k).baseCarrier
  obtain ⟨hProtCl,hCapProt⟩ := cdxUltra3A_HPcapProtect_props P1 S_clean HP hCol
  obtain ⟨b,C,η,rs,hη,hRs,hCi,hCpw,hClf,hCP,hCS,hCBdy,hCmix,_,hAnn⟩ :=
    cdxS2P2_rich_embedded_caps_avoid P1 S_clean hScap hSmix
      (cdxUltra3A_HPcapProtect P1 S_clean HP) hProtCl hCapProt
  obtain ⟨ρ,b',C',hρ,hC'Ext,_,_,hC'Sub,hC'i,hC'pw,hC'lf,hBcl,hBclear⟩ :=
    cdxUltra3A_rich_annulus_buffer P1 C rs η hRs hAnn hCi hCpw hClf
  let τ (a : A) := (rs a + 1) / 2
  have hτ (a : A) : 1/2 ≤ τ a ∧ τ a < 1 := by
    dsimp [τ]; constructor <;> linarith [(hRs a).1,(hRs a).2]
  have hrs0 (a : A) : 0 < rs a := lt_of_lt_of_le (by norm_num) (hRs a).1
  have hrτ (a : A) : rs a < τ a := by dsimp [τ]; linarith [(hRs a).2]
  let B := ⋃ a : A, (C' a).disc.framing ''
    {p : StandardHandle | rs a ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ τ a}
  obtain ⟨U,R,hUo,hRo,hTU,hUR,hRc,hRH5,hRB,_,hRpw,hRlf⟩ :=
    cdxUltra3A_rich_buffered_rooms P1 B hBcl hBclear
  have hRlf' : LocallyFinite R := hRlf.subset fun _ => subset_closure
  have hBuf (a : A) (h : H) : Disjoint ((C' a).disc.framing ''
      {p : StandardHandle | rs a ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ τ a}) (closure (R h)) :=
    (hRB h).symm.mono_left (subset_iUnion (fun a : A => (C' a).disc.framing ''
      {p : StandardHandle | rs a ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ ≤ τ a}) a)
  obtain ⟨σ,bᵢ,I,hσ,hIFr,hISub,hIi,hIpw,_,hFit,hIBand,hIOut,hO0o,hBO0,hO0R⟩ :=
    cdxUltra3A_fit_cut_on_buffer C' hC'i hC'pw hC'lf rs τ hrs0 hrτ
      (fun a => (hτ a).2) U R hRo hRlf' hUR hBuf
  let O₀ := (⋃ h, closure (R h))ᶜ
  let O := O₀ ∩ ZBᶜ
  have hZBcl : IsClosed ZB :=
    (p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega) _
      (fun k _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ k) hx)).isClosed_iUnion
      (fun k => (P1.T6₁ k).isCompact_baseCarrier.isClosed)
  have hOo : IsOpen O := hO0o.inter hZBcl.isOpen_compl
  have hBO (a : A) : range (bᵢ a).map ⊆ O := by
    rintro _ ⟨p,rfl⟩
    refine ⟨hBO0 a (mem_range_self p),?_⟩
    have hp : ‖p.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hτ0 : 0 < τ a := (hrs0 a).trans (hrτ a)
    have hsp : rs a / τ a ≤ ‖p.1.1.1‖ := by
      rw [hp,div_le_iff₀ hτ0,one_mul]; exact (hrτ a).le
    have hmem : (I a).disc.framing p.1 ∈ B :=
      mem_iUnion.mpr ⟨a,hIBand a p.1 hsp⟩
    intro hbase
    exact disjoint_left.mp hBclear hmem ((I a).disc.agrees_boundary p ▸ hbase)
  have hOB : Disjoint O ZB := disjoint_left.mpr fun _ hx hb => hx.2 hb
  let Zout := ⋃ a : A, cdxUltra3A_outerCore P1 C rs a
  let Zadd := (B ∪ Zout) ∪ closure O
  have hZoutcl : IsClosed Zout := cdxUltra3A_outerCore_closed P1 C rs hCmix
  have hZaddcl : IsClosed Zadd := (hBcl.union hZoutcl).union isClosed_closure
  have hZoutOrig (a : A) := cdxUltra3A_outerCore_sub_original P1 C rs η hRs hAnn a
  have hSupBase (h : H) :
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ ZB :=
    (cdxUltra3A_rich_h2_img_sub_base P1 h).trans (subset_iUnion (fun k => (P1.T6₁ k).baseCarrier) h.1)
  have hOₛ (h : H) : Disjoint (closure O)
      ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support) :=
    (hO0R h).mono (closure_mono inter_subset_left)
      ((hTU h).trans (subset_closure.trans (hUR h)))
  have hZaddA (h : H) : Disjoint Zadd (cdxUltra3A_richActive P1 h) := by
    have hs := cdxUltra3A_richActive_sub_h2 P1 h
    exact ((hBclear.mono_right (hs.trans (hSupBase h))).union_left
      (disjoint_iUnion_left.mpr fun a => (cdxUltra3A_richCap7_disj_active P1 a h).mono_left (hZoutOrig a))).union_left
      ((hOₛ h).mono_right hs)
  have hZaddR (h : H) : Disjoint Zadd (cdxUltra3A_richRootReg P1 h) := by
    have hs := cdxUltra3A_richRootReg_sub_h2 P1 h
    exact ((hBclear.mono_right (hs.trans (hSupBase h))).union_left
      (disjoint_iUnion_left.mpr fun a => (cdxUltra3A_richCap7_disj_rootReg P1 a h).mono_left (hZoutOrig a))).union_left
      ((hOₛ h).mono_right hs)
  have hISubC (a : A) := (hISub a).trans (hC'Sub a)
  obtain ⟨J,hJi,hJpw,hJZ,hJP,hJS,hJCore,hJHit,hJTr,hJFin,_,hJOut,hJmix⟩ :=
    cdxUltra3A_HP_global_push P1 S_clean HP hCol hSfor hSmix
      bᵢ I hIi hIpw (fun a x hx => hCmix a x (hISubC a hx))
      (fun a => (hCP a).mono_left (hISubC a)) (fun a k i => (hCS a k i).mono_left (hISubC a))
      U R O Zadd hUo hRo (fun h => subset_closure.trans (hUR h)) hTU
      (fun h j hn => (hRpw hn).mono subset_closure subset_closure) hRlf' hRc
      (fun h => subset_closure.trans ((hRH5 h).trans inter_subset_left)) hFit
      hOo hBO (subset_closure.trans subset_union_right) hOB hZaddcl hZaddA hZaddR
  let s (a : A) := rs a / τ a
  let κ (a : A) := ρ a * σ a
  have hs (a : A) : 0 < s a ∧ s a < 1 := by
    have ht0 : 0 < τ a := (hrs0 a).trans (hrτ a)
    exact ⟨div_pos (hrs0 a) ht0, (div_lt_iff₀ ht0).mpr (by rw [one_mul]; exact hrτ a)⟩
  have hκ (a : A) : 0 < κ a ∧ κ a ≤ 1 :=
    ⟨mul_pos (hρ a).1 (hσ a).1,
      (mul_le_mul_of_nonneg_left (hσ a).2 (hρ a).1.le).trans (by simpa using (hρ a).2)⟩
  have hInit (a : A) (p : StandardHandle) : (I a).disc.framing p =
      (C a).disc.extMap (euc2ProdToEuc4 (τ a • p.1.1,κ a • p.2.1)) := by
    rw [hIFr,hC'Ext,euc4ToEuc2Prod_euc2ProdToEuc4]
    change _ = (C a).disc.extMap (euc2ProdToEuc4 (τ a • p.1.1,(ρ a * σ a) • p.2.1))
    rw [smul_smul]
  exact ⟨{
    b := b, bᵢ := bᵢ, C := C, I := I, J := J, η := η, τ := τ, s := s, κ := κ
    hη := hη, hτ := hτ, hs := hs, hκ := hκ, hCi := hCi, hCpw := hCpw
    hAnn := fun a p hp => hAnn a p ((hrτ a).le.trans hp)
    hCBdy := hCBdy, hCP := hCP, hCS := hCS, hCmix := hCmix
    hInit := hInit, hJi := hJi, hJpw := hJpw
    hJAnn := fun a p hp => hJOut a p (fun h hx => hIOut a h p hp (subset_closure hx))
    hJKeep := fun a c x hx => hJZ a x (Or.inl (Or.inr (mem_iUnion.mpr ⟨c,hx⟩)))
    hJP := hJP, hJS := hJS, hJCore := hJCore, hJHit := hJHit, hJTr := hJTr, hJFin := hJFin, hJmix := hJmix
  }⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_pushedBufferedData
