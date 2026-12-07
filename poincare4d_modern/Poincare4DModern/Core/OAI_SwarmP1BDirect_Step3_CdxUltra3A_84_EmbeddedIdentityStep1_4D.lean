import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_82_IdentityBase4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_83_EmbeddedCapExactGrope4D
import Poincare4DModern.Core.OAI_SwarmSep_ThinBodyHandoff4D

/-!
# Direct identity-base solution for already clean embedded positive caps

All positive caps are upgraded at once, with the exact OAI outlet germ,
in pairwise disjoint control rooms. A family of actual embedded positive
caps which is already disjoint from the Stage-2 raw spheres therefore
suffices for Step 1 on the unchanged tower family. No uniform clearance
or exterior-sphere factory is assumed.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

abbrev CdxUltra3AOriginalPlus (S0 : P1BStep3Stage0Data C1) :=
  Σ k : OG.κ, {t : (C1.T6 k).tower.Terminal // (S0.dec k).isPlusTerminal t = true}

theorem cdxUltra3A_original_cap_mixedFrame
    (a : CdxUltra3AOriginalPlus S0)
    {x : M} (hx : x ∈ range (S0.cap7_gp a.1 a.2.1).disc.disc.framing) :
    P1BStep3MixedChain r ε 2 1 x ((C1.T6 a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
  let u : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let y := (S0.cap7_gp a.1 a.2.1).disc.disc.core u
  have hy : y ∈ range (S0.cap7_gp a.1 a.2.1).disc.disc.core := mem_range_self _
  have hxy : P1BStep3MixedChain r ε 1 0 x y :=
    p1bStep3_mixedChain_singleEps (S0.cap7_small a.1 a.2.1 x hx y
      ((S0.cap7_gp a.1 a.2.1).disc.disc.range_core_subset hy))
      (S0.cap7_small a.1 a.2.1 y ((S0.cap7_gp a.1 a.2.1).disc.disc.range_core_subset hy) x hx)
  exact p1bStep3_mixedChain_trans hxy (routeB_cap7_gp_mixedChain_1_1 S0 a.1 a.2.1 hy)

set_option maxHeartbeats 1800000 in
theorem cdxUltra3A_step1_of_clean_embedded_originalCaps
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (hEmb : ∀ a : CdxUltra3AOriginalPlus S0, Injective (S0.cap7_gp a.1 a.2.1).disc.disc.framing)
    (hPw : Pairwise fun a c : CdxUltra3AOriginalPlus S0 =>
      Disjoint (range (S0.cap7_gp a.1 a.2.1).disc.disc.framing) (range (S0.cap7_gp c.1 c.2.1).disc.disc.framing))
    (hS : ∀ (a : CdxUltra3AOriginalPlus S0) l i₁,
      Disjoint (range (S0.cap7_gp a.1 a.2.1).disc.disc.framing) (P0.S_raw l i₁).closedCarrier) :
    Nonempty (P1BStep3Prop181Step1Data D H5) := by
  let A := CdxUltra3AOriginalPlus S0
  let b (a : A) := (S0.cap7_gp a.1 a.2.1).b
  let C (a : A) := (S0.cap7_gp a.1 a.2.1).disc
  let Q (a : A) := range (C a).disc.framing
  let Zbase := ⋃ k, (C1.T6 k).baseCarrier
  let Zraw := ⋃ s : Σ k, (S0.dec k).r₁.Outlet, (P0.S_raw s.1 s.2).closedCarrier
  have hZm : IsClosed Zbase := by
    have hlf := p1bStep3_mixedRad_locallyFinite C1.T6 (m_eps := 0) (m_del := 1)
      (by omega) (by omega) _ (fun k _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (C1.T6 k) hx)
    exact hlf.isClosed_iUnion fun k => (C1.T6 k).isCompact_baseCarrier.isClosed
  have hZs : IsClosed Zraw := by
    have hlf := p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (m_eps := 1) (m_del := 4)
      (by omega) (by omega) _ P0.S_raw_mixed
    exact hlf.isClosed_iUnion fun s => (P0.S_raw s.1 s.2).isCompact_closedCarrier.isClosed
  let Z := OG.obstacleWExt ∪ Zbase ∪ Zraw
  let Ω (a : A) := {x | P1BStep3MixedChain r ε 3 10 x ((C1.T6 a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  let U (a : A) := Ω a \ Z
  have hQmix (a : A) : Q a ⊆ Ω a := fun _ hx =>
    p1bStep3_mixedChain_mono (by omega) (by omega) (cdxUltra3A_original_cap_mixedFrame a hx)
  have hQlf : LocallyFinite Q :=
    p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (m_eps := 2) (m_del := 1)
      (by omega) (by omega) (fun k t => Q ⟨k,t⟩)
      (fun k t _ hx => cdxUltra3A_original_cap_mixedFrame ⟨k,t⟩ hx)
  have hUo (a : A) : IsOpen (U a) :=
    (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) _).sdiff
      ((OG.isClosed_obstacleWExt.union hZm).union hZs)
  have hQ_open_base (a : A) (k : OG.κ) :
      Disjoint (Q a \ range (b a).map) (C1.T6 k).baseCarrier := by
    apply (S0.cap7_open_base a.1 a.2.1 k).mono_left
    rintro x ⟨⟨p,rfl⟩,hnb⟩
    refine ⟨p, mem_ball_zero_iff.mpr ?_, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p.1.2) with hlt | heq
    · exact hlt
    · exact (hnb ⟨⟨p,mem_sphere_zero_iff_norm.mpr heq⟩,
        ((C a).disc.agrees_boundary ⟨p,mem_sphere_zero_iff_norm.mpr heq⟩).symm⟩).elim
  have hQ_U (a : A) : Q a \ range (b a).map ⊆ U a := by
    intro x hx
    refine ⟨hQmix a hx.1, ?_⟩
    rintro ((hobs | hb) | hs)
    · exact disjoint_left.mp (C a).disc.disjoint_K hx.1 hobs
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hb
      exact disjoint_left.mp (hQ_open_base a k) hx hk
    · obtain ⟨s,hs'⟩ := mem_iUnion.mp hs
      exact disjoint_left.mp (hS a s.1 s.2) hx.1 hs'
  obtain ⟨W,hWo,hWsub,hWin,hWother,hWpw⟩ := exists_pairwise_disjoint_open_nhds_of_locallyFinite Q U
    (fun a => isCompact_range (C a).disc.framing.continuous) hQlf hPw hUo
  have hWZ (a : A) : Disjoint (W a) Z :=
    disjoint_left.mpr fun _ hx => (hWsub a hx).2
  have hGrope (a : A) := cdxUltra3A_embeddedCap_exactGrope (C a) (hEmb a) 3 (W a) (hWo a)
    ((hWZ a).mono_right (subset_union_left.trans subset_union_left))
    (fun x hx => hWin a ⟨hx.1,hQ_U a hx⟩)
  choose G R_col hRcol hGmap hGopen hGsub using hGrope
  have hGgerm (a : A) :
      ((C a).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        ((G a).stage.baseMap ∘ complexTwoToEuc4CLE_A8) := by
    have hO : IsOpen {z : complexTwoSpace | R_col a < ‖z.1‖} :=
      isOpen_lt continuous_const continuous_fst.norm
    have hN : {z : complexTwoSpace | R_col a < ‖z.1‖} ∈ 𝓝ˢ attachingCircle :=
      mem_nhdsSet_iff_forall.mpr fun z hz =>
        hO.mem_nhds (show R_col a < ‖z.1‖ by rw [(attachingCircle_iff.mp hz).1]; exact hRcol a)
    filter_upwards [hN] with z hz
    exact (hGmap a (complexTwoToEuc4CLE_A8 z) (by
      simpa only [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
        complexToEuc2CLE_A8_norm] using hz)).symm
  refine cdxUltra3A_step1_of_identity_base_height4 hCol P0
    (fun k t => b ⟨k,t⟩) (fun k t => G ⟨k,t⟩)
    (fun k t => (S0.cap7_gp k t.1).collar.trans (hGgerm ⟨k,t⟩)) ?_ ?_ ?_ ?_ ?_
  · intro a c hne
    apply Disjoint.mono (hGsub a) (hGsub c)
    exact Disjoint.union_left
      (Disjoint.union_right (hPw hne) (hWother c a hne.symm).symm)
      (Disjoint.union_right (hWother a c hne) (hWpw hne))
  · intro k t
    exact (hWZ ⟨k,t⟩).mono (hGopen ⟨k,t⟩)
      ((subset_iUnion (fun k => (C1.T6 k).baseCarrier) k).trans
        (subset_union_right.trans subset_union_left))
  · intro k t l hkl
    apply Disjoint.mono_left (hGsub ⟨k,t⟩)
    exact Disjoint.union_left (S0.cap7_foreign_base k t.1 l hkl)
      ((hWZ ⟨k,t⟩).mono_right
        ((subset_iUnion (fun l => (C1.T6 l).baseCarrier) l).trans
          (subset_union_right.trans subset_union_left)))
  · intro k t l i₁
    apply Disjoint.mono_left (hGsub ⟨k,t⟩)
    exact Disjoint.union_left (hS ⟨k,t⟩ l i₁)
      ((hWZ ⟨k,t⟩).mono_right ((subset_iUnion
        (fun s : Σ l, (S0.dec l).r₁.Outlet => (P0.S_raw s.1 s.2).closedCarrier) ⟨l,i₁⟩).trans
          subset_union_right))
  · intro k t x hx
    rcases hGsub ⟨k,t⟩ hx with hQ | hW
    · exact hQmix ⟨k,t⟩ hQ
    · exact (hWsub ⟨k,t⟩ hW).1

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_original_cap_mixedFrame
#print axioms Poincare4DModern.Core.cdxUltra3A_step1_of_clean_embedded_originalCaps
