import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_24_RichPushSlideReduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03A_Stage3ClearEngine4D
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_08_Step1P2CapThin4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

open private fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
open private close3A_t6_collar_disj_foreign_H5U close3A_exists_precompact_open from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 1000000 in
/-- Cut off the protected outer annuli before push-down. The new inner
boundary maps, unlike the Stage-6 terminal circles, have precompact
locally finite open neighborhoods whose closures avoid the entire base.
Normal shrinking preserves the exact coordinate scaling at the seam. -/
theorem cdxS2P2_rich_inner_cap_boundary_rooms
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) :
    let A := Σ k, {t : (P1.T6₁ k).tower.Terminal // (P1.dec₁ k).isPlusTerminal t = true}
    let ZB := ⋃ k, (P1.T6₁ k).baseCarrier
    ∀ (b : A → FramedDiskBoundary M OG.obstacleWExt) (C : ∀ a, SmoothCap4D (b a))
      (η rs : A → ℝ),
      (∀ a, 1 / 2 ≤ rs a ∧ rs a < 1) →
      (∀ a p, rs a ≤ ‖(p.1 : Euc2)‖ → (C a).disc.framing p =
        (P1.cap7_pos a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1))) →
      (∀ a, Injective (C a).disc.framing) →
      Pairwise (fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing)) →
      (∀ a x, x ∈ range (C a).disc.framing → P1BStep3MixedChain r ε 3 3 x
        ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) →
      ∃ (bᵢ : A → FramedDiskBoundary M OG.obstacleWExt) (I : ∀ a, SmoothCap4D (bᵢ a))
        (ρ : A → ℝ) (O : A → Set M),
        (∀ a, 0 < ρ a ∧ ρ a ≤ 1) ∧
        (∀ a z, (I a).disc.extMap z = (C a).disc.extMap
          (euc2ProdToEuc4 (((rs a + 1) / 2) • (euc4ToEuc2Prod z).1,ρ a • (euc4ToEuc2Prod z).2))) ∧
        (∀ a, range (I a).disc.framing ⊆ range (C a).disc.framing) ∧
        (∀ a, Injective (I a).disc.framing) ∧
        Pairwise (fun a c => Disjoint (range (I a).disc.framing) (range (I c).disc.framing)) ∧
        (∀ a, IsOpen (O a)) ∧
        (∀ a, range (bᵢ a).map ⊆ O a) ∧
        LocallyFinite (fun a => closure (O a)) ∧
        (∀ a, IsCompact (closure (O a))) ∧
        Disjoint (⋃ a, closure (O a)) ZB := by
  classical
  intro A ZB b C η rs hRs hAnn hInj hPw hMix
  have hZcl : IsClosed ZB :=
    (p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega) _
      (fun k _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ k) hx)).isClosed_iUnion
      (fun k => (P1.T6₁ k).isCompact_baseCarrier.isClosed)
  let t (a : A) := (rs a + 1) / 2
  have ht0 (a : A) : 0 < t a := by dsimp [t]; linarith [(hRs a).1]
  have ht1 (a : A) : t a < 1 := by dsimp [t]; linarith [(hRs a).2]
  have htr (a : A) : rs a < t a := by dsimp [t]; linarith [(hRs a).2]
  have hInner (a : A) := fplus_smoothCap_restrict_inner_disc (C a) (hInj a) (ht0 a) (ht1 a)
  choose b0 I0 hb0 hex0 hfr0 hin0 hrng0 hopen0 using hInner
  have hSub0 (a : A) : range (I0 a).disc.framing ⊆ range (C a).disc.framing :=
    by rw [hrng0]; exact image_subset_range _ _
  have hBdy (a : A) : (I0 a).disc.core '' {u : ClosedD2 | ‖u.1‖ = 1} ⊆ ZBᶜ := by
    rintro _ ⟨u,hu,rfl⟩ hb
    let v : ClosedD2 := ⟨t a • u.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (ht0 a).le,hu,mul_one]; exact (ht1 a).le)⟩
    have hv : ‖v.1‖ = t a := by
      dsimp [v]; rw [norm_smul,Real.norm_of_nonneg (ht0 a).le,hu,mul_one]
    have hcore : (I0 a).disc.core u = (C a).disc.core v := by
      rw [← discCoreMap4D_eq_core,← discCoreMap4D_eq_core]
      unfold discCoreMap4D
      rw [hex0]; simp [affDisc4D,v]
    have hOld : (C a).disc.core v = (P1.cap7_pos a.1 a.2).disc.disc.core v := by
      change (C a).disc.framing (v,⟨0,mem_closedBall_self zero_le_one⟩) = _
      rw [hAnn a _ (by change rs a ≤ ‖v.1‖; rw [hv]; exact (htr a).le), smul_zero]
      exact discCoreMap4D_eq_core _ v
    obtain ⟨k,hk⟩ := mem_iUnion.mp hb
    exact cdxS2P2_rich_original_open_core_clear P1 a.1 a.2 v
      (mem_ball_zero_iff.mpr (by rw [hv]; exact ht1 a)) k (by rwa [← hOld,← hcore])
  let V (a : A) := {x | P1BStep3MixedChain r ε 3 3 x ((P1.T6₁ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  have hVo (a : A) : IsOpen (V a) :=
    p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by omega)) _
  have hI0V (a : A) : range (I0 a).disc.core ⊆ V a :=
    fun x hx => hMix a x (hSub0 a ((I0 a).disc.range_core_subset hx))
  have hShrink (a : A) := cdxS2P2_shrink_cap_full_and_boundary (I0 a)
    (hVo a) hZcl.isOpen_compl (hI0V a) (hBdy a)
  choose ρ bᵢ I hρ0 hρ1 hext hcore hsub hIV hBdyV using hShrink
  have hSub (a : A) : range (I a).disc.framing ⊆ range (C a).disc.framing :=
    (hsub a).trans (hSub0 a)
  have hExt (a : A) (z : Euc4) : (I a).disc.extMap z = (C a).disc.extMap
      (euc2ProdToEuc4 (t a • (euc4ToEuc2Prod z).1,ρ a • (euc4ToEuc2Prod z).2)) := by
    rw [hext,hex0]; simp [affDisc4D]
  have hIinj (a : A) : Injective (I a).disc.framing := by
    intro p q he
    let sh (p : StandardHandle) : StandardHandle :=
      (⟨t a • p.1.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (ht0 a).le]
        nlinarith [mem_closedBall_zero_iff.mp p.1.2,norm_nonneg (p.1 : Euc2),ht1 a])⟩,
       ⟨ρ a • p.2.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (hρ0 a).le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2,norm_nonneg (p.2 : Euc2),hρ1 a])⟩)
    have hfr (p : StandardHandle) : (I a).disc.framing p = (C a).disc.framing (sh p) := by
      rw [← (I a).disc.extMap_eq,hExt,← (C a).disc.extMap_eq]; simp [sh,handleToEuc4]
    rw [hfr,hfr] at he
    have he' := hInj a he
    exact Prod.ext
      (Subtype.ext (smul_right_injective Euc2 (ht0 a).ne' (congrArg (fun z : StandardHandle => z.1.1) he')))
      (Subtype.ext (smul_right_injective Euc2 (hρ0 a).ne' (congrArg (fun z : StandardHandle => z.2.1) he')))
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have hRoom (a : A) : ∃ O : Set M, IsOpen O ∧ range (bᵢ a).map ⊆ O ∧
      IsCompact (closure O) ∧ closure O ⊆ V a ∩ ZBᶜ := by
    refine close3A_exists_precompact_open (isCompact_range (bᵢ a).isEmbedding.continuous)
      ((hVo a).inter hZcl.isOpen_compl) ?_
    rintro _ ⟨p,rfl⟩
    exact ⟨hIV a ⟨p.1,(I a).disc.agrees_boundary p⟩,hBdyV a (mem_range_self p)⟩
  choose O hOo hBO hOc hOsub using hRoom
  refine ⟨bᵢ,I,ρ,O,fun a => ⟨hρ0 a,hρ1 a⟩,hExt,hSub,hIinj,
    fun _ _ hn => (hPw hn).mono (hSub _) (hSub _),hOo,hBO,?_,hOc,?_⟩
  · exact p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 3) (m_del := 3)
      (by omega) (by omega) (fun k a => closure (O ⟨k,a⟩))
      (fun k a x hx => (hOsub ⟨k,a⟩ hx).1)
  · exact disjoint_iUnion_left.mpr fun a => disjoint_left.mpr fun x hx hb => (hOsub a hx).2 hb

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_rich_inner_cap_boundary_rooms
