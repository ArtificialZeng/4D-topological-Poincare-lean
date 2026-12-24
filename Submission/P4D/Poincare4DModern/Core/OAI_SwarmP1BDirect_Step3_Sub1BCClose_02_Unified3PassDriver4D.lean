import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_01_GenPosAndHopHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Unconditional Closure of `P1BStep3Unified3PassDriver`
(`OAI_SwarmP1BDirect_Step3_Sub1BCClose_02_Unified3PassDriver4D`)

Closes **`P1BStep3Unified3PassDriver`** unconditionally (at `m_rad = 42 ≤ 47` hops, zero sequential
hop blowup!) by instantiating `p1bStep3_unified_threePass_disks_of_clearOracle`
(`Step3_Sub1BCClose_01`) with `P1BStep3ClearCapOffSideCapEngine` and
`p1bStep3_unified_Kprot_of_lf_caps` (`Step3_Sub1DClose_01`):
- **`p1bStep3_unified_3pass_driver_uncond : P1BStep3Unified3PassDriver`**
- **`p1bStep3_unified_step3Sub1_of_engine`**: reduces literal `hP1B_3A` directly to
  `P1BStep3ClearCapOffSideCapEngine` alone!
- **`p1bStep3_unified_step3_of_engine`**: reduces `P1BDirectV2Step3` directly to
  `P1BStep3ClearCapOffSideCapEngine` alone!
- **`p1bStep3_unified_hP1B_v3_of_engine`**: reduces frozen `Poincare4DModern.Core.hP1B_v3` directly
  to `P1BStep3ClearCapOffSideCapEngine` alone!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section CloseUnified3PassDriver

/-- Bridge: any `P1BStep3ClearCapOffSideCapEngine` immediately realizes
`P1BStep3AbstractClearOracle C1` on any collar+`L`-shrunk `C1`! -/
theorem p1bStep3_abstractClearOracle_of_engine
    (hEng : P1BStep3ClearCapOffSideCapEngine)
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    (dec : ∀ m, SixLevelTowerDecomp (C1.T6 m).tower) :
    P1BStep3AbstractClearOracle C1 := by
  intro M_rad hM F a b hab Ω_room hΩ_open hΩ_sub
  let Idx := Σ m : OG.κ, (C1.T6 m).tower.Terminal
  let S_prot : Set Idx := {c | c ≠ a ∧ c ≠ b}
  have hK_eq : F.Kprot a b = ⋃ c ∈ S_prot, range (F.cap c.1 c.2).disc.disc.core := by
    ext x; constructor
    · intro hx; rcases mem_iUnion.mp hx with ⟨⟨c, hc⟩, hxc⟩; exact mem_iUnion₂.mpr ⟨c, hc, hxc⟩
    · intro hx; rcases mem_iUnion₂.mp hx with ⟨c, hc, hxc⟩; exact mem_iUnion.mpr ⟨⟨c, hc⟩, hxc⟩
  have hb_notS : b ∉ S_prot := fun h => h.2 rfl
  obtain ⟨hK_cl', hK_base', hK_real'⟩ :=
    p1bStep3_unified_Kprot_of_lf_caps dec F.cap F.open_own F.foreign_base
      (F.locallyFinite hM) (l := b.1) (s := b.2) S_prot hb_notS
  rw [← hK_eq] at hK_cl' hK_base' hK_real'
  have hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (F.cap a.1 a.2).disc.disc.core p.1 = (F.cap a.1 a.2).disc.disc.core p.2}.Finite :=
    (F.fin_dp a a).subset fun p ⟨hne, hEq⟩ => ⟨fun h => hne (congrArg Prod.snd h), hEq⟩
  have hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (F.cap b.1 b.2).disc.disc.core p.1 = (F.cap b.1 b.2).disc.disc.core p.2}.Finite :=
    (F.fin_dp b b).subset fun p ⟨hne, hEq⟩ => ⟨fun h => hne (congrArg Prod.snd h), hEq⟩
  have hCG_fin : {p : ClosedD2 × ClosedD2 |
      (F.cap a.1 a.2).disc.disc.core p.1 = (F.cap b.1 b.2).disc.disc.core p.2}.Finite :=
    (F.fin_dp a b).subset fun p hEq => ⟨fun h => hab (congrArg Prod.fst h), hEq⟩
  have hCG_tr : ∀ x y : ClosedD2,
      (F.cap a.1 a.2).disc.disc.core x = (F.cap b.1 b.2).disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (F.cap a.1 a.2).disc.disc)
        (discCoreMap4D (F.cap b.1 b.2).disc.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq
    have h := F.transv a b x y (fun h => hab (congrArg Prod.fst h)) hEq
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hCG_simple_C : ∀ x y : ClosedD2,
      (F.cap a.1 a.2).disc.disc.core x = (F.cap b.1 b.2).disc.disc.core y →
      ∀ v : ClosedD2, (F.cap a.1 a.2).disc.disc.core v = (F.cap a.1 a.2).disc.disc.core x → v = x := by
    intro x y hEq v hv
    by_contra hne
    exact F.no_triple a b a x y v
      (fun h => hab (congrArg Prod.fst h))
      (fun h => hne (congrArg Prod.snd h).symm)
      (fun h => hab (congrArg Prod.fst h).symm)
      hEq hv.symm
  have hCG_simple_G : ∀ x y : ClosedD2,
      (F.cap a.1 a.2).disc.disc.core x = (F.cap b.1 b.2).disc.disc.core y →
      ∀ w : ClosedD2, (F.cap b.1 b.2).disc.disc.core w = (F.cap b.1 b.2).disc.disc.core y → w = y := by
    intro x y hEq w hw
    by_contra hne
    exact F.no_triple a b b x y w
      (fun h => hab (congrArg Prod.fst h))
      (fun h => hab (congrArg Prod.fst h))
      (fun h => hne (congrArg Prod.snd h).symm)
      hEq (hEq.trans hw.symm)
  have hX_disj_G : Disjoint (F.Xkeep a b) (range (F.cap b.1 b.2).disc.disc.core) := by
    rw [Set.disjoint_left]
    rintro z ⟨hzA, hzK⟩ hzB
    exact Set.disjoint_left.mp (F.disj_inter_Kprot hab) ⟨hzA, hzB⟩ hzK
  obtain ⟨C', O_X, hdisj_G, hdp_fin, hopen_own, hfor_base, hobs_clear, hcore_sub,
      _, heq_Kprot, hOX_open, hX_sub, _, hgerm_OX⟩ :=
    hEng ε P OG D H5 C1 hCol dec
      (F.cap a.1 a.2) hC_fin (F.open_own a.1 a.2) (F.foreign_base a.1 a.2) (F.obs_clear a.1 a.2)
      (F.cap b.1 b.2) hab hG_fin (F.open_own b.1 b.2) (F.foreign_base b.1 b.2) (F.obs_clear b.1 b.2)
      hCG_fin hCG_tr hCG_simple_C hCG_simple_G
      hΩ_open (subset_union_left.trans hΩ_sub) (subset_union_right.trans hΩ_sub)
      hK_cl' hK_base' (hK_real' _ _)
      (F.target_Kprot_preimage_finite hM a b)
      (F.disj_inter_Kprot hab)
      (F.Xkeep_finite hM a b)
      hX_disj_G
      (F.Xkeep_disj_base a b)
  exact ⟨{
    C' := C'
    O_X := O_X
    hOX_open := hOX_open
    hX_sub := hX_sub
    core_sub := hcore_sub.trans (union_subset_union Subset.rfl sdiff_subset)
    disj_G := hdisj_G
    open_own := hopen_own
    foreign_base := hfor_base
    obs_clear := hobs_clear
    dp_fin := hdp_fin
    eq_on_Kprot := heq_Kprot
    germ_on_OX := hgerm_OX
  }⟩

/-- **Unconditional Closure of `P1BStep3Unified3PassDriver`** (`m_rad = 42 ≤ 47` hops, zero
sequential hop blowup across Pass 1 `2 → 6`, Pass 2 `2 + 6 + 6 = 14`, Pass 3 `14 → 42 ≤ 47`)! -/
theorem p1bStep3_unified_3pass_driver_uncond : P1BStep3Unified3PassDriver := by
  intro hEng ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0
  exact p1bStep3_unified_threePass_disks_of_clearOracle C1 S0
    (p1bStep3_abstractClearOracle_of_engine hEng hCol S0.dec)

/-- **Single-Engine Reduction for Literal `hP1B_3A`** (`P1BDirectV2Step3Sub1_PrecontractAndSeparate True True`). -/
theorem p1bStep3_unified_step3Sub1_of_engine (hEng : P1BStep3ClearCapOffSideCapEngine) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_unified_step3Sub1_of_engine_and_driver hEng p1bStep3_unified_3pass_driver_uncond

/-- **Single-Engine Reduction for ALL of `P1BDirectV2Step3`**. -/
theorem p1bStep3_unified_step3_of_engine (hEng : P1BStep3ClearCapOffSideCapEngine) :
    P1BDirectV2Step3 :=
  p1bStep3_unified_step3_of_engine_and_driver hEng p1bStep3_unified_3pass_driver_uncond

/-- **Single-Engine Reduction for Unconditional Frozen `Poincare4DModern.Core.hP1B_v3`**. -/
theorem p1bStep3_unified_hP1B_v3_of_engine (hEng : P1BStep3ClearCapOffSideCapEngine) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_unified_hP1B_v3_of_engine_and_driver hEng p1bStep3_unified_3pass_driver_uncond

end CloseUnified3PassDriver

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_unified_3pass_driver_uncond
#print axioms Poincare4DModern.Core.p1bStep3_unified_step3Sub1_of_engine
#print axioms Poincare4DModern.Core.p1bStep3_unified_step3_of_engine
#print axioms Poincare4DModern.Core.p1bStep3_unified_hP1B_v3_of_engine
