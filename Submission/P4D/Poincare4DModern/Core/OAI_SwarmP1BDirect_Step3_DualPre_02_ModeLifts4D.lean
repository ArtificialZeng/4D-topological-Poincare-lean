import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_DualPre_01_NormalCompress4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Height-3/4 Mode-I & Mode-II Tower Lifts (`OAI_SwarmP1BDirect_Step3_DualPre_02_ModeLifts4D`)

Unconditional external and internal inductive OAI tower lifts powering Corrected Route B
(`3A-1` Stage-2 dual spheres `S_{i₁}(k)` and Half-2 `F_-(k)`):
- **`p1bStep3_lift_stage1_child_modeI`**: Height-4 internal Mode-I polar lift `P1BStep3PolarLiftSpec 4`
  of every Stage-1 child `dec.h₁ i₁` inside `U_box ⊆ T6.W ⊆ H5.U k` (`E_caps = E_open = ∅`).
- **`p1bStep3_lift_stage2_child_modeII`**: Height-3 external Mode-II polar lift
  `P1BStep3PolarLiftSpec 3` of every Stage-2 child `dec.h₂ i₁ i₂`, pre-compressing external caps
  via `p1bStep3_cap_compressNormal_into_open` into `V_ext \ (T6.Φ '' K_av)`.
- **`p1bStep3_lift_stage1_child_modeII`**: Height-4 external Mode-II polar lift
  `P1BStep3PolarLiftSpec 4` of every Stage-1 child `dec.h₁ i₁` over external `cap7` caps
  (feeding `puncturedSphereLikeGrope (a := 3)` + `step1_multiGrope_contract_and_pushOff (a := 3)`!).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section ModeOneAndTwoLifts

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Unconditional Height-4 Mode-I Polar Lift (`p1bStep3_lift_stage1_child_modeI`)**. -/
theorem p1bStep3_lift_stage1_child_modeI
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet)
    {U_box : Set complexTwoSpace}
    (hU_o : IsOpen U_box) (hU_W : U_box ⊆ T6.W)
    (hU_int : (dec.h₁ i₁).interiorSupport ⊆ U_box)
    (hU_disj : Disjoint U_box (dec.h₁ i₁).attachingBoundary.support) :
    P1BStep3PolarLiftSpec (K := OG.obstacleWExt) 4
      (dec.h₁ i₁).attachingBoundary T6.W U_box T6.Φ ∅ ∅ := by
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hStep2 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 3)
    (dec.r₂ i₁) (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
    (dec.h₂ i₁) ha₂ T6.openW T6.smooth T6.regular T6.injective hs₂ hW_obs
    hU_o hU_W (dec.eq₂ i₁ ▸ hU_int) (by simpa [dec.eq₂ i₁] using hU_disj)
    (fun _ => ∅) (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => Subset.rfl)
    (fun _ => empty_disjoint _) (fun _ _ _ => empty_disjoint _)
    (fun i₂ U₂ hU₂_o hU₂_sub hU₂_int hU₂_disj =>
      p1bStep3_lift_stage2_child_modeI T6 dec i₁ i₂ hU₂_o (hU₂_sub.trans hU_W) hU₂_int hU₂_disj)
  simpa [dec.eq₂ i₁] using hStep2

private lemma p1bStep3_attach_child_interior_disj
    {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
    (hadm : (Tower.attach r h).Admissible) (o : r.Outlet) :
    Disjoint (h o).interiorSupport r.surface.image ∧
    (∀ o' : r.Outlet, o ≠ o' → Disjoint (h o).interiorSupport (h o').support) :=
  ⟨(hadm.interior_disjoint o).mono_right subset_union_left,
   fun _ hne => hadm.sibling_interior_disjoint hne⟩

private lemma p1bStep3_child_int_sub_parent_int
    {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
    (hadm : (Tower.attach r h).Admissible) (o : r.Outlet) :
    (h o).interiorSupport ⊆ (Tower.attach r h).interiorSupport := by
  intro x hx
  refine ⟨Tower.child_subset h o ((h o).nostrict hx), fun hb => ?_⟩
  exact Set.disjoint_left.mp (hadm.interior_disjoint o) hx
    (subset_union_left (r.surface.attachingBoundary_subset_image hb))

private lemma p1bStep3_stage6_outlet_sub_int (r₆ : TowerStage .partiallyCapped) (o : r₆.Outlet) :
    (r₆.outletCircle o).support ⊆ r₆.interiorSupport := by
  intro x hx
  have h1 := r₆.surface.outgoingBoundary_subset_interior o.1 hx
  exact Or.inl ⟨h1.1, h1.2⟩

omit [SecondCountableTopology M] in
/-- Monotonicity of `P1BStep3PolarLiftSpec` in `(E_caps, E_open)`. -/
lemma p1bStep3_polarLiftSpec_mono
    {d : ℕ} {g : FramedCircle} {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    {Ec₁ Eo₁ Ec₂ Eo₂ : Set M}
    (hEc : Ec₁ ⊆ Ec₂) (hEo : Eo₁ ⊆ Eo₂)
    (hSpec : P1BStep3PolarLiftSpec (K := K) d g W U_box Φ Ec₁ Eo₁) :
    P1BStep3PolarLiftSpec (K := K) d g W U_box Φ Ec₂ Eo₂ := by
  rcases hSpec with ⟨η_max, hη0, hη1, hBody⟩
  refine ⟨η_max, hη0, hη1, fun {η} h0 h1 => ?_⟩
  rcases hBody h0 h1 with ⟨ρ_max, Kb, Ke, hρ0, hKb_c, hKb_s, hKe_c, hKe_s, hLift⟩
  refine ⟨ρ_max, Kb, Ke, hρ0, hKb_c, hKb_s, hKe_c, hKe_s.trans hEo,
    fun ρ hρp hρl {b TW} c1 c2 c3 c4 c5 c6 {sgn} hs hb => ?_⟩
  rcases hLift ρ hρp hρl c1 c2 c3 c4 c5 c6 hs hb with ⟨G, hG1, hG2, hG3, hG4⟩
  exact ⟨G, hG1, hG2, hG3.trans (union_subset_union_left _ (union_subset_union_right _ hEc)), hG4⟩

set_option maxHeartbeats 600000 in
/-- **Unconditional Height-3 Mode-II Polar Lift (`p1bStep3_lift_stage2_child_modeII`)**. -/
theorem p1bStep3_lift_stage2_child_modeII
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_box : Set complexTwoSpace}
    (hU_o : IsOpen U_box) (hU_W : U_box ⊆ T6.W)
    (hU_int : (dec.h₂ i₁ i₂).interiorSupport ⊆ U_box)
    (hU_disj : Disjoint U_box (dec.h₂ i₁ i₂).attachingBoundary.support)
    (C_ext : ∀ (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
        (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet),
      let t := dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    {V_ext : Set M} (hV_o : IsOpen V_ext)
    (hC_core_V : ∀ i₃ i₄ i₅ o, Set.range (C_ext i₃ i₄ i₅ o).disc.disc.core ⊆ V_ext)
    (hC_open_h2 : ∀ i₃ i₄ i₅ o,
      Disjoint ((C_ext i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (T6.Φ '' (dec.h₂ i₁ i₂).support)) :
    ∃ E_caps E_open : Set M,
      IsClosed E_caps ∧ E_open ⊆ E_caps ∧
      E_caps ⊆ V_ext ∧
      E_caps ⊆ (⋃ (i₃) (i₄) (i₅) (o), Set.range (C_ext i₃ i₄ i₅ o).disc.disc.framing) ∧
      E_open ⊆ (⋃ (i₃) (i₄) (i₅) (o),
        (C_ext i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      P1BStep3PolarLiftSpec (K := OG.obstacleWExt) 3
        (dec.h₂ i₁ i₂).attachingBoundary T6.W U_box T6.Φ E_caps E_open := by
  classical
  have : CompactSpace StandardHandle := inferInstance
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ (i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ (i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₃).sub i₄
  have ha₆ (i₃ i₄ i₅) : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ (ha₅ i₃ i₄).sub i₅
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hs₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support ⊆ T6.W :=
    dec.eq₃ i₁ i₂ ▸ (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  let K_av (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
      (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) : Set complexTwoSpace :=
    (dec.r₃ i₁ i₂).surface.image ∪
    (⋃ i₃' : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}, (dec.h₃ i₁ i₂ i₃'.1).support) ∪
    (dec.r₄ i₁ i₂ i₃).surface.image ∪
    (⋃ i₄' : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}, (dec.h₄ i₁ i₂ i₃ i₄'.1).support) ∪
    (dec.r₅ i₁ i₂ i₃ i₄).surface.image ∪
    (⋃ i₅' : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}, (dec.h₅ i₁ i₂ i₃ i₄ i₅'.1).support)
  have hKav_sub (i₃ i₄ i₅) : K_av i₃ i₄ i₅ ⊆ (dec.h₂ i₁ i₂).support := by
    rw [dec.eq₃ i₁ i₂]
    have h4 : (dec.h₃ i₁ i₂ i₃).support ⊆ (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support :=
      Tower.child_subset _ i₃
    have h5 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by
      rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset _ i₄
    have hr4 : (dec.r₄ i₁ i₂ i₃).surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support := by
      rw [dec.eq₄ i₁ i₂ i₃]; exact subset_union_left.trans (Tower.stage _)
    have hsib4 : (⋃ i₄' : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄},
        (dec.h₄ i₁ i₂ i₃ i₄'.1).support) ⊆ (dec.h₃ i₁ i₂ i₃).support :=
      iUnion_subset fun i₄' => by rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset _ i₄'.1
    have hr5 : (dec.r₅ i₁ i₂ i₃ i₄).surface.image ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := by
      rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact subset_union_left.trans (Tower.stage _)
    have hsib5 : (⋃ i₅' : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅},
        (dec.h₅ i₁ i₂ i₃ i₄ i₅'.1).support) ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support :=
      iUnion_subset fun i₅' => by rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact Tower.child_subset _ i₅'.1
    refine union_subset (union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_) ?_
    · exact subset_union_left.trans (Tower.stage _)
    · exact iUnion_subset fun (i₃' : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}) =>
        Tower.child_subset _ i₃'.1
    · exact hr4.trans h4
    · exact hsib4.trans h4
    · exact (hr5.trans h5).trans h4
    · exact (hsib5.trans h5).trans h4
  have hKav_cpt (i₃ i₄ i₅) : IsCompact (K_av i₃ i₄ i₅) := by
    have _ : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
    have _ : Finite (dec.r₄ i₁ i₂ i₃).Outlet := inferInstance
    have _ : Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := inferInstance
    have c1 : IsCompact (⋃ i₃' : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃},
        (dec.h₃ i₁ i₂ i₃'.1).support) :=
      isCompact_iUnion fun x => (dec.h₃ i₁ i₂ x.1).compact_support
    have c2 : IsCompact (⋃ i₄' : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄},
        (dec.h₄ i₁ i₂ i₃ i₄'.1).support) :=
      isCompact_iUnion fun x => (dec.h₄ i₁ i₂ i₃ x.1).compact_support
    have c3 : IsCompact (⋃ i₅' : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅},
        (dec.h₅ i₁ i₂ i₃ i₄ i₅'.1).support) :=
      isCompact_iUnion fun x => (dec.h₅ i₁ i₂ i₃ i₄ x.1).compact_support
    exact (((((dec.r₃ i₁ i₂).surface.isCompact_image.union c1).union
      (dec.r₄ i₁ i₂ i₃).surface.isCompact_image).union c2).union
      (dec.r₅ i₁ i₂ i₃ i₄).surface.isCompact_image).union c3
  have hOut_disj_Kav (i₃ i₄ i₅ o) :
      Disjoint ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support (K_av i₃ i₄ i₅) := by
    have h6_int : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆
        (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
      intro x hx
      have h' := (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport_eq ▸
        p1bStep3_stage6_outlet_sub_int _ o hx
      rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact ⟨Tower.stage _ h'.1, h'.2⟩
    have h5_int : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆
        (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
      rw [dec.eq₅ i₁ i₂ i₃ i₄]
      exact h6_int.trans (p1bStep3_child_int_sub_parent_int (ha₅ i₃ i₄) i₅)
    have h4_int : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆
        (dec.h₃ i₁ i₂ i₃).interiorSupport := by
      rw [dec.eq₄ i₁ i₂ i₃]
      exact h5_int.trans (p1bStep3_child_int_sub_parent_int (ha₄ i₃) i₄)
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_) ?_
    · exact (p1bStep3_attach_child_interior_disj ha₃ i₃).1.mono_left h4_int
    · exact disjoint_iUnion_right.mpr fun (x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}) =>
        (p1bStep3_attach_child_interior_disj ha₃ i₃).2 x.1 x.2.symm |>.mono_left h4_int
    · exact (p1bStep3_attach_child_interior_disj (ha₄ i₃) i₄).1.mono_left h5_int
    · exact disjoint_iUnion_right.mpr fun (x : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}) =>
        (p1bStep3_attach_child_interior_disj (ha₄ i₃) i₄).2 x.1 x.2.symm |>.mono_left h5_int
    · exact (p1bStep3_attach_child_interior_disj (ha₅ i₃ i₄) i₅).1.mono_left h6_int
    · exact disjoint_iUnion_right.mpr fun (x : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}) =>
        (p1bStep3_attach_child_interior_disj (ha₅ i₃ i₄) i₅).2 x.1 x.2.symm |>.mono_left h6_int
  have hThin_ex : ∀ i₃ i₄ i₅ o,
      ∃ (b' : FramedDiskBoundary M OG.obstacleWExt) (C' : SmoothCap4D b'),
        Set.range C'.disc.framing ⊆ V_ext ∧
        Disjoint (Set.range C'.disc.framing) (T6.Φ '' K_av i₃ i₄ i₅) ∧
        Set.range C'.disc.framing ⊆ Set.range (C_ext i₃ i₄ i₅ o).disc.disc.framing ∧
        C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (C_ext i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (T6.Φ ∘ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).chart)) := by
    intro i₃ i₄ i₅ o
    have hKimg_cl : IsClosed (T6.Φ '' K_av i₃ i₄ i₅) :=
      ((hKav_cpt i₃ i₄ i₅).image_of_continuousOn
        (T6.smooth.continuousOn.mono ((hKav_sub i₃ i₄ i₅).trans (dec.eq₃ i₁ i₂ ▸ hs₃)))).isClosed
    have hcore_sub : Set.range (C_ext i₃ i₄ i₅ o).disc.disc.core ⊆
        V_ext \ (T6.Φ '' K_av i₃ i₄ i₅) := by
      rintro y ⟨u, rfl⟩
      refine ⟨hC_core_V i₃ i₄ i₅ o ⟨u, rfl⟩, fun hyK => ?_⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp (hC_open_h2 i₃ i₄ i₅ o)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
          (image_mono (hKav_sub i₃ i₄ i₅) hyK)
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
        have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
          ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, hu1], rfl⟩
        have hcol := (C_ext i₃ i₄ i₅ o).collar.self_of_nhdsSet hp_att
        have hp_euc : complexTwoToEuc4CLE_A8 p =
            handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
        change T6.Φ ((T6.tower.terminalBoundary _).chart p) =
          (C_ext i₃ i₄ i₅ o).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
        rw [hp_euc, (C_ext i₃ i₄ i₅ o).disc.disc.extMap_eq] at hcol
        have hmem_out : (T6.tower.terminalBoundary
            (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart p ∈
            ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support := by
          rw [dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
          rw [← ((ha₆ i₃ i₄ i₅).entry o).framedCircle_image_eq]
          exact ⟨p, hp_att, rfl⟩
        rcases hyK with ⟨x, hxK, hxEq⟩
        have hsubW : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ T6.W :=
          (((dec.r₆ i₁ i₂ i₃ i₄ i₅).tips o).trans (dec.r₆ i₁ i₂ i₃ i₄ i₅).nostrict).trans
            ((Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅)).trans
              ((dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans
                ((dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans
                  ((dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃))))
        have hEqx : x = (T6.tower.terminalBoundary
            (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart p :=
          T6.injective ((dec.eq₃ i₁ i₂ ▸ hs₃) (hKav_sub i₃ i₄ i₅ hxK))
            (hsubW hmem_out) (hxEq.trans hcol.symm)
        exact Set.disjoint_left.mp (hOut_disj_Kav i₃ i₄ i₅ o) hmem_out (hEqx ▸ hxK)
    obtain ⟨b', C', hsub, hRsub, hOsub, _, _, _, hgerm⟩ :=
      p1bStep3_cap_compressNormal_into_open (C_ext i₃ i₄ i₅ o).disc (hV_o.sdiff hKimg_cl) hcore_sub
    have hEntry_germ :
        (T6.Φ ∘ (T6.tower.terminalBoundary
          (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).chart) := by
      rw [dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
      exact ((ha₆ i₃ i₄ i₅).entry o).fun_comp T6.Φ
    exact ⟨b', C', hsub.trans sdiff_subset,
      Set.disjoint_left.mpr fun _ hy hK => (hsub hy).2 hK,
      hRsub, hOsub, hgerm.trans ((C_ext i₃ i₄ i₅ o).collar.symm.trans hEntry_germ)⟩
  choose b_th C_th hth_V hth_Kav hth_R hth_O hth_col using hThin_ex
  let E5c (i₃ i₄ i₅) : Set M := ⋃ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
    Set.range (C_th i₃ i₄ i₅ o).disc.framing
  let E5o (i₃ i₄ i₅) : Set M := ⋃ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
    (C_th i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  let E4c (i₃ i₄) : Set M := ⋃ i₅, E5c i₃ i₄ i₅
  let E4o (i₃ i₄) : Set M := ⋃ i₅, E5o i₃ i₄ i₅
  let E3c (i₃) : Set M := ⋃ i₄, E4c i₃ i₄
  let E3o (i₃) : Set M := ⋃ i₄, E4o i₃ i₄
  have hE5c_cl (i₃ i₄ i₅) : IsClosed (E5c i₃ i₄ i₅) := by
    have _ : Finite (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet := inferInstance
    exact isClosed_iUnion_of_finite fun o =>
      (isCompact_range (C_th i₃ i₄ i₅ o).disc.framing.continuous).isClosed
  have hE4c_cl (i₃ i₄) : IsClosed (E4c i₃ i₄) := by
    have _ : Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := inferInstance
    exact isClosed_iUnion_of_finite (hE5c_cl i₃ i₄)
  have hE3c_cl (i₃) : IsClosed (E3c i₃) := by
    have _ : Finite (dec.r₄ i₁ i₂ i₃).Outlet := inferInstance
    exact isClosed_iUnion_of_finite (hE4c_cl i₃)
  have hE2c_cl : IsClosed (⋃ i₃, E3c i₃) := by
    have _ : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
    exact isClosed_iUnion_of_finite hE3c_cl
  have hStep3 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 2)
    (dec.r₃ i₁ i₂) (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩)
    (dec.h₃ i₁ i₂) ha₃ T6.openW T6.smooth T6.regular T6.injective hs₃ hW_obs
    hU_o hU_W (dec.eq₃ i₁ i₂ ▸ hU_int) (by simpa [dec.eq₃ i₁ i₂] using hU_disj)
    E3c E3o hE3c_cl
    (fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o => image_subset_range _ _)
    (fun i₃ => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
      disjoint_iUnion_left.mpr fun o => (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
          (subset_union_left.trans subset_union_left))))))
    (fun i₃ i₃' hne => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
      disjoint_iUnion_left.mpr fun o => (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
        ((subset_iUnion (fun x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃} =>
          (dec.h₃ i₁ i₂ x.1).support) ⟨i₃', hne.symm⟩).trans
          (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left)))))))
    (fun i₃ U₃ hU₃_o hU₃_sub hU₃_int hU₃_disj => by
      have hs₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).support ⊆ T6.W :=
        dec.eq₄ i₁ i₂ i₃ ▸ (Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃
      have hStep4 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 1)
        (dec.r₄ i₁ i₂ i₃) (by obtain ⟨x⟩ := dec.ne₄ i₁ i₂ i₃; exact ⟨x.1, x.2⟩)
        (dec.h₄ i₁ i₂ i₃) (ha₄ i₃) T6.openW T6.smooth T6.regular T6.injective hs₄ hW_obs
        hU₃_o (hU₃_sub.trans hU_W) (dec.eq₄ i₁ i₂ i₃ ▸ hU₃_int)
        (by simpa [dec.eq₄ i₁ i₂ i₃] using hU₃_disj)
        (E4c i₃) (E4o i₃) (hE4c_cl i₃)
        (fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o => image_subset_range _ _)
        (fun i₄ => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
          (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
            (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
        (fun i₄ i₄' hne => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
          (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
            ((subset_iUnion (fun x : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄} =>
              (dec.h₄ i₁ i₂ i₃ x.1).support) ⟨i₄', hne.symm⟩).trans
              (subset_union_right.trans (subset_union_left.trans subset_union_left)))))
        (fun i₄ U₄ hU₄_o hU₄_sub hU₄_int hU₄_disj => by
          have hs₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).support ⊆ T6.W :=
            dec.eq₅ i₁ i₂ i₃ i₄ ▸ (Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans hs₄
          have hStep5 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 0)
            (dec.r₅ i₁ i₂ i₃ i₄) (by obtain ⟨x⟩ := dec.ne₅ i₁ i₂ i₃ i₄; exact ⟨x.1, x.2⟩)
            (dec.h₅ i₁ i₂ i₃ i₄) (ha₅ i₃ i₄) T6.openW T6.smooth T6.regular T6.injective hs₅ hW_obs
            hU₄_o (hU₄_sub.trans (hU₃_sub.trans hU_W))
            (dec.eq₅ i₁ i₂ i₃ i₄ ▸ hU₄_int) (by simpa [dec.eq₅ i₁ i₂ i₃ i₄] using hU₄_disj)
            (E5c i₃ i₄) (E5o i₃ i₄) (hE5c_cl i₃ i₄)
            (fun i₅ => iUnion_mono fun o => image_subset_range _ _)
            (fun i₅ => disjoint_iUnion_left.mpr fun o =>
              (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
                (subset_union_right.trans subset_union_left)))
            (fun i₅ i₅' hne => disjoint_iUnion_left.mpr fun o =>
              (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
                ((subset_iUnion (fun x : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅} =>
                  (dec.h₅ i₁ i₂ i₃ i₄ x.1).support) ⟨i₅', hne.symm⟩).trans subset_union_right)))
            (fun i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj => by
              have hEq6 := dec.eq₆ i₁ i₂ i₃ i₄ i₅
              have hr₆_W : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.W :=
                (Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅)).trans
                  ((hEq6 ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans hs₅)
              have hr₆_int : (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ U₅ := by
                intro x hx
                have hx' := (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport_eq ▸ hx
                apply hU₅_int; rw [hEq6]; exact ⟨Tower.stage _ hx'.1, hx'.2⟩
              have hr₆_h2 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.image ⊆ (dec.h₂ i₁ i₂).support := by
                rw [dec.eq₃ i₁ i₂]
                have s6 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.image ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := by
                  rw [hEq6]; exact subset_union_left.trans (Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅))
                have s5 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := by
                  rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅
                have s4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by
                  rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄
                exact ((s6.trans s5).trans s4).trans (Tower.child_subset (dec.h₃ i₁ i₂) i₃)
              have hres := p1bStep3_lift_oaiStage6_outer (K := OG.obstacleWExt)
                (dec.r₆ i₁ i₂ i₃ i₄ i₅) T6.openW T6.smooth T6.regular T6.injective hr₆_W hW_obs
                hU₅_o (hU₅_sub.trans (hU₄_sub.trans (hU₃_sub.trans hU_W))) hr₆_int
                (by simpa [hEq6] using hU₅_disj)
                (C_th i₃ i₄ i₅) (hth_col i₃ i₄ i₅)
                (fun o => (hC_open_h2 i₃ i₄ i₅ o).mono (hth_O i₃ i₄ i₅ o) (image_mono hr₆_h2))
              simpa [hEq6, E5c, E5o] using hres)
          simpa [dec.eq₅ i₁ i₂ i₃ i₄] using hStep5)
      simpa [dec.eq₄ i₁ i₂ i₃] using hStep4)
  refine ⟨⋃ i₃, E3c i₃, ⋃ i₃, E3o i₃, hE2c_cl,
    iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
      image_subset_range _ _,
    iUnion_subset fun i₃ => iUnion_subset fun i₄ => iUnion_subset fun i₅ => iUnion_subset fun o =>
      hth_V i₃ i₄ i₅ o,
    iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
      hth_R i₃ i₄ i₅ o,
    iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
      hth_O i₃ i₄ i₅ o,
    by simpa [dec.eq₃ i₁ i₂] using hStep3⟩

set_option maxHeartbeats 600000 in
/-- **Unconditional Height-4 Mode-II Polar Lift (`p1bStep3_lift_stage1_child_modeII`)**. -/
theorem p1bStep3_lift_stage1_child_modeII
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet)
    {U_box : Set complexTwoSpace}
    (hU_o : IsOpen U_box) (hU_W : U_box ⊆ T6.W)
    (hU_int : (dec.h₁ i₁).interiorSupport ⊆ U_box)
    (hU_disj : Disjoint U_box (dec.h₁ i₁).attachingBoundary.support)
    (cap7 : ∀ t : T6.tower.Terminal,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    {V_ext : Set M} (hV_o : IsOpen V_ext)
    (hC_core_V : ∀ t, Set.range (cap7 t).disc.disc.core ⊆ V_ext)
    (hC_open_h1 : ∀ t,
      Disjoint ((cap7 t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (T6.Φ '' (dec.h₁ i₁).support)) :
    ∃ E_caps E_open : Set M,
      IsClosed E_caps ∧ E_open ⊆ E_caps ∧
      E_caps ⊆ V_ext ∧
      E_caps ⊆ (⋃ (i₂ : (dec.r₂ i₁).Outlet) (i₃) (i₄) (i₅) (o),
        Set.range (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing) ∧
      E_open ⊆ (⋃ (i₂ : (dec.r₂ i₁).Outlet) (i₃) (i₄) (i₅) (o),
        (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing ''
          {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      P1BStep3PolarLiftSpec (K := OG.obstacleWExt) 4
        (dec.h₁ i₁).attachingBoundary T6.W U_box T6.Φ E_caps E_open := by
  classical
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  let K_av2 (i₂ : (dec.r₂ i₁).Outlet) : Set complexTwoSpace :=
    (dec.r₂ i₁).surface.image ∪
    (⋃ i₂' : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}, (dec.h₂ i₁ i₂'.1).support)
  have hKav2_sub (i₂) : K_av2 i₂ ⊆ (dec.h₁ i₁).support := by
    rw [dec.eq₂ i₁]
    exact union_subset (subset_union_left.trans (Tower.stage _))
      (iUnion_subset fun (x : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}) => Tower.child_subset _ x.1)
  have hKav2_cl (i₂) : IsClosed (T6.Φ '' K_av2 i₂) := by
    have _ : Finite (dec.r₂ i₁).Outlet := inferInstance
    exact (((dec.r₂ i₁).surface.isCompact_image.union
      (isCompact_iUnion fun (x : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}) =>
        (dec.h₂ i₁ x.1).compact_support)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((hKav2_sub i₂).trans (dec.eq₂ i₁ ▸ hs₂)))).isClosed
  have hSub_ex : ∀ i₂ : (dec.r₂ i₁).Outlet,
      ∃ (Ec Eo : Set M),
        IsClosed Ec ∧ Eo ⊆ Ec ∧ Ec ⊆ V_ext \ (T6.Φ '' K_av2 i₂) ∧
        Ec ⊆ (⋃ (i₃) (i₄) (i₅) (o),
          Set.range (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing) ∧
        Eo ⊆ (⋃ (i₃) (i₄) (i₅) (o),
          (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing ''
            {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
        (∀ U₂ : Set complexTwoSpace, IsOpen U₂ → U₂ ⊆ U_box →
          (dec.h₂ i₁ i₂).interiorSupport ⊆ U₂ →
          Disjoint U₂ (dec.h₂ i₁ i₂).attachingBoundary.support →
          P1BStep3PolarLiftSpec (K := OG.obstacleWExt) 3
            (dec.h₂ i₁ i₂).attachingBoundary T6.W U₂ T6.Φ Ec Eo) := by
    intro i₂
    have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
    have ha₄ (i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
      dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
    have ha₅ (i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
      dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₃).sub i₄
    have ha₆ (i₃ i₄ i₅) : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
      dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ (ha₅ i₃ i₄).sub i₅
    have hCore2 : ∀ i₃ i₄ i₅ o,
        Set.range (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.core ⊆
          V_ext \ (T6.Φ '' K_av2 i₂) := by
      rintro i₃ i₄ i₅ o y ⟨u, rfl⟩
      refine ⟨hC_core_V _ ⟨u, rfl⟩, fun hyK => ?_⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp (hC_open_h1 _)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
          (image_mono (hKav2_sub i₂) hyK)
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
        have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
          ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, hu1], rfl⟩
        let t_cur : T6.tower.Terminal := dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩
        have hcol := (cap7 t_cur).collar.self_of_nhdsSet hp_att
        have hp_euc : complexTwoToEuc4CLE_A8 p =
            handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
        change T6.Φ ((T6.tower.terminalBoundary t_cur).chart p) =
          (cap7 t_cur).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
        rw [hp_euc, (cap7 t_cur).disc.disc.extMap_eq] at hcol
        have hmem_out : (T6.tower.terminalBoundary
            (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart p ∈
            (dec.h₂ i₁ i₂).interiorSupport := by
          rw [dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
          let y6 : complexTwoSpace := (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).attachingBoundary.chart p
          have hm6 : y6 ∈ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support := by
            rw [← ((ha₆ i₃ i₄ i₅).entry o).framedCircle_image_eq]; exact ⟨p, hp_att, rfl⟩
          have h' := (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport_eq ▸
            p1bStep3_stage6_outlet_sub_int _ o hm6
          have hm5 : y6 ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
            rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact ⟨Tower.stage _ h'.1, h'.2⟩
          have hm4 : y6 ∈ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
            rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact p1bStep3_child_int_sub_parent_int (ha₅ i₃ i₄) i₅ hm5
          have hm3 : y6 ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
            rw [dec.eq₄ i₁ i₂ i₃]; exact p1bStep3_child_int_sub_parent_int (ha₄ i₃) i₄ hm4
          rw [dec.eq₃ i₁ i₂]; exact p1bStep3_child_int_sub_parent_int ha₃ i₃ hm3
        rcases hyK with ⟨x, hxK, hxEq⟩
        have hEqx : x = (T6.tower.terminalBoundary
            (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart p :=
          T6.injective ((dec.eq₂ i₁ ▸ hs₂) (hKav2_sub i₂ hxK))
            (hs₂ (Tower.child_subset _ i₂ ((dec.h₂ i₁ i₂).nostrict hmem_out)))
            (hxEq.trans hcol.symm)
        have hdisj : Disjoint (dec.h₂ i₁ i₂).interiorSupport (K_av2 i₂) :=
          Disjoint.union_right (p1bStep3_attach_child_interior_disj ha₂ i₂).1
            (disjoint_iUnion_right.mpr fun (z : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}) =>
              (p1bStep3_attach_child_interior_disj ha₂ i₂).2 z.1 z.2.symm)
        exact Set.disjoint_left.mp hdisj hmem_out (hEqx ▸ hxK)
    have hPre := fun i₃ i₄ i₅ o =>
      p1bStep3_outletDisk_compressNormal_into_open
        (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩))
        (hV_o.sdiff (hKav2_cl i₂)) (hCore2 i₃ i₄ i₅ o)
    choose D_pre hDp_V hDp_R hDp_O _ _ using hPre
    let Ec : Set M := ⋃ (i₃) (i₄) (i₅) (o), Set.range (D_pre i₃ i₄ i₅ o).disc.disc.framing
    let Eo : Set M := ⋃ (i₃) (i₄) (i₅) (o),
      (D_pre i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
    have hEc_cl : IsClosed Ec := by
      have _ : CompactSpace StandardHandle := inferInstance
      have _ : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
      have _ : ∀ i₃, Finite (dec.r₄ i₁ i₂ i₃).Outlet := fun _ => inferInstance
      have _ : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := fun _ _ => inferInstance
      have _ : ∀ i₃ i₄ i₅, Finite (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet := fun _ _ _ => inferInstance
      exact isClosed_iUnion_of_finite fun i₃ => isClosed_iUnion_of_finite fun i₄ =>
        isClosed_iUnion_of_finite fun i₅ => isClosed_iUnion_of_finite fun o =>
          (isCompact_range (D_pre i₃ i₄ i₅ o).disc.disc.framing.continuous).isClosed
    refine ⟨Ec, Eo, hEc_cl,
      iUnion_mono fun _ => iUnion_mono fun _ => iUnion_mono fun _ => iUnion_mono fun _ =>
        image_subset_range _ _,
      iUnion_subset fun i₃ => iUnion_subset fun i₄ => iUnion_subset fun i₅ => iUnion_subset fun o =>
        hDp_V i₃ i₄ i₅ o,
      iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
        hDp_R i₃ i₄ i₅ o,
      iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
        hDp_O i₃ i₄ i₅ o,
      fun U₂ hU₂_o hU₂_sub hU₂_int hU₂_disj => ?_⟩
    obtain ⟨Ec', Eo', _, _, _, hEc'_sub, hEo'_sub, hSpec⟩ :=
      p1bStep3_lift_stage2_child_modeII T6 dec i₁ i₂ hU₂_o (hU₂_sub.trans hU_W) hU₂_int hU₂_disj
        D_pre (hV_o.sdiff (hKav2_cl i₂))
        (fun i₃ i₄ i₅ o => (D_pre i₃ i₄ i₅ o).disc.disc.range_core_subset.trans (hDp_V i₃ i₄ i₅ o))
        (fun i₃ i₄ i₅ o => (hC_open_h1 _).mono (hDp_O i₃ i₄ i₅ o)
          (image_mono (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂)))
    exact p1bStep3_polarLiftSpec_mono hEc'_sub hEo'_sub hSpec
  choose E2c E2o hE2c_cl hE2o_sub hE2c_V hE2c_R hE2o_O hE2_lift using hSub_ex
  have hStep2 := p1bStep3_lift_oaiTower_step (K := OG.obstacleWExt) (d := 3)
    (dec.r₂ i₁) (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
    (dec.h₂ i₁) ha₂ T6.openW T6.smooth T6.regular T6.injective hs₂ hW_obs
    hU_o hU_W (dec.eq₂ i₁ ▸ hU_int) (by simpa [dec.eq₂ i₁] using hU_disj)
    E2c E2o hE2c_cl hE2o_sub
    (fun i₂ => Set.disjoint_left.mpr fun _ hy hr =>
      (hE2c_V i₂ hy).2 (image_mono subset_union_left hr))
    (fun i₂ i₂' hne => Set.disjoint_left.mpr fun _ hy hh =>
      (hE2c_V i₂ hy).2 (image_mono ((subset_iUnion (fun x : {x : (dec.r₂ i₁).Outlet // x ≠ i₂} =>
        (dec.h₂ i₁ x.1).support) ⟨i₂', hne.symm⟩).trans subset_union_right) hh))
    hE2_lift
  have _ : Finite (dec.r₂ i₁).Outlet := inferInstance
  refine ⟨⋃ i₂, E2c i₂, ⋃ i₂, E2o i₂, isClosed_iUnion_of_finite hE2c_cl,
    iUnion_mono hE2o_sub,
    iUnion_subset fun i₂ => (hE2c_V i₂).trans sdiff_subset,
    iUnion_mono hE2c_R, iUnion_mono hE2o_O,
    by simpa [dec.eq₂ i₁] using hStep2⟩

end ModeOneAndTwoLifts

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_lift_stage1_child_modeI
#print axioms Poincare4DModern.Core.p1bStep3_lift_stage2_child_modeII
#print axioms Poincare4DModern.Core.p1bStep3_lift_stage1_child_modeII
