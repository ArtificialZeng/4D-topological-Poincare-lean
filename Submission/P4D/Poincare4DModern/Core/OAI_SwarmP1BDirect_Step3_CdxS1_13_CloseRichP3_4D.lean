import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_11_RichGuardHandleClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_12_RichHandleProtection4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Rich P3: finite protected handle clearance and exact assembly

The guard-ball kernel is invoked in a precompact control neighborhood, with
all global protections restricted to its compact closure. The finite
driver consumes each actual slot once and never introduces a new hit
on a previously clear handle.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2400000
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Driver

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

theorem cdxS1_rich_oneHandleClear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1) :
    CdxUltra3ARichOneHandleClear P1 := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  intro k i Ω h todo C hΩ _hΩobs hnot hH2Ω hWΩ hGΩ hstate
  rcases hstate with ⟨hCΩ,hgen,hbal,hCbase,hCU,hCD,hCG,hCS⟩
  let b := (P1.S_raw_thin k i).b_m
  let SR := P1.S_raw_thin k i
  let T6 := P1.T6₁ h.1
  let dec := P1.dec₁ h.1
  let A := {t : {t : T6.tower.Terminal // dec.isPlusTerminal t = true} //
    cdxUltra3A_termHandle P1 ⟨h.1,t⟩ = h}
  let _ : Fintype A := Fintype.ofFinite A
  let m := Fintype.card A
  let e : Fin m ≃ A := (Fintype.equivFin A).symm
  let t (j : Fin m) := (e j).1
  have ht_handle (j : Fin m) : cdxUltra3A_termHandle P1 ⟨h.1,t j⟩ = h := (e j).2
  have ht_inj : Injective fun j => (t j).1 := fun a b he =>
    e.injective (Subtype.ext (Subtype.ext he))
  have hbProt : Disjoint (range b.map) (cdxS1_richCapProtect P1) :=
    cdxS1_richCap_bdy_clear P1 k i
  have hbRaw : range b.map ⊆ SR.closedCarrier :=
    SR.V_seam_bdy.trans (subset_closure.trans (subset_union_right.trans subset_union_left))
  have hbSlot (q : CdxUltra3ARichHdl P1) : Disjoint (P1.slot_r3 q).closedCarrier (range b.map) :=
    (cdxS1_rich_raw_disj_slot P1 k i q).symm.mono_right hbRaw
  let Z := cdxS1_richKeep P1 h todo
  have hZ : IsClosed Z := cdxS1_richKeep_closed P1 h todo
  have hCZ : Disjoint (range C.disc.core) Z := by
    rw [disjoint_left]
    intro x hx hz
    rcases hz with ((((hb | hu) | hd) | hc) | hs)
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hb
      exact disjoint_left.mp (hCbase l.1) hx hl
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hu
      exact disjoint_left.mp (hCU q) hx hq
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hd
      exact disjoint_left.mp (hCD q) hx hq
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hc
      exact disjoint_left.mp (hCG a.1 a.2) hx ha
    · obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hs
      exact disjoint_left.mp (hCS q (Finset.mem_insert_of_mem hq)) hx hxq
  have hbZ : Disjoint (range b.map) Z := by
    rw [disjoint_left]
    intro x hx hz
    rcases hz with ((((hb | hu) | hd) | hc) | hs)
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hb
      exact disjoint_left.mp hbProt hx (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l.1,hl⟩))))
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hu
      exact disjoint_left.mp hbProt hx (Or.inl (Or.inr (mem_iUnion.mpr ⟨q,hq⟩)))
    · obtain ⟨q,hq⟩ := mem_iUnion.mp hd
      exact disjoint_left.mp hbProt hx (Or.inr (mem_iUnion.mpr ⟨q,hq⟩))
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hc
      exact disjoint_left.mp hbProt hx (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr
        ⟨(⟨a.1.1,a.1.2⟩ : CdxS1RichPlusTerm P1),ha⟩))))
    · obtain ⟨q,_,hq⟩ := mem_iUnion₂.mp hs
      exact disjoint_left.mp (hbSlot q) hq hx
  let Q : Set M := range C.disc.framing ∪ cdxS1_richH2 P1 h ∪
    (⋃ j : Fin m, range (P1.cap7_pos h.1 (t j)).disc.disc.core) ∪
    (P1.slot_r3 h).closedCarrier
  have hH2cpt : IsCompact (cdxS1_richH2 P1 h) :=
    ((dec.h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn
      (T6.smooth.continuousOn.mono ((cdxUltra3A_rich_h2_sub_tower P1 h).trans
        (subset_union_left.trans T6.base_sub))))
  have hQ : IsCompact Q :=
    (((isCompact_range C.disc.framing.continuous).union hH2cpt).union
      (isCompact_iUnion fun j => isCompact_range (P1.cap7_pos h.1 (t j)).disc.disc.core.continuous)).union
      (P1.slot_r3 h).isCompact_closedCarrier
  obtain ⟨V,hV,hQV,hVc,_⟩ := routeB_exists_open_closure_subset hQ isOpen_univ (subset_univ _)
  let Ω₀ := Ω ∩ V
  let K_keep := Z ∩ closure V
  have hKcpt : IsCompact K_keep := hVc.of_isClosed_subset (hZ.inter isClosed_closure) inter_subset_right
  have hCfrV : range C.disc.framing ⊆ V := fun _ hx => hQV (Or.inl (Or.inl (Or.inl hx)))
  have hH2V : cdxS1_richH2 P1 h ⊆ V := fun _ hx => hQV (Or.inl (Or.inl (Or.inr hx)))
  have hGV (j : Fin m) : range (P1.cap7_pos h.1 (t j)).disc.disc.core ⊆ V :=
    fun _ hx => hQV (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hx⟩)))
  have hSlotV : (P1.slot_r3 h).closedCarrier ⊆ V := fun _ hx => hQV (Or.inr hx)
  have hKhit : K_keep ∩ cdxS1_richH2 P1 h ⊆
      {cdxS1_richGuardMap P1 h (cdxS1_richPosGuard P1 h)} := by
    intro x hx
    have hh := cdxS1_richKeep_h2_inter P1 h todo hnot ⟨hx.1.1,hx.2⟩
    rw [mem_singleton_iff] at hh ⊢
    exact hh.trans (cdxS1_richPosGuard_hit P1 h)
  have hbBase : Disjoint (range b.map) T6.baseCarrier :=
    disjoint_left.mpr fun _ hx hb => disjoint_left.mp hbProt hx
      (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨h.1,hb⟩))))
  have hbG (j : Fin m) : Disjoint (range b.map) (range (P1.cap7_pos h.1 (t j)).disc.disc.core) :=
    disjoint_left.mpr fun _ hx hb => disjoint_left.mp hbProt hx
      (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(⟨h.1,t j⟩ : CdxS1RichPlusTerm P1),hb⟩))))
  have hfin (j₁ j₂ : Fin m) :
      {p : ClosedD2 × ClosedD2 | (j₁,p.1) ≠ (j₂,p.2) ∧
        (P1.cap7_pos h.1 (t j₁)).disc.disc.core p.1 =
          (P1.cap7_pos h.1 (t j₂)).disc.disc.core p.2}.Finite := by
    refine (cdxUltra3A_richCap7_pair_finite P1 ⟨h.1,t j₁⟩ ⟨h.1,t j₂⟩).subset ?_
    intro p hp
    refine ⟨fun he => hp.1 (Prod.ext (ht_inj ?_) (Prod.mk.inj he).2),hp.2⟩
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (Prod.mk.inj he).1).2)
  obtain ⟨C',hC'Ω,hC'co,hC'gen,hC'bal,_,hC'G,hC'base,hC'K⟩ :=
    cdxS1_rich_clear_handle_with_slot P1 h hCol t ht_inj
      (fun j => by
        have he := eq_of_heq (Sigma.mk.inj (ht_handle j)).2
        exact congrArg (fun a : Σ a₁ : (P1.dec₁ h.1).r₁.Outlet,
          {a₂ : ((P1.dec₁ h.1).r₂ a₁).Outlet // (P1.dec₁ h.1).isPlus2 a₂ = true} =>
            (⟨a.1,a.2.1⟩ : Σ a₁ : (P1.dec₁ h.1).r₁.Outlet, ((P1.dec₁ h.1).r₂ a₁).Outlet)) he)
      hfin (fun j => cdxUltra3A_richCap7_open_own P1 ⟨h.1,t j⟩) C hgen
      (hCbase h.1) hbBase hbG
      hKcpt (hCZ.mono_right inter_subset_left) (hbZ.mono_right inter_subset_left)
      (fun j => (cdxS1_richKeep_cap_preimage_finite P1 h todo ⟨h.1,t j⟩ (ht_handle j)).subset
        fun _ hx => hx.1) hKhit
      (hΩ.inter hV) (fun j => subset_inter (hGΩ ⟨h.1,t j⟩ (ht_handle j)) (hGV j))
      (hΩ.inter hV) (subset_inter hH2Ω hH2V)
      (hΩ.inter hV) (subset_inter hCΩ (image_subset_range _ _ |>.trans hCfrV))
      Subset.rfl Subset.rfl
      (subset_inter ((P1.slot_r3 h).closedCarrier_sub_U.trans hWΩ) hSlotV)
      (hCS h (Finset.mem_insert_self _ _)).symm (hbSlot h)
      ((cdxS1_richKeep_slot_disj P1 h todo hnot).mono_right inter_subset_left)
  have hC'Z : Disjoint (range C'.disc.core) Z := by
    rw [disjoint_left]
    intro x hx hz
    exact disjoint_left.mp hC'K hx ⟨hz,subset_closure
      ((union_subset hCfrV inter_subset_right) (hC'co hx))⟩
  refine ⟨C',hC'Ω.trans inter_subset_left,hC'gen,hC'bal.trans hbal,?_,?_,?_,?_,?_⟩
  · intro l
    by_cases he : l = h.1
    · subst l; exact hC'base
    · exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hC'Z hx
        (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l,he⟩,hy⟩)))))
  · intro q
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hC'Z hx
      (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨q,hy⟩)))))
  · intro q
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hC'Z hx
      (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨q,hy⟩))))
  · intro a ha
    by_cases he : cdxUltra3A_termHandle P1 a = h
    · rcases a with ⟨l,u⟩
      have hl : l = h.1 := congrArg Sigma.fst he
      subst l
      let aj : A := ⟨u,he⟩
      have hte : t (e.symm aj) = u := congrArg Subtype.val (e.apply_symm_apply aj)
      have hclear := hC'G (e.symm aj)
      exact hte ▸ hclear
    · exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hC'Z hx
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨a,fun hi => by
          rcases Finset.mem_insert.mp hi with h1 | h1
          · exact he h1
          · exact ha h1⟩,hy⟩)))
  · intro q hq
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hC'Z hx
      (Or.inr (mem_iUnion₂.mpr ⟨q,hq,hy⟩))

/-- Exact rich P3, using concrete slots, not the old arbitrary-obstacle record. -/
theorem cdxS1_clearSrawRich_uncond : P1BStep3P181S3_S1_ClearSrawRich := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1
  exact cdxUltra3A_richClear_of_oneHandleClear P1 (cdxS1_rich_oneHandleClear P1 hCol)

theorem cdxS1_step1_of_two_rich_pieces
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_rich_pieces hP1 cdxS1_clearSrawRich_uncond hP2

theorem cdxS1_hP1B_v3_of_two_rich_pieces
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hP2 : P1BStep3P181S3_S1_Piece2Rich) : hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_rich_pieces hP1 cdxS1_clearSrawRich_uncond hP2

end Driver
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_rich_oneHandleClear
#print axioms Poincare4DModern.Core.cdxS1_clearSrawRich_uncond
#print axioms Poincare4DModern.Core.cdxS1_step1_of_two_rich_pieces
#print axioms Poincare4DModern.Core.cdxS1_hP1B_v3_of_two_rich_pieces
