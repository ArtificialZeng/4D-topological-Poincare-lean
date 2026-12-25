import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_10_SlotSubroom4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Per-handle rich clearance from the actual live slot

This wires the compiled guard-ball cap clearing engine to the concrete rich
data, rather than invoking the refuted old factory. The guard ball and
precompact slot subroom are constructed from the actual input.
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

open private ft02c2_rem34_sub_chart ft02c2_rem2_sub_rem34 ft02c2_isOpen_rem2 from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C2_SurfaceClear4D

section RichHandle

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

variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
variable (h : P181S3PlusHdl P1.T6₁ P1.dec₁)

def cdxS1_richGuardMap (z : ℂ) : M :=
  (P1.T6₁ h.1).Φ (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization
    (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion z))

/-- A positive-radius planar guard ball around the reserved height-three
dual's hit, avoiding the live height-two slot in full. -/
theorem cdxS1_richGuardBall_exists :
    ∃ ρ : ℝ, 0 < ρ ∧
      closedBall (cdxS1_richPosGuard P1 h) ρ ⊆
        ball (0 : ℂ) 1 ∩ ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.remainingPlane (closedDisk 2) ∧
      IsCompact (cdxS1_richGuardMap P1 h '' closedBall (cdxS1_richPosGuard P1 h) ρ) ∧
      Disjoint (P1.slot_r3 h).closedCarrier
        (cdxS1_richGuardMap P1 h '' closedBall (cdxS1_richPosGuard P1 h) ρ) := by
  let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
  let T6 := P1.T6₁ h.1
  let V : Set ℂ := ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2)
  let f := cdxS1_richGuardMap P1 h
  have hV : IsOpen V := isOpen_ball.inter (ft02c2_isOpen_rem2 S.sites)
  have hsrc : V ⊆ S.sites.planeChartSource := fun _ hz =>
    ft02c2_rem34_sub_chart S.sites (ft02c2_rem2_sub_rem34 S.sites hz.2)
  have hsurf : MapsTo S.sites.planeInclusion V S.sites.surface := fun _ hz =>
    (S.sites.planeInclusion_mem_surface_iff (hsrc hz)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
  have hcont : ContinuousOn f V :=
    T6.smooth.continuousOn.comp (S.continuousOn_parametrization.comp
      (S.sites.diffeoOn_planeInclusion.cont.mono hsrc) hsurf)
      (fun z hz => (P1.env_r3 h).hr₃_W ⟨_,hsurf hz,rfl⟩)
  let O := V ∩ f ⁻¹' (P1.slot_r3 h).closedCarrierᶜ
  have hO : IsOpen O := hcont.isOpen_inter_preimage hV
    (P1.slot_r3 h).isCompact_closedCarrier.isClosed.isOpen_compl
  have hz : cdxS1_richPosGuard P1 h ∈ O := by
    refine ⟨cdxS1_richPosGuard_mem P1 h,?_⟩
    change f (cdxS1_richPosGuard P1 h) ∉ (P1.slot_r3 h).closedCarrier
    rw [show f (cdxS1_richPosGuard P1 h) =
      (P1.D_pos3 h).disc.core ⟨0,mem_closedBall_self zero_le_one⟩ from
        (cdxS1_richPosGuard_hit P1 h).symm]
    exact fun hx => disjoint_left.mp (P1.hSlot_disj_Dpos3 h) hx (mem_range_self _)
  obtain ⟨ρ,hρ,hρO⟩ := Metric.isOpen_iff.mp hO _ hz
  have hhalf : closedBall (cdxS1_richPosGuard P1 h) (ρ/2) ⊆ O :=
    (closedBall_subset_ball (by linarith)).trans hρO
  refine ⟨ρ/2,half_pos hρ,hhalf.trans inter_subset_left,
    (isCompact_closedBall _ _).image_of_continuousOn (hcont.mono (hhalf.trans inter_subset_left)),?_⟩
  rw [disjoint_left]
  rintro _ hx ⟨z,hz,rfl⟩
  exact (hhalf hz).2 hx

/-- Actual rich per-handle kernel. The kept compact set may meet the
handle only at the known planar guard point. The live slot supplies a
nonvacuous restricted-obstacle factory inside its own open subroom. -/
theorem cdxS1_rich_clear_handle_with_slot
    (hCol : P1BStep3CollarAndLShrunk C1)
    {m : ℕ}
    (t : Fin m → {t : (P1.T6₁ h.1).tower.Terminal // (P1.dec₁ h.1).isPlusTerminal t = true})
    (ht_inj : Injective fun j => (t j).1)
    (ht_handle : ∀ j : Fin m,
      (⟨((P1.dec₁ h.1).terminalToSigma (t j).1).1.1,
        ((P1.dec₁ h.1).terminalToSigma (t j).1).1.2.1⟩ :
        Σ a₁ : (P1.dec₁ h.1).r₁.Outlet, ((P1.dec₁ h.1).r₂ a₁).Outlet) =
        ⟨h.2.1,h.2.2.1⟩)
    (hG_fin : ∀ j₁ j₂ : Fin m,
      {p : ClosedD2 × ClosedD2 | (j₁,p.1) ≠ (j₂,p.2) ∧
        (P1.cap7_pos h.1 (t j₁)).disc.disc.core p.1 =
          (P1.cap7_pos h.1 (t j₂)).disc.disc.core p.2}.Finite)
    (hG_open : ∀ j : Fin m, ∀ u : Euc2, ‖u‖ < 1 →
      (P1.cap7_pos h.1 (t j)).disc.disc.extMap (euc2ProdToEuc4 (u,0)) ∉
        (P1.T6₁ h.1).baseCarrier)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hCbase : Disjoint (range C.disc.core) (P1.T6₁ h.1).baseCarrier)
    (hbbase : Disjoint (range b.map) (P1.T6₁ h.1).baseCarrier)
    (hbG : ∀ j : Fin m, Disjoint (range b.map) (range (P1.cap7_pos h.1 (t j)).disc.disc.core))
    {K_keep Ω_sub Ω_W Ω_all : Set M}
    (hKcpt : IsCompact K_keep)
    (hCK : Disjoint (range C.disc.core) K_keep)
    (hbK : Disjoint (range b.map) K_keep)
    (hKGfin : ∀ j : Fin m, {u : ClosedD2 | (P1.cap7_pos h.1 (t j)).disc.disc.core u ∈ K_keep}.Finite)
    (hKhit : K_keep ∩ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆
      {cdxS1_richGuardMap P1 h (cdxS1_richPosGuard P1 h)})
    (hΩsub : IsOpen Ω_sub)
    (hGΩ : ∀ j : Fin m, range (P1.cap7_pos h.1 (t j)).disc.disc.core ⊆ Ω_sub)
    (hΩW : IsOpen Ω_W)
    (hH2Ω : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ Ω_W)
    (hΩall : IsOpen Ω_all)
    (hCΩ : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all)
    (hsub_all : Ω_sub ⊆ Ω_all) (hW_all : Ω_W ⊆ Ω_all)
    (hslot_all : (P1.slot_r3 h).closedCarrier ⊆ Ω_all)
    (hslot_C : Disjoint (P1.slot_r3 h).closedCarrier (range C.disc.core))
    (hslot_b : Disjoint (P1.slot_r3 h).closedCarrier (range b.map))
    (hslot_K : Disjoint (P1.slot_r3 h).closedCarrier K_keep) :
    ∃ C' : SmoothCap4D b,
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_all ∧
      range C'.disc.core ⊆ range C.disc.framing ∪ Ω_all ∧
      P1BStep2GenericCap P.orient C' ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ j : Fin m, Disjoint (range C'.disc.core) (range (P1.cap7_pos h.1 (t j)).disc.disc.core)) ∧
      Disjoint (range C'.disc.core) (P1.T6₁ h.1).baseCarrier ∧
      Disjoint (range C'.disc.core) K_keep := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  obtain ⟨ρ,hρ,hB,hBcpt,hSlotB⟩ := cdxS1_richGuardBall_exists P1 h
  let z := cdxS1_richPosGuard P1 h
  let Bg := cdxS1_richGuardMap P1 h '' closedBall z ρ
  let Gc : Set M := ⋃ j : Fin m, range (P1.cap7_pos h.1 (t j)).disc.disc.core
  let Z : Set M := K_keep ∪ range C.disc.core ∪ range b.map ∪ Gc ∪ Bg
  have hZ : IsClosed Z :=
    ((((hKcpt.union (isCompact_range C.disc.core.continuous)).union
      (isCompact_range b.isEmbedding.continuous)).union
      (isCompact_iUnion fun j => isCompact_range (P1.cap7_pos h.1 (t j)).disc.disc.core.continuous)).union hBcpt).isClosed
  have hSlotGc : Disjoint (P1.slot_r3 h).closedCarrier Gc :=
    disjoint_iUnion_right.mpr fun j =>
      (P1.hWh_disj_cap7 h h.1 (t j)).mono_left (P1.slot_r3 h).closedCarrier_sub_U
  have hSlotZ : Disjoint (P1.slot_r3 h).closedCarrier Z :=
    ((((hslot_K.union_right hslot_C).union_right hslot_b).union_right hSlotGc).union_right hSlotB)
  obtain ⟨U,hU,hSU,_,hUsub,hUZ,hUB⟩ :=
    cdxS1_rich_slot_subroom P1 h hCol hZ hΩall hSlotZ hslot_all
  have hUall : U ⊆ Ω_all := subset_closure.trans (hUsub.trans inter_subset_right)
  have hUobs : Disjoint U OG.obstacleWExt := disjoint_left.mpr fun _ hx =>
    H5.U_sub_ext h.1 (P1.hWh_sub_H5U h (hUsub (subset_closure hx)).1)
  have hBg_eq : Bg = (P1.T6₁ h.1).Φ ''
      (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
        (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' closedBall z ρ)) := by
    simp only [Bg,image_image]
    rfl
  have hKdiff : Disjoint K_keep
      ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support \
        (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
          (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' ball z ρ))) := by
    rw [disjoint_left]
    intro x hx hk
    have heq := hKhit ⟨hx,hk.1⟩
    rw [mem_singleton_iff] at heq
    exact hk.2 (heq.symm ▸ ⟨_,⟨_,⟨z,mem_ball_self hρ,rfl⟩,rfl⟩,rfl⟩)
  have hUbg : Disjoint U
      ((P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
        (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' closedBall z ρ))) := by
    rw [← hBg_eq]
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hUZ (subset_closure hx) (Or.inr hy)
  have hUG : ∀ j : Fin m, Disjoint (closure U) (range (P1.cap7_pos h.1 (t j)).disc.disc.core) :=
    fun j => disjoint_left.mpr fun _ hx hy => disjoint_left.mp hUZ hx
      (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hy⟩)))
  have hUC : Disjoint (closure U) (range C.disc.core) :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp hUZ hx (Or.inl (Or.inl (Or.inl (Or.inr hy))))
  have hUb : Disjoint (closure U) (range b.map) :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp hUZ hx (Or.inl (Or.inl (Or.inr hy)))
  have hUK : Disjoint U K_keep :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp hUZ (subset_closure hx) (Or.inl (Or.inl (Or.inl (Or.inl hy))))
  obtain ⟨C',hC',hco,hgen,hbal,hgerm,hG,hbase,hK⟩ :=
    p1bStep3_fillTwist_clear_cap_off_handle_cap7Pos_guardBall
      (P1.T6₁ h.1) (P1.dec₁ h.1) (cdxS1_rich_grafted_col P1 hCol h.1)
      h.2.1 h.2.2.1 (fun j => (t j).1) ht_inj ht_handle
      (fun j => P1.cap7_pos h.1 (t j)) hG_fin hG_open C hGen hCbase hbbase hbG
      hρ hB hKcpt hCK hbK hKGfin hKdiff hΩsub hGΩ hΩW hH2Ω hU hUB hUbg
      hUG hUC hUb hUK hΩall hCΩ hsub_all hW_all hUall
      (fun Z' hZ' hDisj N =>
        cdxS1_slot_split_in_subroom (P1.slot_r3 h) hU hUobs hSU hZ' hDisj.symm N)
  exact ⟨C',hC',hco.trans (union_subset (union_subset (union_subset subset_union_left
    (hsub_all.trans subset_union_right)) (hW_all.trans subset_union_right))
    (hUall.trans subset_union_right)),hgen,hbal,hgerm,hG,hbase,hK⟩

end RichHandle

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_richGuardBall_exists
#print axioms Poincare4DModern.Core.cdxS1_rich_clear_handle_with_slot
