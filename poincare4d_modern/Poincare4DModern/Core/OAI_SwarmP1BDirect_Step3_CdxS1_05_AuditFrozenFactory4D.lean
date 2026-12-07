import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_04_NormalTubeObstacle4D

/-!
# Literal Piece 1 factory audit

The frozen factory asks for a packet for every closed obstacle disjoint
from the exterior room and meeting the regular surface in a finite set.
The normal-tube obstacle satisfies even the stronger empty-intersection
condition yet forbids the requested transverse sphere.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section AuditFrozenFactory


variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}


omit [SecondCountableTopology M] in
private lemma cdxS1_patch_core_in_surface
    {orient : SmoothOrientation4D M} {K_obs V Z : Set M} {S : FramedSurface}
    {Φ : complexTwoSpace → M}
    (DS : P1BStep3SurfaceDualSpheres orient K_obs S Φ V Z 1)
    (u : ClosedD2) :
    DS.F_patch.core u ∈ Φ '' S.image := by
  rw [(DS.z_props u).2]
  have hz := (DS.z_props u).1
  have hzrem := S.sites.remainingPlane_iff.mp hz.2
  refine mem_image_of_mem Φ (mem_image_of_mem S.parametrization
    (S.sites.plane_mem_surface ⟨ball_subset_closedBall hz.1, ?_⟩))
  intro h
  rcases mem_iUnion₂.mp h with ⟨p, hp, z, hz1, hzeq⟩
  apply hzrem p hp
  rw [← hzeq, p.op_parametrize]
  exact closedDisk_mem.mpr ((mem_ball_zero_iff.mp hz1).le.trans (by norm_num))

omit [SecondCountableTopology M] in
private lemma cdxS1_core_smooth {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (F : CInfFramedDisc b) :
    ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F) :=
  F.contMDiff_extMap.comp
    (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff

set_option maxHeartbeats 1600000 in
/-- Literal closed-obstacle counterexample to the unrestricted surface-dual
factory. Its obstacle misses the exterior room and every regular point of
the surface. Nevertheless there is no packet even for one dual sphere. -/
theorem cdxS1_adversarial_closed_obstacle {k : OG.κ}
    (T : P1BDirectRerootedSixLevel D H5.U k) (S : FramedSurface)
    (hS : S.image ⊆ T.W) {U : Set M} (hU : IsOpen U)
    (hUdis : Disjoint (closure U) (T.Φ '' S.image)) :
    ∃ Z : Set M, IsClosed Z ∧ Disjoint Z U ∧
      Disjoint Z (T.Φ '' (S.parametrization '' S.sites.regularInterior)) ∧
      ¬ Nonempty (P1BStep3SurfaceDualSpheres P.orient OG.obstacleWExt S T.Φ
        (U ∪ T.Φ '' T.W) Z 1) := by
  obtain ⟨V, ν, hVo, _, hVreg, hνcont, hνzero, hνcd, hνsurj⟩ :=
    cdxS1_exists_normalTube_obstacle T S hS hU hUdis
  let Z := (U ∪ V)ᶜ
  refine ⟨Z, (hU.union hVo).isClosed_compl,
    Set.disjoint_left.mpr (fun _ hz hu => hz (Or.inl hu)),
    Set.disjoint_left.mpr (fun _ hz hr => hz (Or.inr (hVreg hr))), ?_⟩
  rintro ⟨DS⟩
  have hPerm : (U ∪ T.Φ '' T.W) \ Z ⊆ U ∪ V :=
    fun _ hy => not_not.mp hy.2
  let a := discCoreMap4D DS.F_patch
  let b := discCoreMap4D (DS.M0 0).disc
  let x := DS.x_end 0
  have hx : x ∈ OpenD2 := DS.x_end_open 0
  have hEq : a x = b 0 := (DS.M_hit_eq 0).symm
  have ha_cd := cdxS1_core_smooth DS.F_patch
  have hb_cd := cdxS1_core_smooth (DS.M0 0).disc
  have hS_a (u : Euc2) (hu : u ∈ OpenD2) : a u ∈ T.Φ '' S.image := by
    let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu⟩
    rw [show a u = DS.F_patch.core uC from discCoreMap4D_eq_core DS.F_patch uC]
    exact cdxS1_patch_core_in_surface DS uC
  have ha_Perm (u : Euc2) (hu : u ∈ OpenD2) : a u ∈ U ∪ V := by
    let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu⟩
    apply hPerm
    rw [show a u = DS.F_patch.core uC from discCoreMap4D_eq_core DS.F_patch uC]
    exact DS.F_range_sub (DS.F_patch.range_core_subset (mem_range_self _))
  have ha_V (u : Euc2) (hu : u ∈ OpenD2) : a u ∈ V := by
    rcases ha_Perm u hu with h | h
    · exact (Set.disjoint_left.mp hUdis (subset_closure h) (hS_a u hu)).elim
    · exact h
  have haxV := ha_V x hx
  have hb0V := hEq ▸ haxV
  have hνa : ν ∘ a =ᶠ[𝓝 x] (fun _ => 0) := by
    have he : ∀ᶠ u in 𝓝 x, u ∈ OpenD2 := isOpen_ball.mem_nhds hx
    exact he.mono fun u hu => (hνzero _ (ha_Perm u hu)).mpr (hS_a u hu)
  have hβV_o : IsOpen (b ⁻¹' V) := hVo.preimage hb_cd.continuous
  have hβV_cd : ContDiffOn ℝ ∞ (ν ∘ b) (b ⁻¹' V) :=
    contMDiffOn_iff_contDiffOn.mp (hνcd.comp hb_cd.contMDiffOn fun _ hu => hu)
  have hβ_sm : SmoothAt (ν ∘ b) 0 := SmoothAt.of_contDiffOn hβV_cd (hβV_o.mem_nhds hb0V)
  let e := chartAt Euc4 (a x)
  have hsrc : a x ∈ e.source := mem_chart_source Euc4 _
  have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (a x)) :=
    (contMDiffOn_chart_symm (x := a x)).contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc))
  have hνe_cd : ContDiffAt ℝ ∞ (ν ∘ e.symm) (e (a x)) := by
    have hn : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc2)) ∞ ν (e.symm (e (a x))) := by
      rw [e.left_inv hsrc]
      exact hνcd.contMDiffAt (hVo.mem_nhds haxV)
    exact contMDiffAt_iff_contDiffAt.mp (hn.comp _ he_cd)
  have ht : IsManifoldTransverseAt 4 a b x 0 :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp (DS.M_hit_transv 0)
  have hνreg := cdxS1_normal_transverse_regular ν hEq ha_cd.contMDiffAt hb_cd.contMDiffAt
    ht hνe_cd (hνsurj _ haxV (hS_a x hx)) hνa hβ_sm
  exact cdxS1_dualPacket_normal_obstruction DS ν (hνcont.mono hPerm)
    (fun y hy => hνzero y (hPerm hy)) hνreg

/-- Every positive handle individually contradicts the frozen Piece 1 V2
arbitrary-obstacle factory. No assumption about the replacement construction
is made here: only the fields already in Piece 1 V2 are used. -/
theorem cdxS1_piece1V2_no_positive_handle
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3Step1Piece1V2Data C1 S0 P0)
    (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet)
    (i₂ : {i₂ : ((P1.dec₁ k).r₂ i₁).Outlet // (P1.dec₁ k).isPlus2 i₂ = true}) : False := by
  let T := P1.T6₁ k
  let dec := P1.dec₁ k
  let S := (dec.r₃ i₁ i₂.1).surface
  have h1 : (dec.h₁ i₁).support ⊆ T.tower.support :=
    (congrArg Tower.support dec.eq₁).symm ▸ Tower.child_subset dec.h₁ i₁
  have h2 : (dec.h₂ i₁ i₂.1).support ⊆ T.tower.support :=
    (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂.1).trans h1
  have h3 : S.image ⊆ T.tower.support :=
    ((dec.r₃ i₁ i₂.1).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂.1) ▸ Tower.stage (dec.h₃ i₁ i₂.1))).trans h2
  have hS_W : S.image ⊆ T.W := h3.trans (subset_union_left.trans T.base_sub)
  have hS_base : T.Φ '' S.image ⊆ T.baseCarrier :=
    (image_mono (h3.trans subset_union_left)).trans subset_union_left
  let U := P1.U_A2 k i₁ i₂
  have hUdis : Disjoint (closure U) (T.Φ '' S.image) := by
    rw [Set.disjoint_left]
    intro y hy hS
    exact (P1.hUA2_cl_sub k i₁ i₂ hy).2 (hS_base hS)
  obtain ⟨Z, hZcl, hZU, hZreg, hNoDS⟩ :=
    cdxS1_adversarial_closed_obstacle T S hS_W (P1.hUA2_open k i₁ i₂) hUdis
  have hFin : (Z ∩ T.Φ '' (S.parametrization '' S.sites.regularInterior)).Finite :=
    (Set.disjoint_iff_inter_eq_empty.mp hZreg).symm ▸ finite_empty
  exact hNoDS (P1.hDS_r3 k i₁ i₂ Z hZcl hZU hFin 1)

/-- The frozen Piece 1 V2 data can exist only on an empty outer index type:
positive-genus stages provide a positive handle at every tower index. -/
theorem cdxS1_piece1V2_index_isEmpty
    {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3Step1Piece1V2Data C1 S0 P0) : IsEmpty OG.κ := by
  refine ⟨fun k => ?_⟩
  obtain ⟨a⟩ := (P1.dec₁ k).ne₁
  let i₁ : (P1.dec₁ k).r₁.Outlet := ⟨(a, TorusFactor.first), Or.inl rfl⟩
  obtain ⟨b⟩ := (P1.dec₁ k).ne₂ i₁
  let i₂ : ((P1.dec₁ k).r₂ i₁).Outlet := ⟨(b, TorusFactor.first), Or.inl rfl⟩
  exact cdxS1_piece1V2_no_positive_handle P1 k i₁ ⟨i₂, rfl⟩

/-- Sharp pointwise characterization: the frozen output is inhabitable
exactly in the vacuous outer-index case. -/
theorem cdxS1_piece1V2_data_iff_isEmpty
    (P0 : P1BStep3Prop181Step0Data C1 S0) :
    Nonempty (P1BStep3Step1Piece1V2Data C1 S0 P0) ↔ IsEmpty OG.κ := by
  constructor
  · rintro ⟨P1⟩
    exact cdxS1_piece1V2_index_isEmpty P1
  · intro hκ
    refine ⟨{
      T6₁ := ?_
      dec₁ := ?_
      hL_img_sub := ?_
      hΦ_eqOn_r1r2 := ?_
      hSR_in_W := ?_
      hCol_eq := ?_
      hr1_eq := ?_
      hr2_eq := ?_
      h1_sub := ?_
      hbase_sub := ?_
      hminus_term_sub := ?_
      hPlus_h2_img_eq := ?_
      ePlusTerm := ?_
      cap7_pos := ?_
      hcap7_pos_core := ?_
      hcap7_pos_fr := ?_
      U_A1 := ?_
      U_A2 := ?_
      hUA1_open := ?_
      hUA2_open := ?_
      hUA1_cpt := ?_
      hUA2_cpt := ?_
      hUA1_cl_sub := ?_
      hUA2_cl_sub := ?_
      hUA1_cl_disj_UA2_cl := ?_
      hUA1_cl_pw := ?_
      hUA2_cl_pw := ?_
      b_pos3 := ?_
      F_pos3 := ?_
      D_pos3 := ?_
      hFpos3_sub := ?_
      hDpos3_sub := ?_
      hDS_r3 := ?_ }⟩
    all_goals intro k; exact (hκ.false k).elim


/-- A nonempty admissible Step-0 instance refutes the literal universal
Piece 1 proposition. This does not assert nonemptiness of every input. -/
theorem cdxS1_piece1V2_refuted_on_nonempty_instance
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) :
    ¬ P1BStep3Step1Piece1V2_MinusR6AndDuals := by
  intro h
  obtain ⟨P1⟩ := h ε P OG D H5 C1 hCol S0 P0
  exact (cdxS1_piece1V2_index_isEmpty P1).false k

end AuditFrozenFactory
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_adversarial_closed_obstacle
#print axioms Poincare4DModern.Core.cdxS1_piece1V2_no_positive_handle
#print axioms Poincare4DModern.Core.cdxS1_piece1V2_index_isEmpty

#print axioms Poincare4DModern.Core.cdxS1_piece1V2_refuted_on_nonempty_instance

#print axioms Poincare4DModern.Core.cdxS1_piece1V2_data_iff_isEmpty
