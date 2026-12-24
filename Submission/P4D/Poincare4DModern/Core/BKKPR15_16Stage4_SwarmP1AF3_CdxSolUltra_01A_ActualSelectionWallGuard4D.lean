import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_01_ActualCrossingToRealWallPatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05B_Stage2GAGBAnchorCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_GenericCapsAndVoronoi4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1E_DomainLocalizedPushoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02D_ActualSelectedCrossingCharts4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_02_OpenBaseClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Actual selected crossing guards for the full-width B wall

The generic core family already avoids the entire original B wall at
every interior base point. A smooth normal thinning confined to an
inner radial region gives genuine full normal-disc guards around all
selected and retained preimages, maintaining all original core maps,
including the original transverse hits and all control envelopes.

Consequently the wall contact in a genuine signed-wall patch must be
introduced by a new operation. A clean ambient transport supported
away from this wall cannot effect that contact.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1000000

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CompactInteriorThinning

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Genuine regular normal thinning on any prescribed compact radial
interior. All original core values remain unchanged and the exact
outer collar is fixed. -/
theorem cdxSolUltra_compactInterior_fullFiber_clear
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {Z : Set M} (hZ : IsClosed Z)
    {R : ℝ} (hR : 0 < R) (hR₁ : R < 1)
    (hCore : ∀ u : ClosedD2, ‖u.1‖ ≤ R → C.disc.core u ∉ Z) :
    ∃ D : SmoothCap4D b,
      (∀ u : ClosedD2, D.disc.core u = C.disc.core u) ∧
      range D.disc.framing ⊆ range C.disc.framing ∧
      (∀ p : StandardHandle, (1 + R) / 2 ≤ ‖p.1.1‖ →
        D.disc.framing p = C.disc.framing p) ∧
      (∀ (u : ClosedD2) (v : ClosedD2), ‖u.1‖ ≤ R →
        D.disc.extMap (euc2ProdToEuc4 (u.1, v.1)) ∉ Z) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let U : Set ClosedD2 := {u | ‖u.1‖ ≤ R}
  have hU : IsCompact U := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  obtain ⟨ρ, hρ, hρ₁, hρGuard⟩ :=
    swarmW13_disc_tube_avoid_closed_on_closedD2 C.disc hU hZ hCore
  let D := C.thinNormal hρ hρ₁ hR hR₁
  refine ⟨D, C.thinNormal_core_eq hρ hρ₁ hR hR₁,
    C.thinNormal_range_subset hρ hρ₁ hR hR₁, ?_, ?_⟩
  · intro p hp
    rw [← D.disc.extMap_eq, ← C.disc.extMap_eq]
    change C.disc.extMap (thinNormalMap4D ρ R (handleToEuc4 p)) = _
    rw [thinNormalMap4D_eq_id_of_ge hR₁
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp)]
  · intro u v hu
    let p : StandardHandle := (u,v)
    have hv : ‖ρ • v.1‖ ≤ ρ := by
      rw [norm_smul,Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp v.2)
    let q : StandardHandle := (u,⟨ρ • v.1,mem_closedBall_zero_iff.mpr (hv.trans hρ₁)⟩)
    have he : D.disc.extMap (euc2ProdToEuc4 (u.1,v.1)) = C.disc.framing q := by
      change D.disc.extMap (handleToEuc4 p) = C.disc.framing q
      rw [D.disc.extMap_eq p, C.thinNormal_framing_of_le hρ hρ₁ hR hR₁ p hu,
        ← C.disc.extMap_eq q]
      simp [scaleV4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,p,q]
    rw [he]
    exact disjoint_left.mp hρGuard ⟨q,⟨hu,hv⟩,rfl⟩

end CompactInteriorThinning

section ActualCrossingGuards

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily
    (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- The initial generic open-core obstacle includes the full literal
B wall, with no thinning of the obstacle. -/
theorem cdxSolUltra_fullBWall_subset_generic_openObstacle :
    v6StepDKbB Qv ⊆ s2bZopen Qv S1 := by
  intro y hy
  obtain ⟨m,hm⟩ := mem_iUnion.mp hy
  exact Or.inl (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨m,Or.inr hm⟩))))

/-- Both selected and retained preimages lie in this unrestricted
open-core clearance region. -/
theorem cdxSolUltra_actual_generic_openCore_clear_fullB
    (x : I) (u : ClosedD2) (hu : ‖u.1‖ < 1) :
    (G.C x).disc.core u ∉ v6StepDKbB Qv :=
  fun hw => G.open_disj x u (mem_ball_zero_iff.mpr hu)
    (cdxSolUltra_fullBWall_subset_generic_openObstacle hw)

/-- Choose one genuine smooth normal thinning for every branch. A
single positive width per branch simultaneously guards all selected
and retained preimages, irrespective of the number of branches. The
entire original core family and hence the selected crossing equalities
are retained, and the original range envelopes and local finiteness
are preserved. No new crossing or wall contact is created here. -/
theorem cdxSolUltra_actualSelection_fullFiber_guards
    (Sel : Extra05EPunctureSelection G) (R : I → ℝ)
    (hR : ∀ x, G.r_col x ≤ R x) (hR₁ : ∀ x, R x < 1) :
    ∃ D : ∀ x : I, SmoothCap4D (s2bParBdry x),
      (∀ x u, (D x).disc.core u = (G.C x).disc.core u) ∧
      (∀ x, range (D x).disc.framing ⊆ range (G.C x).disc.framing) ∧
      LocallyFinite (fun x => range (D x).disc.framing) ∧
      (∀ x p, (1 + R x) / 2 ≤ ‖(p.1 : Euc2)‖ →
        (D x).disc.framing p = (G.C x).disc.framing p) ∧
      (∀ x (u v : ClosedD2), ‖u.1‖ ≤ R x →
        (D x).disc.extMap (euc2ProdToEuc4 (u.1,v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ p : S2BPuncIdx Sel, (D p.1).disc.core p.2.1 =
        (D (Sel.partner p.1 p.2).1).disc.core (Sel.partner p.1 p.2).2) ∧
      (∀ p : S2BPuncIdx Sel, ∀ v : ClosedD2,
        (D p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1,v.1)) ∉ v6StepDKbB Qv ∧
        (D (Sel.partner p.1 p.2).1).disc.extMap
          (euc2ProdToEuc4 ((Sel.partner p.1 p.2).2.1,v.1)) ∉ v6StepDKbB Qv) := by
  classical
  have hT (x : I) := cdxSolUltra_compactInterior_fullFiber_clear (G.C x)
    (bdyV2_v6StepDKbB_isClosed Qv)
    ((by norm_num : (0:ℝ) < 1/2).trans_le ((G.hr_col x).1.trans (hR x))) (hR₁ x)
    (fun u hu => cdxSolUltra_actual_generic_openCore_clear_fullB (G := G) x u (hu.trans_lt (hR₁ x)))
  choose D hCore hSub hCollar hGuard using hT
  refine ⟨D,hCore,hSub,G.lf.subset hSub,hCollar,hGuard,?_,?_⟩
  · intro p
    rw [hCore,hCore]
    exact Sel.partner_hit p.1 p.2
  · intro p v
    exact ⟨hGuard p.1 p.2.1 v
      ((Sel.P_lt_rcol p.1 p.2.1 p.2.2).le.trans (hR p.1)),
      hGuard (Sel.partner p.1 p.2).1 (Sel.partner p.1 p.2).2 v
        ((Sel.partner_lt_rcol p.1 p.2).le.trans (hR (Sel.partner p.1 p.2).1))⟩

/-- Using the compiled generic open-base threshold theorem under the
actual Stage-1 controls, thin every given generic cap so that the
ENTIRE open base is clear across the full closed normal disc. Unlike
the compact-interior statement, this includes radii arbitrarily close
to the attaching boundary on B-partner branches. The boundaries
and every crossing center are unchanged. This is the full
outside-support clearance in a source-local surgery *before* surgery;
the new transition regions are a separate issue. -/
theorem cdxSolUltra_actualGeneric_allOpenFullFiber_clear
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3 ε Z S1) :
    ∃ D : ∀ x : I, SmoothCap4D (s2bParBdry x),
      (∀ x u, (D x).disc.core u = (G.C x).disc.core u) ∧
      (∀ x, range (D x).disc.framing ⊆ range (G.C x).disc.framing) ∧
      LocallyFinite (fun x => range (D x).disc.framing) ∧
      (∀ x, ∃ R : ℝ, R < 1 ∧ ∀ p : StandardHandle, R ≤ ‖p.1.1‖ →
        (D x).disc.framing p = (G.C x).disc.framing p) ∧
      (∀ x (u v : ClosedD2), ‖u.1‖ < 1 →
        (D x).disc.extMap (euc2ProdToEuc4 (u.1,v.1)) ∉ v6StepDKbB Qv) := by
  classical
  have hT := cdxUltra25_generic_open_base_thresholds Qv hLift hCorner_pw oc S1
    hClear.1 hClear.2.1 sep G
  choose R ρ hR hR₁ hρ hρ₁ hth using hT
  have hR₀ (x : I) : 0 < R x := (by norm_num : (0:ℝ) < 1 / 2).trans_le (hR x)
  let D (x : I) := (G.C x).thinNormal (hρ x) (hρ₁ x) (hR₀ x) (hR₁ x)
  have hSub (x : I) : range (D x).disc.framing ⊆ range (G.C x).disc.framing :=
    (G.C x).thinNormal_range_subset (hρ x) (hρ₁ x) (hR₀ x) (hR₁ x)
  refine ⟨D,fun x => (G.C x).thinNormal_core_eq (hρ x) (hρ₁ x) (hR₀ x) (hR₁ x),
    hSub,G.lf.subset hSub,?_,?_⟩
  · intro x
    refine ⟨(1 + R x) / 2, by linarith [hR₁ x],?_⟩
    intro p hp
    rw [← (D x).disc.extMap_eq, ← (G.C x).disc.extMap_eq]
    change (G.C x).disc.extMap (thinNormalMap4D (ρ x) (R x) (handleToEuc4 p)) = _
    rw [thinNormalMap4D_eq_id_of_ge (hR₁ x)
      (by simpa [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] using hp)]
  · intro x u v hu hbad
    let p : StandardHandle := (u,v)
    have hdis := hth x (hρ x) (hρ₁ x) (hR₀ x) (hR₁ x) le_rfl le_rfl
    exact disjoint_left.mp hdis
      ⟨p,mem_ball_zero_iff.mpr hu,((D x).disc.extMap_eq p).symm⟩ (Or.inl hbad)

/-- Simultaneous actual crossing rooms for the fixed generic family,
avoiding all original generic open-core obstacles, and the core obstacles
of both participating branches. The only original core preimages in a room
are in its two prescribed source balls (including the self-hit case).

These are initial crossing neighborhoods, not the longer surgery corridors:
in particular they are disjoint from the literal full B wall. -/
theorem cdxSolUltra_actualSelection_disjointCleanRooms
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (a d : S2BPuncIdx Sel → ℝ) (ha : ∀ p, 0 < a p) (hd : ∀ p, 0 < d p) :
    ∃ U : S2BPuncIdx Sel → Set M,
      (∀ p, IsOpen (U p)) ∧
      (∀ p, (G.C p.1).disc.core p.2.1 ∈ U p) ∧
      (∀ p, Disjoint (U p) (s2bZopen Qv S1 ∪ s2bZcore sep p.1 ∪
        s2bZcore sep (Sel.partner p.1 p.2).1)) ∧
      (∀ p, Disjoint (U p) (v6StepDKbB Qv)) ∧
      Pairwise (Disjoint on U) ∧
      ∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ U p →
        (i = p.1 ∧ q.1 ∈ Metric.ball p.2.1.1 (a p)) ∨
        (i = (Sel.partner p.1 p.2).1 ∧ q.1 ∈ Metric.ball (Sel.partner p.1 p.2).2.1 (d p)) := by
  let Z (p : S2BPuncIdx Sel) :=
    s2bZopen Qv S1 ∪ s2bZcore sep p.1 ∪ s2bZcore sep (Sel.partner p.1 p.2).1
  have hO : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hC (i : I) : IsClosed (s2bZcore sep i) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 i.1).union
      (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hZ (p : S2BPuncIdx Sel) : IsClosed (Z p) :=
    (hO.union (hC p.1)).union (hC (Sel.partner p.1 p.2).1)
  have hmem (p : S2BPuncIdx Sel) : (G.C p.1).disc.core p.2.1 ∈ (Z p)ᶜ := by
    intro hbad
    rcases hbad with ((hO' | hC₁) | hC₂)
    · exact G.open_disj p.1 p.2.1
        (mem_ball_zero_iff.mpr
          ((Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2)) hO'
    · exact disjoint_left.mp (G.core_disj p.1) ⟨p.2.1,rfl⟩ hC₁
    · rw [Sel.partner_hit p.1 p.2] at hC₂
      exact disjoint_left.mp (G.core_disj (Sel.partner p.1 p.2).1)
        ⟨(Sel.partner p.1 p.2).2,rfl⟩ hC₂
  obtain ⟨U,hU,hu,hsub,hpair,hsheets⟩ :=
    cdxAstraV3B_disjoint_selected_crossing_rooms Sel a d ha hd
      (fun p => (Z p)ᶜ) (fun p => (hZ p).isOpen_compl) hmem
  have hDisj (p : S2BPuncIdx Sel) : Disjoint (U p) (Z p) :=
    disjoint_left.mpr fun _ hu hz => (hsub p hu) hz
  refine ⟨U,hU,hu,hDisj,?_,hpair,hsheets⟩
  exact fun p => (hDisj p).mono_right
    (cdxSolUltra_fullBWall_subset_generic_openObstacle.trans
      (subset_union_left.trans subset_union_left))

/-- Instantiate the newly compiled simultaneous clean-chart theorem in the
actual full obstacle complements. This supplies a controlled local
transverse chart at every selected double point, retaining both original
parameter neighborhoods and all original sheets, with pairwise disjoint,
locally finite image balls. In this initial chart the literal full B wall
is absent; the subsequent surgery must extend beyond the chart if it
creates wall contact. -/
theorem cdxSolUltra_actualSelection_controlledCleanCharts
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (δ : ControlRadius) (a d : S2BPuncIdx Sel → ℝ)
    (ha : ∀ p, 0 < a p) (hd : ∀ p, 0 < d p) :
    let A := fun p : S2BPuncIdx Sel =>
      discCoreMap4D (G.C p.1).disc '' (ball p.2.1.1 (a p) ∩ OpenD2)
    let B := fun p : S2BPuncIdx Sel =>
      discCoreMap4D (G.C (Sel.partner p.1 p.2).1).disc ''
        (ball (Sel.partner p.1 p.2).2.1 (d p) ∩ OpenD2)
    ∃ (U : S2BPuncIdx Sel → Set M)
      (T : ∀ p : S2BPuncIdx Sel, SmoothTransverseChart r δ (U p)ᶜ (A p) (B p)
        ((G.C p.1).disc.core p.2.1)),
      (∀ p, Disjoint (T p).chart.imgBall (s2bZopen Qv S1 ∪
        s2bZcore sep p.1 ∪ s2bZcore sep (Sel.partner p.1 p.2).1)) ∧
      (∀ p, Disjoint (T p).chart.imgBall (v6StepDKbB Qv)) ∧
      LocallyFinite (fun p => (T p).chart.imgBall) ∧
      Pairwise (fun p q => Disjoint (T p).chart.imgBall (T q).chart.imgBall) ∧
      (∀ p i (q : ClosedD2), (G.C i).disc.core q ∈ (T p).chart.imgBall →
        (i = p.1 ∧ q.1 ∈ ball p.2.1.1 (a p)) ∨
        (i = (Sel.partner p.1 p.2).1 ∧ q.1 ∈ ball (Sel.partner p.1 p.2).2.1 (d p))) ∧
      ∀ p z, z ∈ closedBall (0 : Euc4) 4 →
        ((T p).chart.scaledEmbed z ∈ (⋃ i, range (G.C i).disc.core) ↔ z ∈ PlaneA ∪ PlaneB) ∧
        (z ∈ PlaneA → (T p).chart.scaledEmbed z ∈ A p) ∧
        (z ∈ PlaneB → (T p).chart.scaledEmbed z ∈ B p) := by
  intro A B
  obtain ⟨U,hU,hu,hDisj,hWall,_,_⟩ :=
    cdxSolUltra_actualSelection_disjointCleanRooms Sel hFull a d ha hd
  obtain ⟨T,hLF,hPair,hSheet,hPlane⟩ :=
    cdxAstraV3B_simultaneous_selected_clean_charts Sel P.continuous_r δ a d ha hd U hU hu
  have hSub (p : S2BPuncIdx Sel) : (T p).chart.imgBall ⊆ U p := by
    intro z hz
    by_contra h
    exact disjoint_left.mp ((T p).chart.disjoint_K) hz h
  exact ⟨U,T,fun p => (hDisj p).mono_left (hSub p),
    fun p => (hWall p).mono_left (hSub p),hLF,hPair,hSheet,hPlane⟩

/-- A diffeomorphism which fixes the original wall pointwise preserves
its complement. In particular a clean-room push cannot introduce a
wall contact at an actual selected crossing. -/
theorem cdxSolUltra_cleanPush_selectedCore_avoids_fullB
    (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
    (Φ : SmoothDiffeo4D M) (S : Set M)
    (hClean : Disjoint S (v6StepDKbB Qv))
    (hFix : ∀ z, z ∉ S → Φ z = z) :
    Φ ((G.C p.1).disc.core p.2.1) ∉ v6StepDKbB Qv := by
  have h := cdxSolUltra_actual_generic_openCore_clear_fullB (G := G) p.1 p.2.1
    ((Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col p.1).2)
  intro hw
  have hfix := hFix _ (disjoint_right.mp hClean hw)
  have heq := Φ.injective hfix
  rw [heq] at hw
  exact h hw

/-- The modeled central wall footprint of an exact genuine real-chart
patch cannot be obtained by an ambient transport of the selected
point whose support remains disjoint from the full B wall. This holds
for all actual A/B and distinct/self partner cases. -/
theorem cdxSolUltra_no_centralRealWallPatch_by_cleanPush
    (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (Φ : SmoothDiffeo4D M) (S : Set M)
    (hClean : Disjoint S (v6StepDKbB Qv))
    (hFix : ∀ z, z ∉ S → Φ z = z)
    (l : Qv.Q.S.κ) {θ θ₀ e : ℝ}
    (hθ : |θ| ≤ 3/4) (he : |e| ≤ 1/4) :
    Φ ((G.C p.1).disc.core p.2.1) ≠
      swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1,0,0,0]) := by
  intro hEq
  have hNot := cdxSolUltra_cleanPush_selectedCore_avoids_fullB Sel p Φ S hClean hFix
  apply hNot
  rw [hEq]
  let z0 : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  change swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![1,0,z0.1 0,z0.1 1]) ∈ v6StepDKbB Qv
  apply (swCaseAAlt_realChart_signedWall_mem_v6StepDKbB_iff Qv hLift hCorner_pw l hθ he
    (by norm_num) (by norm_num) (by norm_num) z0).mpr
  refine ⟨rfl,?_⟩
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]

end ActualCrossingGuards

#print axioms cdxSolUltra_compactInterior_fullFiber_clear
#print axioms cdxSolUltra_fullBWall_subset_generic_openObstacle
#print axioms cdxSolUltra_actual_generic_openCore_clear_fullB
#print axioms cdxSolUltra_actualSelection_fullFiber_guards
#print axioms cdxSolUltra_actualGeneric_allOpenFullFiber_clear
#print axioms cdxSolUltra_actualSelection_disjointCleanRooms
#print axioms cdxSolUltra_actualSelection_controlledCleanCharts
#print axioms cdxSolUltra_cleanPush_selectedCore_avoids_fullB
#print axioms cdxSolUltra_no_centralRealWallPatch_by_cleanPush

end Poincare4DModern.Core
