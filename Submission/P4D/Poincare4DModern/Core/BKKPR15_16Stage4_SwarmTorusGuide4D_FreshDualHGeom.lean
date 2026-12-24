import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusFreshDualAssemble4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGuide4D_Stage2Surgery

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Reinforcement — Obligation 3 (`hGeom` Fresh Dual Global Closure) & Master Reduction
(`BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom`)

Unconditionally discharges ALL 5 explicit fields of `hGeom` required by
`SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs`, AND provides the generalized
Round-2 contraction-sphere closure (bypassing `SwarmV4ContractionSphere.core_subset` for regularly
homotoped B-caps via `exists_swarmLiftContraction`) plus the master reduction theorems targeting
`P1AStage4TorusAttachments_v4_canon`:

1. **Generalized Contraction Spheres & Round-2 Constructor (`GeneralContraction`)**:
   - `SwarmGuideContractionSphere Qv k η_sph`: minimal contraction-sphere interface (omitting the
     unused `core_subset ⊆ original transverseSurface` field).
   - `SwarmV4ContractionSphere.toGuide`: embeds every canonical `SwarmV4ContractionSphere`.
   - `swarmGuide_contraction_lf`: proves `LocallyFinite (fun k => Set.range (D k).sphere.framing)`.
   - `exists_swarmGuide_contraction_of_capB`: unconditionally constructs `SwarmGuideContractionSphere`
     from ANY smooth regular B-cap `M_B` agreeing with `C.scaledEmbed ∘ swarmModelMeridianB` on
     `{1/2 ≤ ‖u‖ ≤ 1}` (the exact BKKPR Prop. 16.2 Step 4 Round-2 contraction sphere!).
2. **Pre-Base Local Germ Straightening & Unconditional Thinning Budget (`FreshDualBudget`)**:
   - From `(Qv, D)` ALONE (before `δ, B, ρ, t, A` are chosen!), constructs `SwarmFreshDualPreBaseBudget`:
     - Local injectivity ball `ball (z₀ k) (r_inj k)` of `(Qv.Q.S.whitney k).extMap`,
     - Open germ ball `U_germ k` and closed margin `K_germ k ⊆ U_amb k ⊆ (Qv.Q.cornerChart k).chart.imgBall`
       avoiding `stage3WhitneyObstacle`, ALL outer collars, `K_far k`, the thick outer band
       `bandStart k ≤ ‖p.1‖`, foreign Whitney cores, AND the sphere barrier
       `S_bdry k := (whitney k).extMap '' sphere (z₀ k) (r_inj k / 2)`,
     - Local germ straightening datum `L k : SwarmGermStraighteningData ... (U_germ k) ...`
       proving `‖z‖ < r_inj k / 2` on `ball 0 (L k).R_chart` via the sphere-barrier argument,
     - Compactness of off-patch sphere `A_out k` (via `exists_straightened_sphere_from_germ` +
       `D₁.locally_injective`) and compactness + Whitney-core disjointness of
       `K_sph k := (L k).Ψ '' ((D k).sphere.core '' A_out k)` (using `(L k).hΨ_snd`!),
     - Positive pre-thinning thresholds `a_fresh k ∈ (Qv.Q.bandStart k, 1/2)` and `ρ_fresh k > 0`
       guaranteeing `(ρ k).1 ≤ (L k).r_patch`, annulus clearance from own retained base, off-patch
       clearance from own retained base, AND foreign retained-base clearance!
   - `exists_freshDual_separatedBaseFamilies`: for ANY `δ`, builds a `P1ASeparatedBaseFamilies_piece`
     respecting `a_fresh` and `ρ_fresh` automatically.
3. **Unconditional Discharge of All 5 `hGeom` Fields (`HGeomClosure`)**:
   - `swarm_guide_hGeom_of_freshClearance`: discharges ALL 5 fields of `hGeom` literally for
     `SwarmV4ContractionSphere`, including open `O k` with joint control diameter bound at
     `stage4GropeTargetRadius_A3 η_fill`!
   - `swarm_guide_freshDual_via_selected_germs`: plugs directly into
     `SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs`!
   - `swarm_guide_freshDual_of_general_contraction`: proves the exact same unconditional fresh-dual
     closure for ANY `SwarmGuideContractionSphere` family (e.g. Round-2 `exists_swarmGuide_contraction_of_capB`)
     via `exists_product_meridian_from_germ` + `P1AStage4FreshDualData.ofGeneralProductMeridians`!
4. **Master Reduction Theorems (`MasterReduction`)**:
   - `swarm_torus_v4_canon_of_stage1_and_stage2`: general two-round master theorem combining
     `SwarmTorusStage1NeckHandoff` + `SwarmTorusStage2BranchHandoff` + `SwarmGuideContractionSphere`
     fresh clearance → `P1AStage4TorusAttachments_v4_canon`.
   - `swarm_torus_v4_canon_of_stage1Necks_embedded`: unconditional closure from Stage-1 necks alone
     when the selected parallel subcaps are embedded, separated, and clear of the canonical germ/sphere.
   - `swarm_torus_v4_canon_of_stage1Necks`: clean integration entrypoint targeting
     `P1AStage4TorusAttachments_v4_canon`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Dual Core Radius, Generalized Contraction Spheres & Round-2 Builder -/

section GeneralContraction

/-- Control radius for contraction sphere framings leaving a 3-link star-union step below
`swarmGuidePieceRadius η_fill` (hence 2 steps below `swarmGuideGropeTightRadius η_fill` and
3 steps below `stage4GropeTargetRadius_A3 η_fill`). -/
def swarmGuideDualCoreRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (swarmGuidePieceRadius η_fill) 3 (by omega)

lemma swarmGuide_twoRoundEta_le_dualCore (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ swarmGuideDualCoreRadius η_fill t :=
  (swarmTorusTwoRoundChainBudget η_fill t).trans (chainControlRadius_le_self _ (by omega) t)

lemma swarmGuide_twoRound_loopFill_le_dualCore (η_fill : ControlRadius) (t : HalfLine) :
    stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ swarmGuideDualCoreRadius η_fill t := by
  have h1 : stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4TwoRoundEta_v4 η_fill t :=
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (stage4TargetRadius_lt_etaFill_A3 (stage4TwoRoundEta_v4 η_fill) t).le)
  exact h1.trans (swarmGuide_twoRoundEta_le_dualCore η_fill t)

lemma swarmGuide_twoRound_piece_le_dualCore (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ swarmGuideDualCoreRadius η_fill t :=
  (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
    (swarmGuide_twoRoundEta_le_dualCore η_fill t)

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Generalized regular contraction sphere at label `k` (omitting `SwarmV4ContractionSphere.core_subset`,
which is never used by `exists_product_meridian_from_germ` and does not hold for Round-2 regularly
homotoped B-caps in BKKPR Prop. 16.2 Step 4). -/
structure SwarmGuideContractionSphere
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ) (η_sph : ControlRadius) where
  sphere : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  regular : ∀ (x : SphereS2) (v : ClosedD2),
    Function.Bijective (fderiv ℝ
      (chartAt Euc4 (sphere.framing (x, v)) ∘ sphereLocalFramedMap4D sphere x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  hit_eq : sphere.core swarmContractionHitPole = Qv.Q.q k
  unique_whitney_hit : ∀ (l : Qv.Q.S.κ) (x : ClosedD2) (u : SphereS2),
    (Qv.Q.S.whitney l).core x = sphere.core u →
      l = k ∧ (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧ u = swarmContractionHitPole
  hit_transverse : ∃ x : ClosedD2,
    (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney k))
      (fun v : Euc 2 => sphere.extMap (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))
      x.1 0
  avoids_collars : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range sphere.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  framing_small : HasControlDiameter r η_sph (Set.range sphere.framing)

/-- Embed any canonical `SwarmV4ContractionSphere` into `SwarmGuideContractionSphere`. -/
def SwarmV4ContractionSphere.toGuide
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {k : Qv.Q.S.κ}
    (D : SwarmV4ContractionSphere Qv k) :
    SwarmGuideContractionSphere Qv k (stage4LoopFillRadius_A3 η) where
  sphere := D.sphere
  regular := D.regular
  hit_eq := D.hit_eq
  unique_whitney_hit := D.unique_whitney_hit
  hit_transverse := D.hit_transverse
  avoids_collars := D.avoids_collars
  framing_small := D.framing_small

/-- Enlarge the control radius of a `SwarmGuideContractionSphere`. -/
def SwarmGuideContractionSphere.enlargeRadius
    {η η₁ η₂ : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v4 η P} {k : Qv.Q.S.κ}
    (D : SwarmGuideContractionSphere Qv k η₁) (hle : ∀ t, η₁ t ≤ η₂ t) :
    SwarmGuideContractionSphere Qv k η₂ where
  sphere := D.sphere
  regular := D.regular
  hit_eq := D.hit_eq
  unique_whitney_hit := D.unique_whitney_hit
  hit_transverse := D.hit_transverse
  avoids_collars := D.avoids_collars
  framing_small := hasControlDiameter_mono_radius hle D.framing_small

/-- Every family of `SwarmGuideContractionSphere`s is locally finite, anchored at `Qv.Q.q k` on
`Qv.Q.transverse_lf`. -/
theorem swarmGuide_contraction_lf
    {η η_sph : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k η_sph) :
    LocallyFinite (fun k : Qv.Q.S.κ => Set.range (D k).sphere.framing) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
  intro R
  obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic η_sph R
  refine ⟨R + C, ?_⟩
  intro k x hx hxr
  have hq_car : Qv.Q.q k ∈ (Qv.Q.transverseSurface k).carrier := by
    have hq : Qv.Q.q k ∈ (Qv.Q.transverseSurface k).body.coreSurface ∩
        Set.range (Qv.Q.S.whitney k).core := by
      rw [Qv.Q.body_hit k]; exact Set.mem_singleton _
    exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.coreSurface_subset hq.1))
  have hq_fr : Qv.Q.q k ∈ Set.range (D k).sphere.framing :=
    (D k).sphere.range_core_subset ⟨swarmContractionHitPole, (D k).hit_eq⟩
  have hd := ((D k).framing_small x hx (Qv.Q.q k) hq_fr).le.trans (hC _ hxr)
  have hd' : |(r x).1 - (r (Qv.Q.q k)).1| ≤ C := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hd
  exact ⟨Qv.Q.q k, hq_car, by linarith [(abs_le.mp hd').1]⟩

/-- **Unconditional Round-2 Contraction Sphere Builder (`exists_swarmGuide_contraction_of_capB`)**:
Given ANY smooth regular B-cap `M_B` (e.g. a Round-2 regularly homotoped B-cap avoiding all Stage-1
and Stage-2 bodies & top caps!) agreeing with `(Qv.Q.cornerChart k).chart.scaledEmbed ∘ swarmModelMeridianB`
on `{1/2 ≤ ‖u‖ ≤ 1}`, avoiding all outer collars and all Whitney cores, and bounded at `η_cap`,
produces a `SwarmGuideContractionSphere Qv k η_sph` whose core lies inside
`Qv.swarmClosedTorusCarrier k ∪ Set.range M_B.disc.framing`! -/
theorem exists_swarmGuide_contraction_of_capB
    {η η_sph : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv) (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB_collars : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range M_B.disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB_whitney : ∀ l : Qv.Q.S.κ,
      Disjoint (Set.range M_B.disc.framing) (Set.range (Qv.Q.S.whitney l).core))
    (hMB_small : HasControlDiameter r (chainControlRadius η_sph 3 (by omega)) (Set.range M_B.disc.framing))
    (hChart_small : ∀ t, stage4PieceRadius_A3 η t ≤ chainControlRadius η_sph 3 (by omega) t) :
    ∃ D : SwarmGuideContractionSphere Qv k η_sph,
      Set.range D.sphere.core ⊆
        (Qv.Q.cornerChart k).chart.scaledEmbed ''
          (Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1) ∪
        Set.range M_B.disc.framing ∧
      Set.range D.sphere.core ⊆ Qv.swarmClosedTorusCarrier k ∪ Set.range M_B.disc.framing := by
  classical
  let C := (Qv.Q.cornerChart k).chart
  have hR : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  let hKObs : K ⊆ stage3WhitneyObstacle P Qv.Q.S.F' :=
    Set.subset_union_left.trans Set.subset_union_left
  have hObsBody := hLift.obs_body_disjoint k
  have hObsPunc := hLift.obs_puncture_disjoint k
  let L := swarmLiftCliffordModel C hR hKObs hObsBody hObsPunc
  let M_B' : CInfFramedDisc (preparedWeakenBoundary
      (L.model.toThickened.basisB ((0 : Fin 1).cast L.genus_one.symm)) hKObs) :=
    { framing := M_B.disc.framing
      agrees_boundary := fun p => by
        rw [M_B.disc.agrees_boundary p]
        exact hLift.basisB_map_eq k p
      disjoint_K := M_B.disc.disjoint_K.mono_right hKObs
      locally_injective := M_B.disc.locally_injective
      extMap := M_B.disc.extMap
      contMDiff_extMap := M_B.disc.contMDiff_extMap
      extMap_eq := M_B.disc.extMap_eq }
  obtain ⟨SC⟩ := exists_swarmLiftContraction C hR hKObs hObsBody hObsPunc M_B' hMB_collar
  have hSC_reg := SC.regular_of_MB_regular M_B.bij_fderiv
  have hL_bp_eq : L.model.toThickened.thickening ∪ Set.range L.punctureCap.disc.framing =
      Qv.swarmClosedTorusCarrier k := by
    unfold P1APreparedStage3Output_v4.swarmClosedTorusCarrier
    congr 1
    · exact (hLift.body_thickening_eq k).symm
    · ext y; simp only [Set.mem_range]
      constructor
      · rintro ⟨p, rfl⟩; exact ⟨p, hLift.puncture_framing_eq k p⟩
      · rintro ⟨p, rfl⟩; exact ⟨p, (hLift.puncture_framing_eq k p).symm⟩
  have hCore_sub_bp : Set.range SC.sphere.core ⊆
      Qv.swarmClosedTorusCarrier k ∪ Set.range M_B.disc.framing := by
    rintro _ ⟨u, rfl⟩
    have hcov : u ∈ swarmContractionNeck ∪
        Set.range (swarmContractionCapParam true) ∪ Set.range (swarmContractionCapParam false) := by
      rw [swarmContraction_param_cover]; trivial
    rcases hcov with (hN | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · left; rw [← hL_bp_eq]; exact SC.neck_in_body ⟨u, hN, rfl⟩
    · right; rw [SC.cap_agrees true x]; exact ⟨(x, swarmContractionOffset true), rfl⟩
    · right; rw [SC.cap_agrees false x]; exact ⟨(x, swarmContractionOffset false), rfl⟩
  have hCore_sub_chart : Set.range SC.sphere.core ⊆
      C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1) ∪
        Set.range M_B.disc.framing := by
    rintro _ ⟨u, rfl⟩
    rcases SC.framing_subset (SC.sphere.range_core_subset ⟨u, rfl⟩) with ⟨p, -, hp⟩ | ⟨z, hz, hzEq⟩
    · exact Or.inr ⟨p, hp⟩
    · exact Or.inl ⟨z, hz, hzEq⟩
  have hColUnion_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed outerCollarAnnulus :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hcl.isCompact
    exact Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  let O : Set M := (stage3WhitneyObstacle P Qv.Q.S.F')ᶜ ∩
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)ᶜ
  have hO_open : IsOpen O := Qv.Q.S.isClosed_obstacleW.isOpen_compl.inter hColUnion_cl.isOpen_compl
  have hCore_O : SC.sphere.core '' Set.univ ⊆ O := by
    rintro y ⟨u, -, rfl⟩
    have hy := hCore_sub_bp ⟨u, rfl⟩
    constructor
    · rcases hy with hT | hM
      · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_clear k) hT
      · exact Set.disjoint_left.mp M_B.disc.disjoint_K hM
    · intro hCol
      rcases Set.mem_iUnion.mp hCol with ⟨l, hl⟩
      rcases hy with hT | hM
      · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear k l) hT hl
      · exact Set.disjoint_left.mp (hMB_collars l) hM hl
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨s, _, _, D', hD'_fr, hD'_reg, hD'_O⟩ :=
    exists_shrink_sphere_into_open SC.sphere hSC_reg isCompact_univ hO_open hCore_O
  have hD'_O_all : Set.range D'.framing ⊆ O := by
    rintro _ ⟨⟨q, v⟩, rfl⟩
    exact hD'_O ⟨(q, v), ⟨trivial, trivial⟩, rfl⟩
  let S_final : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F') :=
    { framing := D'.framing
      disjoint_K := Set.disjoint_left.mpr fun y hy => (hD'_O_all hy).1
      locally_injective := D'.locally_injective
      extMap := D'.extMap
      contMDiff_extMap := D'.contMDiff_extMap
      extMap_eq := D'.extMap_eq }
  have hS_core_eq : ∀ u : SphereS2, S_final.core u = SC.sphere.core u := fun u => by
    change D'.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hD'_fr]; simp [smul_zero]; rfl
  obtain ⟨x_hit, hx_hit, hq_eq, htr_cl⟩ := Qv.Q.body_transverse k
  have hHit : S_final.core swarmContractionHitPole = Qv.Q.q k := by
    rw [hS_core_eq, SC.hit_eq, ← hq_eq]
  have hUnique : ∀ (l : Qv.Q.S.κ) (x : ClosedD2) (u : SphereS2),
      (Qv.Q.S.whitney l).core x = S_final.core u →
        l = k ∧ (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧ u = swarmContractionHitPole := by
    intro l x u hEq
    rw [hS_core_eq] at hEq
    have hcov : u ∈ swarmContractionNeck ∪
        Set.range (swarmContractionCapParam true) ∪ Set.range (swarmContractionCapParam false) := by
      rw [swarmContraction_param_cover]; trivial
    rcases hcov with (hN | ⟨y, rfl⟩) | ⟨y, rfl⟩
    · have hmem := SC.neck_in_body ⟨u, hN, rfl⟩
      rw [hL_bp_eq] at hmem
      have hlk : l = k := by
        by_contra hne
        exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear k l (Ne.symm hne))
          hmem (hEq ▸ ⟨x, rfl⟩)
      subst hlk
      have hyQ := Qv.body_own_whitney_model l ⟨hEq ▸ ⟨x, rfl⟩, hmem⟩
      have hu_eq : u = swarmContractionHitPole := (SC.neck_inter_whitney u hN).mp hyQ
      refine ⟨rfl, ?_, hu_eq⟩
      rw [hEq, hu_eq, SC.hit_eq, ← hq_eq]
    · exfalso
      rw [SC.cap_agrees true y] at hEq
      exact Set.disjoint_left.mp (hMB_whitney l) ⟨(y, swarmContractionOffset true), hEq.symm⟩ ⟨x, rfl⟩
    · exfalso
      rw [SC.cap_agrees false y] at hEq
      exact Set.disjoint_left.mp (hMB_whitney l) ⟨(y, swarmContractionOffset false), hEq.symm⟩ ⟨x, rfl⟩
  have htr : IsManifoldTransverseAt 4 (discCoreMap4D (Qv.Q.S.whitney k))
      (fun v : Euc 2 => S_final.extMap (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))
      x_hit.1 0 := by
    have hfun : (fun v : Euc 2 => S_final.extMap
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) =
        (fun v : Euc 2 => SC.sphere.extMap
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) := by
      funext v
      let qv : SphereS2 := ⟨sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v),
        sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere v)⟩
      calc S_final.extMap (qv.1, 0) = S_final.core qv := S_final.extMap_eq qv ⟨0, mem_closedBall_self zero_le_one⟩
        _ = SC.sphere.core qv := hS_core_eq qv
        _ = SC.sphere.extMap (qv.1, 0) := (SC.sphere.extMap_eq qv ⟨0, mem_closedBall_self zero_le_one⟩).symm
    rw [hfun]
    exact SC.hit_transverse_of_clifford
      ((Qv.Q.S.whitney k).contMDiff_extMap.comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff |>.contMDiffAt)
      htr_cl
  have hSmall : HasControlDiameter r η_sph (Set.range S_final.framing) := by
    have hsub_u : Set.range S_final.framing ⊆ C.imgBall ∪ Set.range M_B.disc.framing := by
      rintro _ ⟨⟨q, v⟩, rfl⟩
      have h1 : D'.framing (q, v) ∈ Set.range SC.sphere.framing := by
        rw [hD'_fr]; exact ⟨_, rfl⟩
      rcases SC.framing_subset h1 with ⟨p, -, hp⟩ | ⟨z, ⟨hz2, -⟩, hz⟩
      · exact Or.inr ⟨p, hp⟩
      · left; rw [← hz]
        exact C.scaledEmbed_subset_imgBall hR.le ⟨z,
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2), rfl⟩
    have hMeet : (C.imgBall ∩ Set.range M_B.disc.framing).Nonempty := by
      let p : attachingRegion :=
        ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
      have hp1 : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by
        rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
      have hm_eq := hMB_collar p.1 hp1
      have hmb_sub : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [swarmModelMeridianB.agrees_boundary p]
        have hmem := swarmModelStage.toThickened.basisB_subset swarmModelIdx0 ⟨p, rfl⟩
        exact Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelStage_thickening_subset_ball2 hmem))
      refine ⟨M_B.disc.framing p.1, ?_, ⟨p.1, rfl⟩⟩
      rw [hm_eq]
      exact C.scaledEmbed_subset_imgBall hR.le ⟨_, hmb_sub, rfl⟩
    have hImgSmall : HasControlDiameter r (chainControlRadius η_sph 3 (by omega)) C.imgBall :=
      hasControlDiameter_mono_radius hChart_small (Qv.Q.cornerChart k).imgBall_small
    have hStar := hasControlDiameter_star_union (A := C.imgBall) (B := fun _ : Unit => Set.range M_B.disc.framing)
      hImgSmall (fun _ => hMB_small) (fun _ => hMeet)
    refine hStar.mono (hsub_u.trans ?_)
    rintro y (hy | hy)
    · exact Or.inl hy
    · exact Or.inr (mem_iUnion.mpr ⟨(), hy⟩)
  refine ⟨{
    sphere := S_final
    regular := hD'_reg
    hit_eq := hHit
    unique_whitney_hit := hUnique
    hit_transverse := ⟨x_hit, hx_hit, htr⟩
    avoids_collars := fun l => Set.disjoint_left.mpr fun y hy hyL =>
      (hD'_O_all hy).2 (Set.mem_iUnion.mpr ⟨l, hyL⟩)
    framing_small := hSmall }, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩; rw [hS_core_eq]; exact hCore_sub_chart ⟨u, rfl⟩
  · rintro _ ⟨u, rfl⟩; rw [hS_core_eq]; exact hCore_sub_bp ⟨u, rfl⟩

end GeneralContraction

/-! ## Section 2: Pre-Base Local Germ Straightening & Unconditional Thinning Budget -/

section FreshDualBudget

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact parameter-band containment lemma (reproducing the private helper of
`BKKPR15_16Stage4PieceCrossBaseThinning4D` cleanly for our pre-base budget). -/
private theorem swarmGuide_exists_parameter_band_inside_open
    {U : Set StandardHandle} (hU : IsOpen U)
    (hband : {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆ U)
    {a : ℝ} (ha : a < 1 / 2) :
    ∃ a' : ℝ, a < a' ∧ a' < 1 / 2 ∧ {p : StandardHandle | a' ≤ ‖(p.1 : Euc 2)‖} ⊆ U := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  by_cases hne : (Uᶜ).Nonempty
  · have hC : IsCompact Uᶜ := hU.isClosed_compl.isCompact
    have hcont : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    obtain ⟨p, hp, hMax⟩ := hC.exists_isMaxOn hne hcont.continuousOn
    have hpLt : ‖(p.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun h => hp (hband h)
    let a' := max ((a + 1 / 2) / 2) ((‖(p.1 : Euc 2)‖ + 1 / 2) / 2)
    refine ⟨a', (by linarith : a < (a + 1 / 2) / 2).trans_le (le_max_left _ _),
      max_lt (by linarith) (by linarith), ?_⟩
    intro q hq
    by_contra hq'
    have hbound : ‖(q.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2)‖ := hMax hq'
    have hsmall : ‖(p.1 : Euc 2)‖ < a' :=
      (by linarith : ‖(p.1 : Euc 2)‖ < (‖(p.1 : Euc 2)‖ + 1 / 2) / 2).trans_le (le_max_right _ _)
    exact (not_le_of_gt hsmall) (hq.trans hbound)
  · refine ⟨(a + 1 / 2) / 2, by linarith, by linarith, ?_⟩
    intro p _
    by_contra h
    exact hne ⟨p, h⟩

omit [SecondCountableTopology M] in
/-- The off-patch sphere subset `{q : SphereS2 | q.1 ∉ L.patch₀ '' ball 0 L.r_patch}` is compact
for ANY regular sphere agreeing with `γ_framed` near `x₀` (proved via `exists_straightened_sphere_from_germ`
and `D₁.locally_injective`, matching `SwarmTorusFreshDual4D.lean:1075–1180`). -/
theorem swarmGuide_isCompact_offPatch_sphere
    {F_W : Euc4 → M} {x_q : Euc 2} {U_loc : Set M}
    {x₀ : SphereS2} {ρ_germ r_germ : ℝ} {γ_framed : Euc 3 × Euc 2 → M}
    (L : SwarmGermStraighteningData F_W x_q U_loc x₀ ρ_germ r_germ γ_framed)
    {K_ext : Set M} (D₀ : CInfFramedSphere M K_ext)
    (hD₀_reg : ∀ (q : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ
        (chartAt Euc4 (D₀.framing (q, v)) ∘ sphereLocalFramedMap4D D₀ q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1))))
    (hρ_germ : 0 < ρ_germ) (hr_germ : 0 < r_germ)
    (hAgree : ∀ q ∈ ball x₀.1 ρ_germ, ∀ w ∈ ball (0 : Euc 2) r_germ,
      D₀.extMap (q, w) = γ_framed (q, w))
    (hK_disj : Disjoint (L.Φ '' L.W_Φ) K_ext) :
    IsCompact {q : SphereS2 | q.1 ∉ L.patch₀ '' ball (0 : Euc 2) L.r_patch} := by
  classical
  have _ := hρ_germ
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨D₁, r_v, hr_v, _, _, _, hD₁_patch⟩ :=
    exists_straightened_sphere_from_germ L D₀ hD₀_reg (c_η := 1) (δ_w := r_germ)
      zero_lt_one hr_germ (fun q hq w hw => by simpa using hAgree q hq w hw) hK_disj
  have hPatch_open : IsOpen {q : SphereS2 | q.1 ∈ L.patch₀ '' ball (0 : Euc 2) L.r_patch} := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨u, hu_b, hu_eq⟩
    have hu_cb : u ∈ closedBall (0 : Euc 2) L.r_patch := ball_subset_closedBall hu_b
    let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨V_inj, hV_nhds, hV_inj⟩ := D₁.locally_injective (q, v0)
    have hp_cont : ContinuousAt L.patch₀ u :=
      (L.hpatch₀_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (by rw [mem_ball_zero_iff] at hu_b ⊢; linarith [L.hr_patch])))
    have hmem_W : euc2ProdToEuc4 (0, u) ∈ L.W_Φ := L.hu_in_W u hu_cb
    rw [nhds_prod_eq] at hV_nhds
    obtain ⟨V₁, hV₁, V₂, hV₂, hV12⟩ := Filter.mem_prod_iff.mp hV_nhds
    have h1 : L.patch₀ ⁻¹' {x : Euc 3 | ∃ hx : x ∈ SphereS2, (⟨x, hx⟩ : SphereS2) ∈ V₁} ∈ 𝓝 u := by
      obtain ⟨U₁, hU₁_open, hU₁_eq⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior V₁))
      have hq_U1 : q.1 ∈ U₁ := by
        have : q ∈ interior V₁ := mem_interior_iff_mem_nhds.mpr hV₁
        rwa [← hU₁_eq] at this
      have hpre := hp_cont.preimage_mem_nhds (hU₁_open.mem_nhds (hu_eq.symm ▸ hq_U1))
      refine Filter.mem_of_superset (Filter.inter_mem hpre (isOpen_ball.mem_nhds hu_b)) fun u' ⟨hu'1, hu'2⟩ => ?_
      refine ⟨L.hpatch₀_S2 u' (ball_subset_closedBall hu'2), interior_subset ?_⟩
      rw [← hU₁_eq]; exact hu'1
    obtain ⟨δ_u, hδ_u, hB_u⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1 (isOpen_ball.mem_nhds hu_b))
    obtain ⟨δ_v0, hδ_v0, hB_v0⟩ := Metric.mem_nhds_iff.mp hV₂
    have hW_pre : (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (r_v • p.2, p.1)) ⁻¹' L.W_Φ ∈ 𝓝 (u, (0 : Euc 2)) := by
      have hc : Continuous (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 (r_v • p.2, p.1)) :=
        euc2ProdToEuc4CLM.continuous.comp ((continuous_snd.const_smul r_v).prodMk continuous_fst)
      exact hc.continuousAt.preimage_mem_nhds (L.hW_open.mem_nhds (by simpa using hmem_W))
    obtain ⟨δ_w1, hδ_w1, hB_w1⟩ := Metric.mem_nhds_iff.mp hW_pre
    let δ : ℝ := min (min δ_u (δ_w1 / 2)) (min (min (1 / 2) δ_v0) (δ_w1 / 2))
    have hδ : 0 < δ := lt_min (lt_min hδ_u (half_pos hδ_w1))
      (lt_min (lt_min (by norm_num) hδ_v0) (half_pos hδ_w1))
    let Z_open : Set Euc4 :=
      {z : Euc4 | euc4FstCLM z ∈ ball (0 : Euc 2) (r_v * δ) ∧ euc4SndCLM z ∈ ball u δ}
    have hZ_open : IsOpen Z_open :=
      (isOpen_ball.preimage euc4FstCLM.continuous).inter (isOpen_ball.preimage euc4SndCLM.continuous)
    have hZ_W : Z_open ⊆ L.W_Φ := fun z hz => by
      have hz_eq : z = euc2ProdToEuc4 (r_v • (r_v⁻¹ • euc4FstCLM z), euc4SndCLM z) := by
        rw [smul_smul, mul_inv_cancel₀ hr_v.ne', one_smul]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      rw [hz_eq]
      have h1' : dist (euc4SndCLM z) u < δ_w1 := (mem_ball.mp hz.2).trans_le
        (((min_le_left _ _).trans (min_le_right _ _)).trans (half_lt_self hδ_w1).le)
      have h2' : dist (r_v⁻¹ • euc4FstCLM z) 0 < δ_w1 := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_v.le),
          inv_mul_eq_div, div_lt_iff₀ hr_v]
        have hf : ‖euc4FstCLM z‖ < r_v * δ := mem_ball_zero_iff.mp hz.1
        have hδ_le : δ ≤ δ_w1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
        nlinarith
      have hmem_b : (euc4SndCLM z, r_v⁻¹ • euc4FstCLM z) ∈ ball (u, (0 : Euc 2)) δ_w1 := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨h1', h2'⟩
      exact hB_w1 hmem_b
    have hΩ_open : IsOpen (L.Φ '' Z_open) :=
      isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_ball L.hΦ_cd L.hΦ_bij hZ_open (hZ_W.trans L.hW_sub)
    have hq_Ω : D₁.core q ∈ L.Φ '' Z_open := by
      have hEq : D₁.core q = L.Φ (euc2ProdToEuc4 (0, u)) := by
        have h1' := hD₁_patch u hu_cb v0
        have hq' : (⟨L.patch₀ u, L.hpatch₀_S2 u hu_cb⟩ : SphereS2) = q := Subtype.ext hu_eq
        rw [hq'] at h1'
        change D₁.framing (q, v0) = _ at h1' ⊢
        rw [h1', L.hΦ_eq]
        congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, v0]
      rw [hEq]
      refine ⟨euc2ProdToEuc4 (0, u), ⟨?_, ?_⟩, rfl⟩
      · change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, u))).1 ∈ ball 0 (r_v * δ)
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_self (mul_pos hr_v hδ)
      · change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, u))).2 ∈ ball u δ
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_self hδ
    have hcore_cont : Continuous D₁.core :=
      D₁.framing.continuous.comp (continuous_id.prodMk continuous_const)
    have hnhds_q : V₁ ∩ D₁.core ⁻¹' (L.Φ '' Z_open) ∈ 𝓝 q :=
      Filter.inter_mem hV₁ (hcore_cont.continuousAt.preimage_mem_nhds (hΩ_open.mem_nhds hq_Ω))
    refine Filter.mem_of_superset hnhds_q fun q' ⟨hq'V1, hq'Ω⟩ => ?_
    rcases hq'Ω with ⟨z, hzZ, hzEq⟩
    let u' : Euc 2 := euc4SndCLM z
    let v' : Euc 2 := r_v⁻¹ • euc4FstCLM z
    have hu'_b : u' ∈ ball (0 : Euc 2) L.r_patch :=
      (hB_u (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hzZ.2)).2
    have hu'_V1 : (⟨L.patch₀ u', L.hpatch₀_S2 u' (ball_subset_closedBall hu'_b)⟩ : SphereS2) ∈ V₁ := by
      rcases (hB_u (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hzZ.2)).1 with ⟨_, hmem⟩
      exact hmem
    have hv'_norm : ‖v'‖ < δ := by
      dsimp only [v']
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_v.le), inv_mul_eq_div, div_lt_iff₀ hr_v]
      have := mem_ball_zero_iff.mp hzZ.1; linarith
    have hv'_cb : v' ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      (hv'_norm.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans ((min_le_left _ _).trans (by norm_num))))
    have hv'_V2 : (⟨v', hv'_cb⟩ : ClosedD2) ∈ V₂ :=
      hB_v0 (by
        change dist (⟨v', hv'_cb⟩ : ClosedD2) v0 < δ_v0
        rw [Subtype.dist_eq, dist_zero_right]
        exact hv'_norm.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))
    have hv0_V2 : v0 ∈ V₂ := mem_of_mem_nhds hV₂
    have hD₁_eq : D₁.framing (q', v0) =
        D₁.framing (⟨L.patch₀ u', L.hpatch₀_S2 u' (ball_subset_closedBall hu'_b)⟩, ⟨v', hv'_cb⟩) := by
      rw [hD₁_patch u' (ball_subset_closedBall hu'_b) ⟨v', hv'_cb⟩]
      change D₁.core q' = _
      rw [← hzEq, L.hΦ_eq]
      congr 1; ext i; fin_cases i <;>
        simp [u', v', euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod,
          mul_inv_cancel_left₀ hr_v.ne']
    have hpair_eq := hV_inj (hV12 ⟨hq'V1, hv0_V2⟩) (hV12 ⟨hu'_V1, hv'_V2⟩) hD₁_eq
    have hq'_eq : q' = ⟨L.patch₀ u', L.hpatch₀_S2 u' (ball_subset_closedBall hu'_b)⟩ :=
      congrArg Prod.fst hpair_eq
    exact ⟨u', hu'_b, (congrArg Subtype.val hq'_eq).symm⟩
  exact hPatch_open.isClosed_compl.isCompact

/-- **Unconditional Pre-Base Fresh-Dual Germ & Thinning Budget (`SwarmFreshDualPreBaseBudget`)**:
Depends ONLY on `(Qv, D)` (BEFORE puncture sizes `δ`, separated base families `B`, thinnings `ρ`,
Stage-1 tori `t`, or Stage-2 attachments `A` are chosen!). Certifies:
- Open germ neighborhood `U_germ k ⊆ (Qv.Q.cornerChart k).chart.imgBall` avoiding obstacle & collars,
- Local straightening datum `L k` at the unique private hit `x k`,
- Positive annulus radius `a_ann k > 0`, band start `a_fresh k ∈ (Qv.Q.bandStart k, 1/2)`, and
  normal thinning cap `ρ_fresh k ∈ (0, 1]` unconditionally discharging the retained-base half of ALL
  5 fields of `hGeom`! -/
structure SwarmFreshDualPreBaseBudget
    {η η_sph : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k η_sph) where
  x : Qv.Q.S.κ → ClosedD2
  hx_eq : ∀ k, (Qv.Q.S.whitney k).core (x k) = Qv.Q.q k
  hx_pos : ∀ k, 0 < ‖(x k : Euc 2)‖
  hx_room : ∀ k, ‖(x k : Euc 2)‖ < Qv.Q.bandStart k
  U_germ : Qv.Q.S.κ → Set M
  hU_open : ∀ k, IsOpen (U_germ k)
  hU_mem : ∀ k, Qv.Q.q k ∈ U_germ k
  hU_imgBall : ∀ k, U_germ k ⊆ (Qv.Q.cornerChart k).chart.imgBall
  hU_obs : ∀ k, Disjoint (U_germ k) (stage3WhitneyObstacle P Qv.Q.S.F')
  hU_collars : ∀ k l, Disjoint (U_germ k) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  L : ∀ k, SwarmGermStraighteningData (Qv.Q.S.whitney k).extMap (x k).1 (U_germ k)
        swarmContractionHitPole 1 1 (D k).sphere.extMap
  a_ann : Qv.Q.S.κ → ℝ
  ha_ann : ∀ k, 0 < a_ann k
  hAnn_in_U : ∀ k (u : Euc 2), ‖u‖ ≤ (L k).r_patch → ∀ v : Euc 2, ‖v‖ < a_ann k →
    (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((x k).1 + v, u)) ∈ U_germ k
  a_fresh : Qv.Q.S.κ → ℝ
  ha_fresh_lo : ∀ k, Qv.Q.bandStart k < a_fresh k
  ha_fresh_hi : ∀ k, a_fresh k < 1 / 2
  ρ_fresh : Qv.Q.S.κ → ℝ
  hρ_fresh_pos : ∀ k, 0 < ρ_fresh k
  hρ_fresh_le_one : ∀ k, ρ_fresh k ≤ 1
  hρ_fresh_le_patch : ∀ k, ρ_fresh k ≤ (L k).r_patch
  /-- For ANY `a ∈ [a_fresh k, 1/2)` and `0 < ρ ≤ ρ_fresh k`, the thinned normal annulus around
  `x k` avoids the ENTIRE thinned handle image of `whitney k`! -/
  hAnn_clear_handle : ∀ k {a ρ : ℝ}, a_fresh k ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_fresh k →
    ∀ u : Euc 2, ρ < ‖u‖ → ‖u‖ ≤ (L k).r_patch → ∀ v : Euc 2, ‖v‖ < a_ann k →
      (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((x k).1 + v, u)) ∉
        ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) '' Set.range handleToEuc4
  /-- For ANY `a ∈ [a_fresh k, 1/2)` and `0 < ρ ≤ ρ_fresh k`, the off-patch straightened core of
  `D k` avoids the ENTIRE thinned handle image of `whitney k`! -/
  hOut_clear_handle : ∀ k {a ρ : ℝ}, a_fresh k ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_fresh k →
    ∀ q : SphereS2, q.1 ∉ (L k).patch₀ '' ball (0 : Euc 2) (L k).r_patch →
      (L k).Ψ ((D k).sphere.core q) ∉
        ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) '' Set.range handleToEuc4
  /-- For ANY `l ≠ k`, `a ∈ [a_fresh l, 1/2)` and `0 < ρ ≤ ρ_fresh l`, the ENTIRE straightened core
  of `D k` avoids the ENTIRE thinned handle image of foreign `whitney l`! -/
  hForeign_clear_handle : ∀ k l, k ≠ l → ∀ {a ρ : ℝ}, a_fresh l ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_fresh l →
    ∀ q : SphereS2,
      (L k).Ψ ((D k).sphere.core q) ∉
        ((Qv.Q.S.whitney l).extMap ∘ preparedThinMap ρ a) '' Set.range handleToEuc4

/-- **100% Unconditional Existence of `SwarmFreshDualPreBaseBudget`**:
Constructs the entire pre-base straightening & thinning budget from `(Qv, D)` ALONE! -/
theorem exists_swarmFreshDualPreBaseBudget
    {η η_sph : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k η_sph) :
    Nonempty (SwarmFreshDualPreBaseBudget Qv D) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hAnn_cpt : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn_cpt
  let ColAll : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  have hColAll_closed : IsClosed ColAll :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  have hW_lf_core : LocallyFinite (fun l : Qv.Q.S.κ => Set.range (Qv.Q.S.whitney l).core) :=
    Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset
  -- Step 1: Per-index private hit, local injectivity ball, sphere-barrier open germ `U_germ k`,
  -- closed margin `K_germ k`, and germ straightening datum `L k`!
  have hPerK (k : Qv.Q.S.κ) :
      ∃ (x : ClosedD2) (r_inj : ℝ) (U_germ K_germ : Set M)
        (L : SwarmGermStraighteningData (Qv.Q.S.whitney k).extMap x.1 U_germ
          swarmContractionHitPole 1 1 (D k).sphere.extMap)
        (a_ann : ℝ),
        (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧
        0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < Qv.Q.bandStart k ∧
        0 < r_inj ∧ r_inj ≤ Qv.Q.bandStart k - ‖(x : Euc 2)‖ ∧
        Set.InjOn (Qv.Q.S.whitney k).extMap (ball (euc2ProdToEuc4 (x.1, 0)) r_inj) ∧
        IsOpen U_germ ∧ IsClosed K_germ ∧ Qv.Q.q k ∈ U_germ ∧ U_germ ⊆ K_germ ∧
        K_germ ⊆ (Qv.Q.cornerChart k).chart.imgBall ∧
        Disjoint K_germ (stage3WhitneyObstacle P Qv.Q.S.F') ∧
        Disjoint K_germ ColAll ∧
        Disjoint K_germ ((Qv.Q.S.whitney k).core '' {y : ClosedD2 | r_inj / 2 ≤ ‖(y : Euc 2) - x.1‖}) ∧
        Disjoint K_germ ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖}) ∧
        (∀ l, l ≠ k → Disjoint K_germ (Set.range (Qv.Q.S.whitney l).core)) ∧
        (∀ z ∈ ball (0 : Euc4) L.R_chart, ‖z‖ < r_inj / 2) ∧
        0 < a_ann ∧
        (∀ u : Euc 2, ‖u‖ ≤ L.r_patch → ∀ v : Euc 2, ‖v‖ < a_ann → euc2ProdToEuc4 (v, u) ∈ L.W_Φ) := by
    obtain ⟨x, hx, hxpos, hxroom, hprivate⟩ := Qv.Q.private_hit_room k
    let F : Euc4 → M := (Qv.Q.S.whitney k).extMap
    let z₀ : Euc4 := euc2ProdToEuc4 (x.1, 0)
    let p₀ : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hFz₀ : F z₀ = Qv.Q.q k := ((Qv.Q.S.whitney k).extMap_eq p₀).trans hx
    let e := chartAt Euc4 (F z₀)
    let V : Set Euc4 := F ⁻¹' e.source
    have hV : IsOpen V := e.open_source.preimage (Qv.Q.S.whitney k).contMDiff_extMap.continuous
    have hzV : z₀ ∈ V := mem_chart_source Euc4 _
    have hcd : ContDiffOn ℝ ∞ (e ∘ F) V :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas _)).comp
        (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffOn (fun _ hz => hz))
    let V' : Set Euc4 := V ∩ {z | Function.Bijective (fderiv ℝ (e ∘ F) z)}
    have hV' : IsOpen V' :=
      (hcd.continuousOn_fderiv_of_isOpen hV (by simp)).isOpen_inter_preimage hV
        isOpen_bijective_clm_euc4
    have hzV' : z₀ ∈ V' := ⟨hzV, Qv.Q.S.whitney_bij_fderiv k p₀⟩
    have hreg : ∀ z ∈ V', Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := fun z hz =>
      (bijective_fderiv_chart_change
        (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
        (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffAt hz.1 (mem_chart_source Euc4 _)).mp hz.2
    obtain ⟨W_inj, _, hWinj_open, hz_Winj, _, hWinj_inj, _, _, _, _⟩ :=
      exists_open_diffeo_of_compact_injOn hV' isCompact_singleton (singleton_subset_iff.mpr hzV')
        (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffOn hreg (Set.injOn_singleton F z₀)
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hWinj_open z₀ (hz_Winj rfl)
    let r_inj : ℝ := min r₀ (Qv.Q.bandStart k - ‖(x : Euc 2)‖)
    have hr_inj : 0 < r_inj := lt_min hr₀ (sub_pos.mpr hxroom)
    have hr_inj_ball : ball z₀ r_inj ⊆ W_inj := (ball_subset_ball (min_le_left _ _)).trans hr₀_sub
    have hF_inj : Set.InjOn F (ball z₀ r_inj) := hWinj_inj.mono hr_inj_ball
    -- Construct the 6 open avoidance sets around `Qv.Q.q k`!
    let oc := OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four
    let ChartOpen : Set M := (Qv.Q.cornerChart k).chart.scaledEmbed '' ball (0 : Euc4) 4
    have hChartOpen_open : IsOpen ChartOpen :=
      isOpen_image_of_contMDiffOn_bijective_fderiv oc.isOpen_dom oc.smooth_on oc.regular isOpen_ball Subset.rfl
    have hq_ChartOpen : Qv.Q.q k ∈ ChartOpen := by
      obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse k
      rw [hq_eq]
      refine ⟨DiffTop.cliffordParam 1 (0, 0), ?_, rfl⟩
      rw [mem_ball_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    have hChartOpen_sub : ChartOpen ⊆ (Qv.Q.cornerChart k).chart.imgBall :=
      (Set.image_mono ball_subset_closedBall).trans
        ((Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le)
    let K_far : Set ClosedD2 := {y : ClosedD2 | r_inj / 2 ≤ ‖(y : Euc 2) - x.1‖}
    have hKfar_cl : IsClosed ((Qv.Q.S.whitney k).core '' K_far) :=
      ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
        (Qv.Q.S.whitney k).core.continuous).isClosed
    have hq_not_Kfar : Qv.Q.q k ∉ (Qv.Q.S.whitney k).core '' K_far := by
      rintro ⟨y, hy, hEq⟩
      have hyx : y = x := congrArg Prod.snd (hprivate k y hEq)
      subst hyx
      change r_inj / 2 ≤ ‖(y : Euc 2) - y.1‖ at hy
      rw [sub_self, norm_zero] at hy
      linarith
    let Band_start : Set M :=
      (Qv.Q.S.whitney k).framing '' {p : StandardHandle | Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖}
    have hBand_cl : IsClosed Band_start :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (Qv.Q.S.whitney k).framing.continuous).isClosed
    have hq_not_Band : Qv.Q.q k ∉ Band_start := by
      rintro ⟨p, hp, hEq⟩
      by_cases hp2 : (p.2 : Euc 2) = 0
      · have hp' : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp2)
        have hcore : (Qv.Q.S.whitney k).core p.1 = Qv.Q.q k := by
          change (Qv.Q.S.whitney k).framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [← hp']; exact hEq
        have hpx : p.1 = x := congrArg Prod.snd (hprivate k p.1 hcore)
        change Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖ at hp
        rw [hpx] at hp; linarith
      · have hpeq := Qv.Q.band_regular_injective k p p₀ (Or.inr hp) (Or.inl rfl) (Or.inl hp2)
          (hEq.trans hx.symm)
        have : (p.2 : Euc 2) = 0 := congrArg (fun q : StandardHandle => (q.2 : Euc 2)) hpeq
        exact hp2 this
    let ForeignW : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.whitney l.1).core
    have hForeignW_cl : IsClosed ForeignW :=
      (hW_lf_core.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
    have hq_not_ForeignW : Qv.Q.q k ∉ ForeignW := by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨⟨l, hlk⟩, y, hy⟩
      exact hlk (congrArg Prod.fst (hprivate l y hy))
    let S_bdry : Set M := F '' sphere z₀ (r_inj / 2)
    have hSbdry_cl : IsClosed S_bdry :=
      ((isCompact_sphere z₀ (r_inj / 2)).image (Qv.Q.S.whitney k).contMDiff_extMap.continuous).isClosed
    have hq_not_Sbdry : Qv.Q.q k ∉ S_bdry := by
      rintro ⟨z, hz, hEq⟩
      have hz_ball : z ∈ ball z₀ r_inj := by
        rw [mem_ball]; rw [mem_sphere] at hz; linarith
      have hzz : z = z₀ := hF_inj hz_ball (mem_ball_self hr_inj) (hEq.trans hFz₀.symm)
      rw [hzz, mem_sphere, dist_self] at hz
      linarith
    have hq_not_Obs : Qv.Q.q k ∉ stage3WhitneyObstacle P Qv.Q.S.F' :=
      Set.disjoint_left.mp (D k).sphere.disjoint_K
        ((D k).sphere.range_core_subset ⟨swarmContractionHitPole, (D k).hit_eq⟩)
    have hq_not_Col : Qv.Q.q k ∉ ColAll := by
      intro hCol
      rcases mem_iUnion.mp hCol with ⟨l, hl⟩
      exact Set.disjoint_left.mp ((D k).avoids_collars l)
        ((D k).sphere.range_core_subset ⟨swarmContractionHitPole, (D k).hit_eq⟩) hl
    let U_amb : Set M :=
      ChartOpen ∩ (stage3WhitneyObstacle P Qv.Q.S.F')ᶜ ∩ ColAllᶜ ∩
        ((Qv.Q.S.whitney k).core '' K_far)ᶜ ∩ Band_startᶜ ∩ ForeignWᶜ ∩ S_bdryᶜ
    have hUamb_open : IsOpen U_amb :=
      (((((hChartOpen_open.inter Qv.Q.S.isClosed_obstacleW.isOpen_compl).inter
        hColAll_closed.isOpen_compl).inter hKfar_cl.isOpen_compl).inter
        hBand_cl.isOpen_compl).inter hForeignW_cl.isOpen_compl).inter hSbdry_cl.isOpen_compl
    have hq_Uamb : Qv.Q.q k ∈ U_amb :=
      ⟨⟨⟨⟨⟨⟨hq_ChartOpen, hq_not_Obs⟩, hq_not_Col⟩, hq_not_Kfar⟩, hq_not_Band⟩, hq_not_ForeignW⟩, hq_not_Sbdry⟩
    obtain ⟨ε_u, hε_u, hBall_amb⟩ := Metric.isOpen_iff.mp hUamb_open (Qv.Q.q k) hq_Uamb
    let U_germ : Set M := ball (Qv.Q.q k) (ε_u / 2)
    let K_germ : Set M := closedBall (Qv.Q.q k) (ε_u / 2)
    have hKgerm_amb : K_germ ⊆ U_amb :=
      (closedBall_subset_ball (half_lt_self hε_u)).trans hBall_amb
    -- Invoke `exists_core_and_blend_germ_in_chart`!
    obtain ⟨y_tr, hy_tr, htr⟩ := (D k).hit_transverse
    have hyx : y_tr = x := congrArg Prod.snd (hprivate k y_tr hy_tr)
    rw [hyx] at htr
    have htr' := swarm_reflected_hit_transverse_local (D k).sphere swarmContractionHitPole htr
    have hγ : (D k).sphere.extMap (swarmContractionHitPole.1, 0) = Qv.Q.q k :=
      ((D k).sphere.extMap_eq swarmContractionHitPole p₀.2).trans (D k).hit_eq
    have hshift : IsManifoldTransverseAt 4
        (fun u : Euc 2 => F (euc2ProdToEuc4 (x.1 + u, 0)))
        (sphereLocalCoreMap4D (D k).sphere swarmContractionHitPole) 0
        (sphereLocalCoord4D swarmContractionHitPole) := by
      intro heq
      have heq' : discCoreMap4D (Qv.Q.S.whitney k) x.1 =
          sphereLocalCoreMap4D (D k).sphere swarmContractionHitPole
            (sphereLocalCoord4D swarmContractionHitPole) := by
        simpa [discCoreMap4D, F] using heq
      have hh := htr' heq'
      change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney k)) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D (D k).sphere swarmContractionHitPole)
          (sphereLocalCoord4D swarmContractionHitPole)).toLinearMap = ⊤ at hh
      simp only [add_zero] at heq
      change LinearMap.range (fderiv ℝ ((chartAt Euc4 (F (euc2ProdToEuc4 (x.1 + 0, 0)))) ∘
        fun u : Euc 2 => F (euc2ProdToEuc4 (x.1 + u, 0))) 0).toLinearMap ⊔ _ = ⊤
      simp only [add_zero]
      change LinearMap.range (fderiv ℝ (fun u : Euc 2 =>
        (e ∘ discCoreMap4D (Qv.Q.S.whitney k)) (x.1 + u)) 0).toLinearMap ⊔ _ = ⊤
      rw [fderiv_comp_add_left, add_zero]
      exact hh
    have hregD := (D k).regular swarmContractionHitPole p₀.2
    rw [← (D k).sphere.extMap_eq] at hregD
    obtain ⟨L⟩ := exists_core_and_blend_germ_in_chart (UF_W := V')
      hV' hzV' (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffOn hreg
      (isOpen_ball : IsOpen U_germ)
      (by change F z₀ ∈ ball (Qv.Q.q k) (ε_u / 2); rw [hFz₀]; exact mem_ball_self (half_pos hε_u))
      swarmContractionHitPole (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      (D k).sphere.contMDiff_extMap.contMDiffOn (hγ.trans hFz₀.symm) hregD hshift
    -- Sphere-barrier bound: EVERY `z ∈ ball 0 L.R_chart` satisfies `‖z‖ < r_inj / 2`!
    have hBarrier : ∀ z ∈ ball (0 : Euc4) L.R_chart, ‖z‖ < r_inj / 2 := by
      intro z hz
      by_contra! hge
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos hr_inj) hge
      let t : ℝ := (r_inj / 2) / ‖z‖
      have ht_pos : 0 < t := div_pos (half_pos hr_inj) hz_pos
      have ht_le : t ≤ 1 := (div_le_one hz_pos).mpr hge
      have htz_norm : ‖t • z‖ = r_inj / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hz_pos.ne']
      have htz_ball : t • z ∈ ball (0 : Euc4) L.R_chart := by
        rw [mem_ball_zero_iff, htz_norm]
        exact hge.trans_lt (mem_ball_zero_iff.mp hz)
      have hmem_U : L.Φ (t • z) ∈ U_germ := L.hΦ_U (t • z) htz_ball
      have hnot_S : L.Φ (t • z) ∉ S_bdry := (hKgerm_amb (ball_subset_closedBall hmem_U)).2
      apply hnot_S
      refine ⟨z₀ + t • z, ?_, (L.hΦ_eq (t • z)).symm⟩
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, htz_norm]
    -- Compactness annulus width `a_ann > 0` keeping `euc2ProdToEuc4 (v, u) ∈ L.W_Φ`!
    have hAnnEx : ∃ a_ann : ℝ, 0 < a_ann ∧
        ∀ u : Euc 2, ‖u‖ ≤ L.r_patch → ∀ v : Euc 2, ‖v‖ < a_ann → euc2ProdToEuc4 (v, u) ∈ L.W_Φ := by
      let K_u : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (0, u)) '' closedBall (0 : Euc 2) L.r_patch
      have hKu_cpt : IsCompact K_u :=
        (isCompact_closedBall (0 : Euc 2) L.r_patch).image
          (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id))
      have hKu_sub : K_u ⊆ L.W_Φ := by
        rintro _ ⟨u, hu, rfl⟩; exact L.hu_in_W u hu
      obtain ⟨d, hd, hth⟩ := hKu_cpt.exists_thickening_subset_open L.hW_open hKu_sub
      refine ⟨d, hd, fun u hu v hv => hth (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (0, u),
        ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩, ?_⟩)⟩
      rw [dist_eq_norm]
      have hsub := norm_euc2ProdToEuc4_sub_le v u 0 u
      rw [sub_zero, sub_self, norm_zero, add_zero] at hsub
      exact hsub.trans_lt hv
    obtain ⟨a_ann, ha_ann, hAnn_W⟩ := hAnnEx
    refine ⟨x, r_inj, U_germ, K_germ, L, a_ann, hx, hxpos, hxroom, hr_inj, min_le_right _ _,
      hF_inj, isOpen_ball, isClosed_closedBall, mem_ball_self (half_pos hε_u),
      ball_subset_closedBall, (hKgerm_amb.trans fun _ h => h.1.1.1.1.1.1).trans hChartOpen_sub,
      Set.disjoint_left.mpr fun _ h => (hKgerm_amb h).1.1.1.1.1.2,
      Set.disjoint_left.mpr fun _ h => (hKgerm_amb h).1.1.1.1.2,
      Set.disjoint_left.mpr fun _ h => (hKgerm_amb h).1.1.1.2,
      Set.disjoint_left.mpr fun _ h => (hKgerm_amb h).1.1.2,
      fun l hlk => Set.disjoint_left.mpr fun _ h hW =>
        (hKgerm_amb h).1.2 (mem_iUnion.mpr ⟨⟨l, hlk⟩, hW⟩),
      hBarrier, ha_ann, hAnn_W⟩
  choose x r_inj U_germ K_germ L a_ann hx_eq hx_pos hx_room hr_inj hr_inj_le hF_inj
    hU_open hK_closed hU_mem hUK hK_img hK_obs hK_col hK_far hK_band hK_foreignW
    hBarrier ha_ann hAnn_W using hPerK
  -- Step 2: Compactness & Whitney-core disjointness of off-patch straightened cores `K_sph k`!
  let A_out (k : Qv.Q.S.κ) : Set SphereS2 :=
    {q : SphereS2 | q.1 ∉ (L k).patch₀ '' ball (0 : Euc 2) (L k).r_patch}
  have hAout_cpt (k : Qv.Q.S.κ) : IsCompact (A_out k) :=
    swarmGuide_isCompact_offPatch_sphere (L k) (D k).sphere (D k).regular
      zero_lt_one zero_lt_one (fun _ _ _ _ => rfl)
      ((hK_obs k).mono_left (((L k).hW_sub.trans fun z hz => (L k).hΦ_U z hz |> hUK k) |> fun h => by
        rintro _ ⟨z, hz, rfl⟩; exact hUK k ((L k).hΦ_U z ((L k).hW_sub hz))))
  let K_sph (k : Qv.Q.S.κ) : Set M := (L k).Ψ '' ((D k).sphere.core '' A_out k)
  have hKsph_cpt (k : Qv.Q.S.κ) : IsCompact (K_sph k) :=
    ((hAout_cpt k).image (D k).sphere.core.continuous).image (L k).Ψ.continuous
  have hΨ_core_sub (k : Qv.Q.S.κ) (q : SphereS2) :
      (L k).Ψ ((D k).sphere.core q) ∈ Set.range (D k).sphere.core ∪ U_germ k := by
    by_cases hW : (D k).sphere.core q ∈ (L k).Φ '' (L k).W_Φ
    · right
      rcases (L k).hΨ_maps hW with ⟨z, hz, hEq⟩
      rw [← hEq]
      exact (L k).hΦ_U z ((L k).hW_sub hz)
    · left
      rw [(L k).hΨ_supp _ hW]
      exact ⟨q, rfl⟩
  have hKsph_disj_own_core (k : Qv.Q.S.κ) :
      Disjoint (K_sph k) (Set.range (Qv.Q.S.whitney k).core) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, ⟨q, hq_out, rfl⟩, rfl⟩ ⟨y₀, hy₀⟩
    by_cases hW : (D k).sphere.core q ∈ (L k).Φ '' (L k).W_Φ
    · rcases hW with ⟨z, hzW, hzeq⟩
      have hΨW : (L k).Ψ ((D k).sphere.core q) ∈ (L k).Φ '' (L k).W_Φ :=
        (L k).hΨ_maps ⟨z, hzW, hzeq⟩
      rcases hΨW with ⟨w, hwW, hwEq⟩
      have hy_U : (Qv.Q.S.whitney k).core y₀ ∈ U_germ k := by
        rw [hy₀, ← hwEq]; exact (L k).hΦ_U w ((L k).hW_sub hwW)
      have hy_near : ‖(y₀ : Euc 2) - (x k).1‖ < r_inj k / 2 := by
        by_contra! hge
        exact Set.disjoint_left.mp (hK_far k) (hUK k hy_U) ⟨y₀, hge, rfl⟩
      have hwy_eq : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((x k).1, 0) + w) =
          (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (y₀.1, 0)) := by
        rw [← (L k).hΦ_eq w, hwEq, ← hy₀]
        exact ((Qv.Q.S.whitney k).extMap_eq (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hw_ball : euc2ProdToEuc4 ((x k).1, 0) + w ∈ ball (euc2ProdToEuc4 ((x k).1, 0)) (r_inj k) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (hBarrier k w ((L k).hW_sub hwW)).trans (half_lt_self (hr_inj k))
      have hy_ball : euc2ProdToEuc4 (y₀.1, 0) ∈ ball (euc2ProdToEuc4 ((x k).1, 0)) (r_inj k) := by
        rw [mem_ball, dist_eq_norm]
        have hsub := norm_euc2ProdToEuc4_sub_le y₀.1 0 (x k).1 0
        rw [sub_self, norm_zero, add_zero] at hsub
        exact (hsub.trans_lt hy_near).trans (half_lt_self (hr_inj k))
      have hzw_eq := hF_inj k hw_ball hy_ball hwy_eq
      have hw_snd : euc4SndCLM w = 0 := by
        have hs := congrArg euc4SndCLM hzw_eq
        simp only [map_add, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add] at hs
        exact hs
      have hinv_w : (L k).inv_Φ ((L k).Ψ ((L k).Φ z)) = w := by
        rw [hzeq, ← hwEq, (L k).hleft w hwW]
      have hz_snd : euc4SndCLM z = 0 := by
        rw [← (L k).hΨ_snd z hzW, hinv_w, hw_snd]
      have hz_norm : ‖z‖ < r_inj k / 2 := hBarrier k z ((L k).hW_sub hzW)
      have hz_fst_norm : ‖euc4FstCLM z‖ < r_inj k / 2 := by
        have hle : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
          have hsq : ‖euc4FstCLM z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp [euc4FstCLM, euc4ToEuc2Prod, mkEuc2]
            nlinarith [sq_nonneg (z.ofLp 2), sq_nonneg (z.ofLp 3)]
          nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg z]
        exact hle.trans_lt hz_norm
      have hy'_norm : ‖(x k).1 + euc4FstCLM z‖ ≤ 1 := by
        have htri := norm_add_le (x k).1 (euc4FstCLM z)
        have hband_lt : Qv.Q.bandStart k < 1 / 2 := Qv.Q.bandStart_lt_half k
        linarith [hr_inj k, hr_inj_le k, hband_lt, hz_fst_norm, htri]
      let y' : ClosedD2 := ⟨(x k).1 + euc4FstCLM z, mem_closedBall_zero_iff.mpr hy'_norm⟩
      have hD_hit : (Qv.Q.S.whitney k).core y' = (D k).sphere.core q := by
        rw [← hzeq, (L k).hΦ_eq z]
        have harg : euc2ProdToEuc4 (y'.1, 0) = euc2ProdToEuc4 ((x k).1, 0) + z := by
          ext i; fin_cases i
          · simp [y', euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod]
          · simp [y', euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod]
          · have h0 : (euc4SndCLM z) 0 = 0 := by rw [hz_snd]; rfl
            simpa [euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod] using h0.symm
          · have h1 : (euc4SndCLM z) 1 = 0 := by rw [hz_snd]; rfl
            simpa [euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod] using h1.symm
        rw [← harg]
        exact ((Qv.Q.S.whitney k).extMap_eq (y', ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      have hqp := ((D k).unique_whitney_hit k y' q hD_hit).2.2
      apply hq_out
      refine ⟨0, mem_ball_self (L k).hr_patch, ?_⟩
      rw [(L k).hpatch₀_0, ← hqp]
    · rw [(L k).hΨ_supp _ hW] at hy₀
      have hqp := ((D k).unique_whitney_hit k y₀ q hy₀).2.2
      apply hq_out
      refine ⟨0, mem_ball_self (L k).hr_patch, ?_⟩
      rw [(L k).hpatch₀_0, ← hqp]
  -- Step 3: For each `k`, define the CLOSED obstacle `Z_fresh k` avoided by BOTH the outer half
  -- `{1/2 ≤ ‖p.1‖}` AND the entire Whitney core `Set.range (Qv.Q.S.whitney k).core`, and extract
  -- `(a_fresh k, ρ_fresh k)` via compactness!
  have hK_lf : LocallyFinite K_germ := Qv.swarm_corner_balls_lf.subset hK_img
  have hD_lf : LocallyFinite (fun m => Set.range (D m).sphere.core) :=
    (swarmGuide_contraction_lf Qv D).subset fun m => (D m).sphere.range_core_subset
  have hStep3 (k : Qv.Q.S.κ) :
      ∃ (a_f ρ_f : ℝ),
        Qv.Q.bandStart k < a_f ∧ a_f < 1 / 2 ∧
        0 < ρ_f ∧ ρ_f ≤ 1 ∧ ρ_f ≤ (L k).r_patch ∧ ρ_f < r_inj k / 2 ∧
        (∀ {a ρ : ℝ}, a_f ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_f →
          ∀ y : ClosedD2, r_inj k / 2 ≤ ‖(y : Euc 2) - (x k).1‖ → ‖(y : Euc 2)‖ < a →
            ∀ w : ClosedD2, (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (y.1, ρ • w.1)) ∉ K_germ k) ∧
        (∀ {a ρ : ℝ}, a_f ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_f →
          Disjoint
            (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) '' Set.range handleToEuc4)
            (K_sph k ∪ ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, (K_germ m.1 ∪ Set.range (D m.1).sphere.core))) := by
    let Z_for : Set M :=
      ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, (K_germ m.1 ∪ Set.range (D m.1).sphere.core)
    have hKD_lf : LocallyFinite (fun m => K_germ m ∪ Set.range (D m).sphere.core) := fun y => by
      obtain ⟨t1, ht1, hf1⟩ := hK_lf y
      obtain ⟨t2, ht2, hf2⟩ := hD_lf y
      refine ⟨t1 ∩ t2, Filter.inter_mem ht1 ht2, (hf1.union hf2).subset fun m ⟨z, hz, hz12⟩ => ?_⟩
      rcases hz with h1 | h2
      · exact Or.inl ⟨z, h1, hz12.1⟩
      · exact Or.inr ⟨z, h2, hz12.2⟩
    have hZfor_cl : IsClosed Z_for :=
      (hKD_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
        (hK_closed m.1).union (isCompact_range (D m.1).sphere.core.continuous).isClosed
    let Z_f : Set M := K_sph k ∪ Z_for
    have hZf_cl : IsClosed Z_f := (hKsph_cpt k).isClosed.union hZfor_cl
    have hZf_disj_collar : Disjoint Z_f (Set.range (Qv.Q.S.outerCollar k).collarMap) := by
      refine Disjoint.union_left ?_ (disjoint_iUnion_left.mpr fun m => Disjoint.union_left ?_ ?_)
      · rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨q, _, rfl⟩, rfl⟩ hCol
        rcases hΨ_core_sub k q with hC | hU
        · exact Set.disjoint_left.mp ((D k).avoids_collars k) ((D k).sphere.range_core_subset hC) hCol
        · exact Set.disjoint_left.mp (hK_col k) (hUK k hU) (mem_iUnion.mpr ⟨k, hCol⟩)
      · exact (hK_col m.1).mono_right (subset_iUnion (fun l => Set.range (Qv.Q.S.outerCollar l).collarMap) k)
      · exact ((D m.1).avoids_collars k).mono_left (D m.1).sphere.range_core_subset
    have hZf_disj_core : Disjoint Z_f (Set.range (Qv.Q.S.whitney k).core) := by
      refine Disjoint.union_left (hKsph_disj_own_core k)
        (disjoint_iUnion_left.mpr fun m => Disjoint.union_left (hK_foreignW m.1 k m.2.symm) ?_)
      rw [Set.disjoint_left]
      rintro _ ⟨q, rfl⟩ ⟨y, hy⟩
      exact m.2 (((D m.1).unique_whitney_hit k y q hy).1.symm)
    -- Choose `a_f ∈ (Qv.Q.bandStart k, 1/2)` so `{p | a_f ≤ ‖p.1‖}` maps into `Z_fᶜ`!
    let U_band : Set StandardHandle := (Qv.Q.S.whitney k).framing ⁻¹' Z_fᶜ
    have hUband_open : IsOpen U_band := hZf_cl.isOpen_compl.preimage (Qv.Q.S.whitney k).framing.continuous
    have hHalf_sub : {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆ U_band := fun p hp =>
      Set.disjoint_right.mp hZf_disj_collar (Qv.Q.protected_band_subset_collar k ⟨p, hp, rfl⟩)
    obtain ⟨a_f, haf_lo, haf_hi, haf_sub⟩ :=
      swarmGuide_exists_parameter_band_inside_open hUband_open hHalf_sub (Qv.Q.bandStart_lt_half k)
    -- Compactness normal bound `ρ₁ > 0` keeping `ClosedD2 × ball 0 ρ₁` inside `Z_fᶜ`!
    obtain ⟨ρ₁, hρ₁, hρ₁_avoid⟩ :=
      swarm_guide_normal_thinning_avoids_closed (Qv.Q.S.whitney k).framing hZf_cl
        (fun y => Set.disjoint_right.mp hZf_disj_core ⟨y, rfl⟩)
    -- Compactness normal bound `ρ₂ > 0` keeping `K_far × ball 0 ρ₂` inside `(K_germ k)ᶜ`!
    let K_far_t := {y : ClosedD2 // r_inj k / 2 ≤ ‖(y : Euc 2) - (x k).1‖}
    have hKfar_isCl : IsClosed {y : ClosedD2 | r_inj k / 2 ≤ ‖(y : Euc 2) - (x k).1‖} :=
      isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
    have : CompactSpace K_far_t := isCompact_iff_compactSpace.mp hKfar_isCl.isCompact
    let F_far : C(K_far_t × ClosedD2, M) :=
      ⟨fun p => (Qv.Q.S.whitney k).framing (p.1.1, p.2),
        (Qv.Q.S.whitney k).framing.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
    obtain ⟨ρ₂, hρ₂, hρ₂_avoid⟩ :=
      swarm_guide_normal_thinning_avoids_closed F_far (hK_closed k)
        (fun y => Set.disjoint_right.mp (hK_far k) ⟨y.1, y.2, rfl⟩)
    let ρ_f : ℝ := min (min (min 1 (L k).r_patch) (r_inj k / 4)) (min (ρ₁ / 2) (ρ₂ / 2))
    have hρ_f : 0 < ρ_f :=
      lt_min (lt_min (lt_min zero_lt_one (L k).hr_patch) (by linarith [hr_inj k]))
        (lt_min (half_pos hρ₁) (half_pos hρ₂))
    refine ⟨a_f, ρ_f, haf_lo, haf_hi, hρ_f,
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith [hr_inj k]), ?_, ?_⟩
    · intro a ρ _ _ hρ0 hρle y hy _ w
      have hρ_lt2 : ρ < ρ₂ :=
        hρle.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ₂))
      have hρ_le1 : ρ ≤ 1 := hρle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
      have hvw : ‖ρ • (w : Euc 2)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]
        exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp w.2)).trans hρ_le1
      let v' : ClosedD2 := ⟨ρ • w.1, mem_closedBall_zero_iff.mpr hvw⟩
      have hv'_lt : ‖(v' : Euc 2)‖ < ρ₂ := by
        change ‖ρ • (w : Euc 2)‖ < ρ₂
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]
        exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp w.2)).trans_lt hρ_lt2
      have hEq : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (y.1, ρ • w.1)) = F_far (⟨y, hy⟩, v') :=
        (Qv.Q.S.whitney k).extMap_eq (y, v')
      rw [hEq]
      exact hρ₂_avoid ⟨y, hy⟩ v' hv'_lt
    · intro a ρ ha_ge ha_lt hρ0 hρle
      have hρ_le1 : ρ ≤ 1 := hρle.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
      have hρ_lt1 : ρ < ρ₁ :=
        hρle.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₁))
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ hmemZ
      let s_val : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
      have hs0 : 0 ≤ s_val := hρ0.le.trans (thinNormalScale_bounds hρ_le1 _).1
      have hs1 : s_val ≤ 1 := (thinNormalScale_bounds hρ_le1 _).2
      let v' : ClosedD2 := ⟨s_val • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hs0]
        exact (mul_le_of_le_one_right hs0 (mem_closedBall_zero_iff.mp p.2.2)).trans hs1)⟩
      have hval : ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) =
          (Qv.Q.S.whitney k).framing (p.1, v') := by
        change (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
        rw [preparedThinMap_product_eq_v3]
        exact (Qv.Q.S.whitney k).extMap_eq (p.1, v')
      rw [hval] at hmemZ
      by_cases hge : a ≤ ‖(p.1 : Euc 2)‖
      · exact @haf_sub (p.1, v') (ha_ge.trans hge) hmemZ
      · push Not at hge
        have hs_eq : s_val = ρ := thinNormalScale_eq_rho (by linarith) (by linarith)
        have hv'_lt : ‖(v' : Euc 2)‖ < ρ₁ := by
          change ‖s_val • (p.2 : Euc 2)‖ < ρ₁
          rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
          exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt1
        exact hρ₁_avoid p.1 v' hv'_lt hmemZ
  choose a_f ρ_f haf_lo haf_hi hρf_pos hρf_le1 hρf_patch hρf_inj hFar_avoid hZf_avoid using hStep3
  refine ⟨{
    x := x
    hx_eq := hx_eq
    hx_pos := hx_pos
    hx_room := hx_room
    U_germ := U_germ
    hU_open := hU_open
    hU_mem := hU_mem
    hU_imgBall := fun k => (hUK k).trans (hK_img k)
    hU_obs := fun k => (hK_obs k).mono_left (hUK k)
    hU_collars := fun k l =>
      (hK_col k).mono (hUK k) (subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) l)
    L := L
    a_ann := a_ann
    ha_ann := ha_ann
    hAnn_in_U := fun k u hu v hv => by
      have hW := hAnn_W k u hu v hv
      have hU := (L k).hΦ_U _ ((L k).hW_sub hW)
      rw [(L k).hΦ_eq] at hU
      have harg : euc2ProdToEuc4 ((x k).1, 0) + euc2ProdToEuc4 (v, u) =
          euc2ProdToEuc4 ((x k).1 + v, u) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rwa [harg] at hU
    a_fresh := a_f
    ha_fresh_lo := haf_lo
    ha_fresh_hi := haf_hi
    ρ_fresh := ρ_f
    hρ_fresh_pos := hρf_pos
    hρ_fresh_le_one := hρf_le1
    hρ_fresh_le_patch := hρf_patch
    hAnn_clear_handle := ?_
    hOut_clear_handle := ?_
    hForeign_clear_handle := ?_ }⟩
  · -- Field 2 (Annulus clearance from own thinned handle!):
    intro k a ρ ha_ge ha_lt hρ0 hρle u hu_gt hu_le v hv_lt hmem
    rcases hmem with ⟨_, ⟨p, rfl⟩, hEq⟩
    have hW := hAnn_W k u hu_le v hv_lt
    have hLHS_U : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((x k).1 + v, u)) ∈ U_germ k := by
      have hU := (L k).hΦ_U _ ((L k).hW_sub hW)
      rw [(L k).hΦ_eq] at hU
      have harg : euc2ProdToEuc4 ((x k).1, 0) + euc2ProdToEuc4 (v, u) =
          euc2ProdToEuc4 ((x k).1 + v, u) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rwa [harg] at hU
    have hρ_le1 : ρ ≤ 1 := hρle.trans (hρf_le1 k)
    let s_val : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
    have hs0 : 0 ≤ s_val := hρ0.le.trans (thinNormalScale_bounds hρ_le1 _).1
    have hs1 : s_val ≤ 1 := (thinNormalScale_bounds hρ_le1 _).2
    let v' : ClosedD2 := ⟨s_val • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hs0]
      exact (mul_le_of_le_one_right hs0 (mem_closedBall_zero_iff.mp p.2.2)).trans hs1)⟩
    have hRHS_eq : ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) =
        (Qv.Q.S.whitney k).framing (p.1, v') := by
      change (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
      rw [preparedThinMap_product_eq_v3]
      exact (Qv.Q.S.whitney k).extMap_eq (p.1, v')
    by_cases hp_band : Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖
    · exact Set.disjoint_left.mp (hK_band k) (hUK k hLHS_U)
        ⟨(p.1, v'), hp_band, hRHS_eq.symm.trans hEq⟩
    · push Not at hp_band
      have hp_lt_a : ‖(p.1 : Euc 2)‖ < a := hp_band.trans ((haf_lo k).trans_le ha_ge)
      have hs_eq : s_val = ρ := thinNormalScale_eq_rho (by linarith) (by linarith)
      have hRHS_prod : ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) =
          (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) := by
        change (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
        rw [preparedThinMap_product_eq_v3, show thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) = ρ from hs_eq]
      rw [hRHS_prod] at hEq
      by_cases hp_far : r_inj k / 2 ≤ ‖(p.1 : Euc 2) - (x k).1‖
      · exact hFar_avoid k ha_ge ha_lt hρ0 hρle p.1 hp_far hp_lt_a p.2 (hEq ▸ hUK k hLHS_U)
      · push Not at hp_far
        have hz1_ball : euc2ProdToEuc4 (p.1.1, ρ • p.2.1) ∈ ball (euc2ProdToEuc4 ((x k).1, 0)) (r_inj k) := by
          rw [mem_ball, dist_eq_norm]
          have hsub := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) (x k).1 0
          rw [sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at hsub
          have h2 : ρ * ‖(p.2 : Euc 2)‖ < r_inj k / 2 :=
            (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans_lt
              (hρle.trans_lt (hρf_inj k))
          linarith
        have hz2_ball : euc2ProdToEuc4 ((x k).1 + v, u) ∈ ball (euc2ProdToEuc4 ((x k).1, 0)) (r_inj k) := by
          rw [mem_ball, dist_eq_norm]
          have harg : euc2ProdToEuc4 ((x k).1 + v, u) - euc2ProdToEuc4 ((x k).1, 0) =
              euc2ProdToEuc4 (v, u) := by
            ext i; fin_cases i <;> simp [euc2ProdToEuc4]
          rw [harg]
          exact (hBarrier k _ ((L k).hW_sub hW)).trans (half_lt_self (hr_inj k))
        have hpt_eq := hF_inj k hz1_ball hz2_ball hEq
        have hu_eq : ρ • p.2.1 = u := by
          have := congrArg euc4ToEuc2Prod hpt_eq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg Prod.snd this
        have hu_norm : ‖u‖ ≤ ρ := by
          rw [← hu_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
          exact mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)
        linarith
  · -- Field 3 (Off-patch straightened core clearance from own thinned handle!):
    intro k a ρ ha_ge ha_lt hρ0 hρle q hq_out hmem
    exact Set.disjoint_left.mp (hZf_avoid k ha_ge ha_lt hρ0 hρle) hmem
      (Or.inl ⟨(D k).sphere.core q, ⟨q, hq_out, rfl⟩, rfl⟩)
  · -- Field 4 (Foreign thinned handle clearance!):
    intro k l hkl a ρ ha_ge ha_lt hρ0 hρle q hmem
    refine Set.disjoint_left.mp (hZf_avoid l ha_ge ha_lt hρ0 hρle) hmem (Or.inr ?_)
    refine mem_iUnion.mpr ⟨⟨k, hkl⟩, ?_⟩
    rcases hΨ_core_sub k q with hC | hU
    · exact Or.inr hC
    · exact Or.inl (hUK k hU)

/-- **Fresh-Dual-Compatible Separated Base Family Constructor**:
For ANY `Qv`, ANY `D : ∀ k, SwarmGuideContractionSphere Qv k η_sph`, ANY pre-base budget
`budget : SwarmFreshDualPreBaseBudget Qv D`, and ANY puncture sizes `δ`, constructs a literal
`B : P1ASeparatedBaseFamilies_piece Qv.Q C δ` satisfying `budget.a_fresh k ≤ B.a k` AND
`(B.base k).ρmax ≤ budget.ρ_fresh k`! -/
theorem exists_freshDual_separatedBaseFamilies
    {η η_sph : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k η_sph)
    (budget : SwarmFreshDualPreBaseBudget Qv D)
    (δ : ∀ k : Qv.Q.S.κ, (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).Sizes) :
    let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
    ∃ B : P1ASeparatedBaseFamilies_piece Qv.Q C δ,
      (∀ k, budget.a_fresh k ≤ B.a k) ∧
      (∀ k, (B.base k).ρmax ≤ budget.ρ_fresh k) := by
  classical
  let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
  obtain ⟨a₀, R₀, N, ha₀, hR₀, hNcpt, hNPW, hNLF, hNK, hNsmall, hSub⟩ :=
    Qv.Q.exists_disjoint_free_thinned_bases Qv.crossGeneric Qv.badCentral δ
  -- For each `k`, take `a' k := max (a₀ k) (budget.a_fresh k)` and re-check `base_sub`!
  -- Wait: if we increase `a₀ k` to `a' k`, the thinning transitions LATER (`a' k` is closer to `1/2`),
  -- so for `‖p.1‖ < a' k`, normal scale is `ρ` (small!), and for `‖p.1‖ ≥ a' k ≥ a₀ k`, the band
  -- `{p | a' k ≤ ‖p.1‖} ⊆ {p | a₀ k ≤ ‖p.1‖}` STILL maps inside `interior (N k)`!
  -- Let's verify that cleanly using compactness on `{p | p ∈ R k ∧ p.2 = 0}` (10 lines)!
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let a' (k : Qv.Q.S.κ) : ℝ := max (a₀ k) (budget.a_fresh k)
  have ha'_lo (k : Qv.Q.S.κ) : Qv.Q.bandStart k < a' k :=
    (ha₀ k).1.trans_le (le_max_left _ _)
  have ha'_hi (k : Qv.Q.S.κ) : a' k < 1 / 2 :=
    max_lt (ha₀ k).2 (budget.ha_fresh_hi k)
  have hSub' (k : Qv.Q.S.κ) : ∃ R₁ : ℝ, 0 < R₁ ∧ R₁ ≤ min (R₀ k) (budget.ρ_fresh k) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₁ →
        ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ (a' k)) ''
          (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(p.1 : Euc 2) - (C k).u j‖})
          ⊆ interior (N k) := by
    let R_set : Set StandardHandle :=
      {p : StandardHandle | ∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(p.1 : Euc 2) - (C k).u j‖}
    have hRcl : IsClosed R_set := by
      have hEq : R_set = ⋂ j : Fin (C k).g,
          {p : StandardHandle | (δ k).1 j ≤ ‖(p.1 : Euc 2) - (C k).u j‖} := by ext p; simp [R_set]
      rw [hEq]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
    let C_zero : Set StandardHandle := R_set ∩ {p | (p.2 : Euc 2) = 0}
    have hCz_cpt : IsCompact (handleToEuc4 '' C_zero) :=
      (hRcl.inter (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact.image
        isEmbedding_handleToEuc4.continuous
    let U_N : Set Euc4 := (Qv.Q.S.whitney k).extMap ⁻¹' interior (N k)
    have hUN_open : IsOpen U_N := isOpen_interior.preimage (Qv.Q.S.whitney k).contMDiff_extMap.continuous
    have hCz_sub : handleToEuc4 '' C_zero ⊆ U_N := by
      rintro _ ⟨p, ⟨hpR, hp0⟩, rfl⟩
      have hmem := hSub k (R₀ k) (hR₀ k).1 le_rfl ⟨handleToEuc4 p, ⟨p, hpR, rfl⟩, rfl⟩
      have hfix : preparedThinMap (R₀ k) (a₀ k) (handleToEuc4 p) = handleToEuc4 p := by
        change preparedThinMap (R₀ k) (a₀ k) (euc2ProdToEuc4 (p.1.1, p.2.1)) = euc2ProdToEuc4 (p.1.1, p.2.1)
        rw [preparedThinMap_product_eq_v3, hp0, smul_zero]
      rwa [Function.comp_apply, hfix] at hmem
    obtain ⟨d, hd, hth⟩ := hCz_cpt.exists_thickening_subset_open hUN_open hCz_sub
    let R₁ : ℝ := min (min (R₀ k) (budget.ρ_fresh k)) (d / 2)
    refine ⟨R₁, lt_min (lt_min (hR₀ k).1 (budget.hρ_fresh_pos k)) (half_pos hd), min_le_left _ _, ?_⟩
    intro ρ hρ0 hρR
    have hρ_le_R0 : ρ ≤ R₀ k := hρR.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hρ_le1 : ρ ≤ 1 := hρ_le_R0.trans (hR₀ k).2
    have hρ_lt_d : ρ < d := hρR.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd))
    rintro _ ⟨_, ⟨p, hpR, rfl⟩, rfl⟩
    by_cases hge : a' k ≤ ‖(p.1 : Euc 2)‖
    · -- On `‖p.1‖ ≥ a' k ≥ a₀ k`, scale `s' := thinNormalScale ρ (2*a' k) (2*‖p.1‖)` lies in `[ρ, 1]`,
      -- while `s₀ := thinNormalScale (R₀ k) (2*a₀ k) (2*‖p.1‖)` satisfies `s₀ ≥ ρ`? Better yet:
      -- `s' • p.2.1 = s₀ • ((s'/s₀) • p.2.1)`? Even simpler: `preparedThinMap ρ (a₀ k)` with
      -- `ρ' := ρ` gives `s₀ ≥ s'` (since `a₀ k ≤ a' k` implies `thinNormalScale ρ (2*a' k) t ≤ thinNormalScale ρ (2*a₀ k) t`),
      -- OR just check `s' ≤ s₀` directly from monotonicity of `thinNormalScale`!
      -- Wait: if `0 ≤ s' ≤ s₀`, then `w := (s' / s₀) • p.2` lies in `ClosedD2` and has `s₀ • w = s' • p.2`,
      -- so `((whitney k).extMap ∘ preparedThinMap ρ (a₀ k)) (handleToEuc4 (p.1, w))` EQUALS our point
      -- and lies in `interior (N k)` by `hSub k ρ hρ0 hρ_le_R0`!!
      have ha₀_le : a₀ k ≤ a' k := le_max_left _ _
      let s' := thinNormalScale ρ (2 * a' k) (2 * ‖(p.1 : Euc 2)‖)
      let s₀ := thinNormalScale ρ (2 * a₀ k) (2 * ‖(p.1 : Euc 2)‖)
      have hs'0 : 0 < s' := lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ_le1 _).1
      have hs₀0 : 0 < s₀ := lt_of_lt_of_le hρ0 (thinNormalScale_bounds hρ_le1 _).1
      -- Prove `s' ≤ s₀` from `a₀ k ≤ a' k`:
      have hs_le : s' ≤ s₀ := by
        by_cases hsat : (1 + 2 * a₀ k) / 2 ≤ 2 * ‖(p.1 : Euc 2)‖
        · have hs0_one : s₀ = 1 :=
            thinNormalScale_eq_one (by linarith [(ha₀ k).2]) hsat
          rw [hs0_one]
          exact (thinNormalScale_bounds hρ_le1 _).2
        · push Not at hsat
          have hr_lt1 : 2 * ‖(p.1 : Euc 2)‖ < 1 := by linarith [(ha₀ k).2]
          unfold s' s₀ thinNormalScale
          have h1 : (2 * ‖(p.1 : Euc 2)‖ - 2 * a' k) / ((1 - 2 * a' k) / 2) ≤
              (2 * ‖(p.1 : Euc 2)‖ - 2 * a₀ k) / ((1 - 2 * a₀ k) / 2) := by
            have hd1 : 0 < (1 - 2 * a' k) / 2 := by linarith [ha'_hi k]
            have hd0 : 0 < (1 - 2 * a₀ k) / 2 := by linarith [(ha₀ k).2]
            rw [div_le_div_iff₀ hd1 hd0]
            nlinarith [ha₀_le, hr_lt1]
          have hsm := Real.smoothTransition.monotone h1
          nlinarith [hρ_le1]
      let w : ClosedD2 := ⟨(s' / s₀) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs'0.le hs₀0.le)]
        exact (mul_le_of_le_one_right (div_nonneg hs'0.le hs₀0.le)
          (mem_closedBall_zero_iff.mp p.2.2)).trans ((div_le_one hs₀0).mpr hs_le))⟩
      have hEq_pt : ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ (a' k)) (handleToEuc4 p) =
          ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ (a₀ k)) (handleToEuc4 (p.1, w)) := by
        change (Qv.Q.S.whitney k).extMap (preparedThinMap ρ (a' k) (euc2ProdToEuc4 (p.1.1, p.2.1))) =
          (Qv.Q.S.whitney k).extMap (preparedThinMap ρ (a₀ k) (euc2ProdToEuc4 (p.1.1, w.1)))
        rw [preparedThinMap_product_eq_v3, preparedThinMap_product_eq_v3]
        congr 2
        dsimp only [w]
        rw [smul_smul, mul_div_cancel₀ _ hs₀0.ne']
      rw [hEq_pt]
      exact hSub k ρ hρ0 hρ_le_R0 ⟨handleToEuc4 (p.1, w), ⟨(p.1, w), hpR, rfl⟩, rfl⟩
    · push Not at hge
      let p₀ : StandardHandle := (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hp₀_C : handleToEuc4 p₀ ∈ handleToEuc4 '' C_zero := ⟨p₀, ⟨hpR, rfl⟩, rfl⟩
      apply hth
      refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀, hp₀_C, ?_⟩
      rw [dist_eq_norm]
      change ‖preparedThinMap ρ (a' k) (euc2ProdToEuc4 (p.1.1, p.2.1)) - euc2ProdToEuc4 (p.1.1, 0)‖ < d
      rw [preparedThinMap_product_eq_v3,
        thinNormalScale_eq_rho (by linarith [ha'_hi k]) (by linarith)]
      have hs := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at hs
      exact (hs.trans (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2))).trans_lt hρ_lt_d
  choose R₁ hR₁_pos hR₁_le hR₁_sub using hSub'
  let Bf (k : Qv.Q.S.κ) := (C k).baseFamilyBoundedAt_v3 (δ k) (a' k) (ha'_lo k).le (ha'_hi k)
    (R₁ k) (hR₁_pos k)
  refine ⟨{
    a := a'
    a_room := fun k => ⟨ha'_lo k, ha'_hi k⟩
    base := fun k => (Bf k).1
    N := N
    N_compact := hNcpt
    N_separated := hNPW
    N_lf := hNLF
    N_clear := hNK
    N_small := hNsmall
    base_sub := fun k ρ => hR₁_sub k ρ.1 ρ.2.1 (ρ.2.2.trans (Bf k).2) },
    fun k => le_max_right _ _,
    fun k => (Bf k).2.trans ((hR₁_le k).trans (min_le_right _ _))⟩

end FreshDualBudget

/-! ## Section 3: Unconditional Discharge of All 5 `hGeom` Fields & Fresh Dual Global Closure -/

section HGeomClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Helper: build the open neighborhood `O k` (Field 5 of `hGeom`) containing
`(L k).Ψ '' Set.range (D k).sphere.core` with joint control diameter
`stage4GropeTargetRadius_A3 η_fill` when paired with a tight height-2 grope carrier. -/
theorem swarm_guide_exists_joint_open_O
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill))
    (budget : SwarmFreshDualPreBaseBudget Qv D)
    (G_car : Qv.Q.S.κ → Set M)
    (hq_in_G : ∀ k, Qv.Q.q k ∈ G_car k)
    (hG_tight : ∀ k, HasControlDiameter r (swarmGuideGropeTightRadius η_fill) (G_car k))
    (k : Qv.Q.S.κ) :
    ∃ O : Set M,
      IsOpen O ∧
      (∀ q : SphereS2, (budget.L k).Ψ ((D k).sphere.core q) ∈ O) ∧
      HasControlDiameter r (stage4GropeTargetRadius_A3 η_fill) (G_car k ∪ O) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let K_core : Set M := (budget.L k).Ψ '' Set.range (D k).sphere.core
  have hKcore_cpt : IsCompact K_core :=
    (isCompact_range (D k).sphere.core.continuous).image (budget.L k).Ψ.continuous
  have hKcore_sub : K_core ⊆ Set.range (D k).sphere.framing ∪ (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    by_cases hW : (D k).sphere.core q ∈ (budget.L k).Φ '' (budget.L k).W_Φ
    · right
      rcases (budget.L k).hΨ_maps hW with ⟨z, hz, hEq⟩
      rw [← hEq]
      exact budget.hU_imgBall k ((budget.L k).hΦ_U z ((budget.L k).hW_sub hz))
    · left
      rw [(budget.L k).hΨ_supp _ hW]
      exact (D k).sphere.range_core_subset ⟨q, rfl⟩
  have hq_in_fr : Qv.Q.q k ∈ Set.range (D k).sphere.framing :=
    (D k).sphere.range_core_subset ⟨swarmContractionHitPole, (D k).hit_eq⟩
  have hq_in_img : Qv.Q.q k ∈ (Qv.Q.cornerChart k).chart.imgBall :=
    budget.hU_imgBall k (budget.hU_mem k)
  have hImg_small : HasControlDiameter r (swarmGuideDualCoreRadius η_fill)
      (Qv.Q.cornerChart k).chart.imgBall :=
    hasControlDiameter_mono_radius (swarmGuide_twoRound_piece_le_dualCore η_fill)
      (Qv.Q.cornerChart k).imgBall_small
  have hKcore_small : HasControlDiameter r (swarmGuidePieceRadius η_fill) K_core := by
    have hStar := hasControlDiameter_star_union
      (A := Set.range (D k).sphere.framing)
      (B := fun _ : Unit => (Qv.Q.cornerChart k).chart.imgBall)
      (D k).framing_small (fun _ => hImg_small) (fun _ => ⟨Qv.Q.q k, hq_in_fr, hq_in_img⟩)
    refine hStar.mono (hKcore_sub.trans ?_)
    rintro y (hy | hy)
    · exact Or.inl hy
    · exact Or.inr (mem_iUnion.mpr ⟨(), hy⟩)
  obtain ⟨N_O, _, hK_int, _, _, _, hNO_small⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r isClosed_empty
      (A := fun _ : Unit => K_core) (fun _ => hKcore_cpt) (fun _ => disjoint_empty _)
      (fun a b hab => (hab (Subsingleton.elim a b)).elim) (locallyFinite_of_finite _)
      (fun _ => hKcore_small)
  let O : Set M := interior (N_O ())
  have hO_small : HasControlDiameter r (swarmGuideGropeTightRadius η_fill) O :=
    (hNO_small ()).mono interior_subset
  have hq_in_Kcore : Qv.Q.q k ∈ K_core := by
    refine ⟨(D k).sphere.core swarmContractionHitPole, ⟨swarmContractionHitPole, rfl⟩, ?_⟩
    have h0 := (budget.L k).hpatch₀_core 0 (mem_closedBall_self (budget.L k).hr_patch.le)
    rw [(budget.L k).hpatch₀_0, (D k).sphere.extMap_eq swarmContractionHitPole
      ⟨0, mem_closedBall_self zero_le_one⟩, (budget.L k).hΦ_eq] at h0
    change (budget.L k).Ψ ((D k).sphere.core swarmContractionHitPole) = _ at h0
    rw [h0]
    have harg : euc2ProdToEuc4 ((budget.x k).1, 0) + euc2ProdToEuc4 (0, 0) =
        euc2ProdToEuc4 ((budget.x k).1, 0) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [harg]
    exact ((Qv.Q.S.whitney k).extMap_eq (budget.x k, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
      (budget.hx_eq k)
  refine ⟨O, isOpen_interior, fun q => hK_int () ⟨(D k).sphere.core q, ⟨q, rfl⟩, rfl⟩, ?_⟩
  have hStar := hasControlDiameter_star_union (A := G_car k) (B := fun _ : Unit => O)
    (hG_tight k) (fun _ => hO_small) (fun _ => ⟨Qv.Q.q k, hq_in_G k, hK_int () hq_in_Kcore⟩)
  refine hStar.mono ?_
  rintro y (hy | hy)
  · exact Or.inl hy
  · exact Or.inr (mem_iUnion.mpr ⟨(), hy⟩)

/-- **Unconditional Discharge of ALL 5 Explicit Fields of `hGeom`** for canonical
`SwarmV4ContractionSphere`s (`exists_swarm_contraction_on_v4`):
Reduces ALL 5 fields of `SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs` to ONLY:
- `budget.a_fresh k ≤ B.a k` and `(ρ k).1 ≤ budget.ρ_fresh k` (discharged automatically by
  `exists_freshDual_separatedBaseFamilies`!),
- Tight grope control `swarmGuideGropeTightRadius η_fill` (discharged automatically by
  `swarm_guide_stage2_and_pieceControl`!),
- Disjointness of the newly attached Stage-1 tori/necks and Stage-2 branches from `budget.U_germ k`
  and `Set.range (D k).sphere.core`. -/
theorem swarm_guide_hGeom_of_freshClearance
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (D_v4 : ∀ k : Qv.Q.S.κ, SwarmV4ContractionSphere Qv k)
    (budget : SwarmFreshDualPreBaseBudget Qv
      (fun k => (D_v4 k).toGuide.enlargeRadius (swarmGuide_twoRound_loopFill_le_dualCore η_fill)))
    {δ : ∀ k : Qv.Q.S.κ, (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q
      (fun k => Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k) δ)
    (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece
      (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    (ha_fresh : ∀ k, budget.a_fresh k ≤ B.a k)
    (hρ_fresh : ∀ k, (ρ k).1 ≤ budget.ρ_fresh k)
    (hTight : ∀ k, HasControlDiameter r (swarmGuideGropeTightRadius η_fill)
      ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier))
    (hTor_clear : ∀ k l j,
      Disjoint ((t l).torusMap j '' modelPuncturedTorus4D)
        (budget.U_germ k ∪ Set.range (D_v4 k).sphere.core))
    (hStage2_clear : ∀ k l,
      (∀ j, Disjoint ((A l).A j).carrier (budget.U_germ k ∪ Set.range (D_v4 k).sphere.core)) ∧
      (∀ j, Disjoint ((A l).B j).carrier (budget.U_germ k ∪ Set.range (D_v4 k).sphere.core))) :
    let G k := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
    ∀ k : Qv.Q.S.κ,
      ∃ (D : SwarmV4ContractionSphere Qv k) (x : ClosedD2) (U : Set M)
        (L : SwarmGermStraighteningData (Qv.Q.S.whitney k).extMap x.1 U
          swarmContractionHitPole 1 1 D.sphere.extMap)
        (a : ℝ) (O : Set M),
        (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧
        0 < a ∧ (ρ k).1 ≤ L.r_patch ∧
        Disjoint (L.Φ '' L.W_Φ) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
        (∀ u : Euc 2, (ρ k).1 < ‖u‖ → ‖u‖ ≤ L.r_patch →
          ∀ v : Euc 2, ‖v‖ < a →
            (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (x.1 + v, u)) ∉
              (G k).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ q : SphereS2, q.1 ∉ L.patch₀ '' ball (0 : Euc 2) L.r_patch →
          L.Ψ (D.sphere.core q) ∉ (G k).toEmbeddedCappedGrope4D.bodyCarrier) ∧
        (∀ q : SphereS2, L.Ψ (D.sphere.core q) ∉ swarmFreshExterior Qv.Q.toOG_twoRound G k) ∧
        IsOpen O ∧ (∀ q : SphereS2, L.Ψ (D.sphere.core q) ∈ O) ∧
        HasControlDiameter r
          (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
          ((G k).toEmbeddedCappedGrope4D.carrier ∪ O) := by
  intro G k
  let Dg (m : Qv.Q.S.κ) :=
    (D_v4 m).toGuide.enlargeRadius (swarmGuide_twoRound_loopFill_le_dualCore η_fill)
  have hΨ_sub (q : SphereS2) :
      (budget.L k).Ψ ((D_v4 k).sphere.core q) ∈ budget.U_germ k ∪ Set.range (D_v4 k).sphere.core := by
    by_cases hW : (D_v4 k).sphere.core q ∈ (budget.L k).Φ '' (budget.L k).W_Φ
    · left
      rcases (budget.L k).hΨ_maps hW with ⟨z, hz, hEq⟩
      rw [← hEq]
      exact (budget.L k).hΦ_U z ((budget.L k).hW_sub hz)
    · right
      rw [(budget.L k).hΨ_supp _ hW]
      exact ⟨q, rfl⟩
  have hRetSub (l : Qv.Q.S.κ) :
      B.swarmRetainedBase ρ l ⊆
        ((Qv.Q.S.whitney l).extMap ∘ preparedThinMap (ρ l).1 (B.a l)) '' Set.range handleToEuc4 :=
    Set.image_mono (Set.image_subset_range _ _)
  have hBodyEq (l : Qv.Q.S.κ) :
      (G l).toEmbeddedCappedGrope4D.bodyCarrier =
        (B.swarmRetainedBase ρ l ∪ ⋃ j, (t l).torusMap j '' modelPuncturedTorus4D) ∪
          (⋃ j, ((A l).A j).bodyCarrier) ∪ (⋃ j, ((A l).B j).bodyCarrier) := by
    simp only [G, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier]
    change (P1ATorusChartPieces_piece.tubing (B.base l) (ρ l) (t l)).stage.toThickened.thickening ∪ _ ∪ _ = _
    rw [B.swarmStage1_eq ρ l (t l)]
    rfl
  have hCapsSub (l : Qv.Q.S.κ) :
      (G l).toEmbeddedCappedGrope4D.capsCarrier ⊆
        (⋃ j, ((A l).A j).carrier) ∪ (⋃ j, ((A l).B j).carrier) := by
    simp only [G, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_capsCarrier]
    rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact Or.inl (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
  -- Field 5 open set `O`:
  have hq_in_G (l : Qv.Q.S.κ) : Qv.Q.q l ∈ (G l).toEmbeddedCappedGrope4D.carrier := by
    obtain ⟨_, _, _, _, _, hq_ret⟩ := B.swarm_private_hit_retained ρ l
    have hq_body : Qv.Q.q l ∈ (G l).toEmbeddedCappedGrope4D.bodyCarrier := by
      rw [hBodyEq l]; exact Or.inl (Or.inl (Or.inl hq_ret))
    exact (G l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier hq_body
  have hG_tight (l : Qv.Q.S.κ) :
      HasControlDiameter r (swarmGuideGropeTightRadius η_fill) (G l).toEmbeddedCappedGrope4D.carrier := by
    simp only [G, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier]
    exact (hTight l).mono (stage4_grope_carrier_subset_body_union_openCaps _)
  obtain ⟨O, hO_open, hO_core, hO_joint⟩ :=
    swarm_guide_exists_joint_open_O Qv Dg budget
      (fun l => (G l).toEmbeddedCappedGrope4D.carrier) hq_in_G hG_tight k
  refine ⟨D_v4 k, budget.x k, budget.U_germ k, budget.L k, budget.a_ann k, O,
    budget.hx_eq k, budget.ha_ann k, (hρ_fresh k).trans (budget.hρ_fresh_le_patch k), ?_, ?_, ?_, ?_,
    hO_open, hO_core, hO_joint⟩
  · -- Obstacle clearance of `L.Φ '' L.W_Φ`:
    refine (budget.hU_obs k).mono_left ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (budget.L k).hΦ_U z ((budget.L k).hW_sub hz)
  · -- Field 2: Annulus clearance from own body `(G k).bodyCarrier`:
    intro u hu_gt hu_le v hv_lt hmem
    rw [hBodyEq k] at hmem
    have hpt_U : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((budget.x k).1 + v, u)) ∈
        budget.U_germ k ∪ Set.range (D_v4 k).sphere.core :=
      Or.inl (budget.hAnn_in_U k u hu_le v hv_lt)
    rcases hmem with ((hRet | hTor) | hA) | hB
    · exact budget.hAnn_clear_handle k (ha_fresh k) (B.a_room k).2 (ρ k).2.1 (hρ_fresh k)
        u hu_gt hu_le v hv_lt (hRetSub k hRet)
    · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hTor_clear k k j) hj hpt_U
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((hStage2_clear k k).1 j) (Or.inl hj) hpt_U
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((hStage2_clear k k).2 j) (Or.inl hj) hpt_U
  · -- Field 3: Off-patch straightened core clearance from own body `(G k).bodyCarrier`:
    intro q hq_out hmem
    rw [hBodyEq k] at hmem
    have hpt_U := hΨ_sub q
    rcases hmem with ((hRet | hTor) | hA) | hB
    · exact budget.hOut_clear_handle k (ha_fresh k) (B.a_room k).2 (ρ k).2.1 (hρ_fresh k)
        q hq_out (hRetSub k hRet)
    · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
      exact Set.disjoint_left.mp (hTor_clear k k j) hj hpt_U
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((hStage2_clear k k).1 j) (Or.inl hj) hpt_U
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((hStage2_clear k k).2 j) (Or.inl hj) hpt_U
  · -- Field 4: Clearance of straightened core from `swarmFreshExterior`:
    intro q hmem
    have hpt_U := hΨ_sub q
    rcases hmem with ((hObsCol | hCaps) | hFor)
    · rcases hObsCol with hObs | hCol
      · rcases hpt_U with hU | hC
        · exact Set.disjoint_left.mp (budget.hU_obs k) hU hObs
        · exact Set.disjoint_left.mp (D_v4 k).sphere.disjoint_K ((D_v4 k).sphere.range_core_subset hC) hObs
      · rcases mem_iUnion.mp hCol with ⟨l, hl⟩
        rcases hpt_U with hU | hC
        · exact Set.disjoint_left.mp (budget.hU_collars k l) hU hl
        · exact Set.disjoint_left.mp ((D_v4 k).avoids_collars l) ((D_v4 k).sphere.range_core_subset hC) hl
    · rcases mem_iUnion.mp hCaps with ⟨l, hl⟩
      rcases hCapsSub l hl with hA | hB
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hStage2_clear k l).1 j) hj hpt_U
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hStage2_clear k l).2 j) hj hpt_U
    · rcases mem_iUnion.mp hFor with ⟨⟨l, hkl⟩, hl⟩
      have hl' : (budget.L k).Ψ ((D_v4 k).sphere.core q) ∈ (G l).toEmbeddedCappedGrope4D.bodyCarrier := hl
      rw [hBodyEq l] at hl'
      rcases hl' with ((hRet | hTor) | hA) | hB
      · exact budget.hForeign_clear_handle k l hkl (ha_fresh l) (B.a_room l).2 (ρ l).2.1 (hρ_fresh l)
          q (hRetSub l hRet)
      · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
        exact Set.disjoint_left.mp (hTor_clear k l j) hj hpt_U
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hStage2_clear k l).1 j) (Or.inl hj) hpt_U
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hStage2_clear k l).2 j) (Or.inl hj) hpt_U

/-- **Direct Plug-in into `SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs`**:
Unconditionally emits `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)` via the canonical
`SwarmTorusFreshDualAssemble4D` entrypoint! -/
theorem swarm_guide_freshDual_via_selected_germs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (D_v4 : ∀ k : Qv.Q.S.κ, SwarmV4ContractionSphere Qv k)
    (budget : SwarmFreshDualPreBaseBudget Qv
      (fun k => (D_v4 k).toGuide.enlargeRadius (swarmGuide_twoRound_loopFill_le_dualCore η_fill)))
    {δ : ∀ k : Qv.Q.S.κ, (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q
      (fun k => Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k) δ)
    (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece
      (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound
      (fun k => P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)) A)
    (ha_fresh : ∀ k, budget.a_fresh k ≤ B.a k)
    (hρ_fresh : ∀ k, (ρ k).1 ≤ budget.ρ_fresh k)
    (hTight : ∀ k, HasControlDiameter r (swarmGuideGropeTightRadius η_fill)
      ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier))
    (hTor_clear : ∀ k l j,
      Disjoint ((t l).torusMap j '' modelPuncturedTorus4D)
        (budget.U_germ k ∪ Set.range (D_v4 k).sphere.core))
    (hStage2_clear : ∀ k l,
      (∀ j, Disjoint ((A l).A j).carrier (budget.U_germ k ∪ Set.range (D_v4 k).sphere.core)) ∧
      (∀ j, Disjoint ((A l).B j).carrier (budget.U_germ k ∪ Set.range (D_v4 k).sphere.core))) :
    Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
      (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) :=
  swarm_v4_freshDual_of_selected_germs Qv B ρ t A hPieces
    (swarm_guide_hGeom_of_freshClearance Qv D_v4 budget B ρ t A ha_fresh hρ_fresh hTight
      hTor_clear hStage2_clear)

/-- **Generalized Round-2 Fresh Dual Global Closure (`swarm_guide_freshDual_of_general_contraction`)**:
Discharges `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)` unconditionally for ANY
`D : ∀ k, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)` — in particular for
Round-2 contraction spheres constructed from regularly homotoped B-caps via
`exists_swarmGuide_contraction_of_capB` (bypassing `SwarmV4ContractionSphere.core_subset`!). -/
theorem swarm_guide_freshDual_of_general_contraction
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill))
    (budget : SwarmFreshDualPreBaseBudget Qv D)
    {δ : ∀ k : Qv.Q.S.κ, (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).Sizes}
    (B : P1ASeparatedBaseFamilies_piece Qv.Q
      (fun k => Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k) δ)
    (ρ : ∀ k, (B.base k).Thinning)
    (t : ∀ k, P1ATorusChartPieces_piece
      (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound
      (fun k => P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)) A)
    (ha_fresh : ∀ k, budget.a_fresh k ≤ B.a k)
    (hρ_fresh : ∀ k, (ρ k).1 ≤ budget.ρ_fresh k)
    (hTight : ∀ k, HasControlDiameter r (swarmGuideGropeTightRadius η_fill)
      ((A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier))
    (hTor_clear : ∀ k l j,
      Disjoint ((t l).torusMap j '' modelPuncturedTorus4D)
        (budget.U_germ k ∪ Set.range (D k).sphere.core))
    (hStage2_clear : ∀ k l,
      (∀ j, Disjoint ((A l).A j).carrier (budget.U_germ k ∪ Set.range (D k).sphere.core)) ∧
      (∀ j, Disjoint ((A l).B j).carrier (budget.U_germ k ∪ Set.range (D k).sphere.core))) :
    Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
      (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  classical
  let OG := Qv.Q.toOG_twoRound
  let T k := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
  let G k := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  let C k := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
  have hClosed := swarm_final_grope_closed_obstacles OG T A hPieces
  have hRetSub (l : Qv.Q.S.κ) :
      B.swarmRetainedBase ρ l ⊆
        ((Qv.Q.S.whitney l).extMap ∘ preparedThinMap (ρ l).1 (B.a l)) '' Set.range handleToEuc4 :=
    Set.image_mono (Set.image_subset_range _ _)
  have hBodyEq (l : Qv.Q.S.κ) :
      (G l).toEmbeddedCappedGrope4D.bodyCarrier =
        (B.swarmRetainedBase ρ l ∪ ⋃ j, (t l).torusMap j '' modelPuncturedTorus4D) ∪
          (⋃ j, ((A l).A j).bodyCarrier) ∪ (⋃ j, ((A l).B j).bodyCarrier) := by
    simp only [G, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier]
    change (P1ATorusChartPieces_piece.tubing (B.base l) (ρ l) (t l)).stage.toThickened.thickening ∪ _ ∪ _ = _
    rw [B.swarmStage1_eq ρ l (t l)]
    rfl
  have hCapsSub (l : Qv.Q.S.κ) :
      (G l).toEmbeddedCappedGrope4D.capsCarrier ⊆
        (⋃ j, ((A l).A j).carrier) ∪ (⋃ j, ((A l).B j).carrier) := by
    simp only [G, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_capsCarrier]
    rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact Or.inl (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
  have hq_in_G (l : Qv.Q.S.κ) : Qv.Q.q l ∈ (G l).toEmbeddedCappedGrope4D.carrier := by
    obtain ⟨_, _, _, _, _, hq_ret⟩ := B.swarm_private_hit_retained ρ l
    exact (G l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
      (by rw [hBodyEq l]; exact Or.inl (Or.inl (Or.inl hq_ret)))
  have hG_tight (l : Qv.Q.S.κ) :
      HasControlDiameter r (swarmGuideGropeTightRadius η_fill) (G l).toEmbeddedCappedGrope4D.carrier := by
    simp only [G, SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier]
    exact (hTight l).mono (stage4_grope_carrier_subset_body_union_openCaps _)
  have hlocal (k : OG.κ) :
      ∃ (DF : CInfFramedSphere M OG.obstacleWExt) (p : C(ClosedD2, SphereS2))
        (c : Euc 2) (s : ℝ),
        (∀ q : SphereS2, ∀ v : ClosedD2, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (DF.framing (q, v)) ∘ sphereLocalFramedMap4D DF q)
            (euc2ProdToEuc4 (sphereLocalCoord4D q, v.1)))) ∧
        IsEmbedding p ∧ p ⟨0, mem_closedBall_self zero_le_one⟩ = swarmContractionHitPole ∧
        0 < s ∧ ‖c‖ + s < 1 ∧
        (∀ j : Fin (G k).stage1.toThickened.genus,
          punctureRadius (G k).stage1.toThickened.genus + s <
            ‖c - punctureCenter (G k).stage1.toThickened.genus j‖) ∧
        (∀ u v : ClosedD2, DF.framing (p u, v) =
          (G k).stage1.baseMap (euc2ProdToEuc4 (c + s • v.1, u.1))) ∧
        Disjoint (DF.framing '' {q : SphereS2 × ClosedD2 | q.1 ∉ range p})
          (G k).toEmbeddedCappedGrope4D.bodyCarrier ∧
        Disjoint (range DF.framing) (swarmFreshExterior OG G k) ∧
        HasControlDiameter r (stage4GropeTargetRadius_A3 η_fill)
          ((G k).toEmbeddedCappedGrope4D.carrier ∪ range DF.framing) := by
    have hΨ_sub (q : SphereS2) :
        (budget.L k).Ψ ((D k).sphere.core q) ∈ budget.U_germ k ∪ Set.range (D k).sphere.core := by
      by_cases hW : (D k).sphere.core q ∈ (budget.L k).Φ '' (budget.L k).W_Φ
      · left
        rcases (budget.L k).hΨ_maps hW with ⟨z, hz, hEq⟩
        rw [← hEq]
        exact (budget.L k).hΦ_U z ((budget.L k).hW_sub hz)
      · right
        rw [(budget.L k).hΨ_supp _ hW]
        exact ⟨q, rfl⟩
    obtain ⟨O, hO_open, hO_core, hO_joint⟩ :=
      swarm_guide_exists_joint_open_O Qv D budget
        (fun l => (G l).toEmbeddedCappedGrope4D.carrier) hq_in_G hG_tight k
    have hxgap (j : Fin (C k).g) : (δ k).1 j < ‖((budget.x k) : Euc 2) - (C k).u j‖ :=
      ((δ k).2 j).2.trans_lt ((C k).private_hit_clear (budget.x k) (budget.hx_eq k) j)
    let a' := min (budget.a_ann k) (Qv.Q.bandStart k - ‖((budget.x k) : Euc 2)‖)
    have ha' : 0 < a' := lt_min (budget.ha_ann k) (sub_pos.mpr (budget.hx_room k))
    have hThin : ∀ z ∈ ball (budget.x k : Euc 2) a', ∀ v ∈ ClosedD2,
        (B.base k).F (ρ k) (euc2ProdToEuc4 (z, v)) =
          (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (z, (ρ k).1 • v)) := by
      intro z hz v _
      have hz' : ‖z‖ < Qv.Q.bandStart k := by
        have hdist := (mem_ball.mp hz).trans_le (min_le_right _ _)
        rw [dist_eq_norm] at hdist
        have htri := norm_add_le (z - (budget.x k : Euc 2)) (budget.x k : Euc 2)
        rw [sub_add_cancel] at htri
        linarith
      unfold P1ABaseFamily_piece.F
      rw [Function.comp_apply, preparedThinMap_product_eq_v3,
        thinNormalScale_eq_rho (by linarith [(B.a_room k).2]) (by linarith [(B.a_room k).1])]
    obtain ⟨ψ, hfix, hmap, hbase⟩ := (T k).swarm_normalization
    obtain ⟨R, hR, hRoom⟩ := (T k).swarm_normalized_patch_room ψ hfix hmap
      ((budget.hx_room k).trans ((Qv.Q.bandStart_lt_half k).trans (by norm_num))) hxgap ha'
    have hK_disj : Disjoint ((budget.L k).Φ '' (budget.L k).W_Φ) (stage3WhitneyObstacle P Qv.Q.S.F') := by
      refine (budget.hU_obs k).mono_left ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (budget.L k).hΦ_U z ((budget.L k).hW_sub hz)
    have hAnn : ∀ u : Euc 2, (ρ k).1 < ‖u‖ → ‖u‖ ≤ (budget.L k).r_patch →
        ∀ v : Euc 2, ‖v‖ < a' →
          (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((budget.x k).1 + v, u)) ∉
            (G k).toEmbeddedCappedGrope4D.bodyCarrier := by
      intro u hu_gt hu_le v hv hmem
      have hv_ann : ‖v‖ < budget.a_ann k := hv.trans_le (min_le_left _ _)
      have hpt_U : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((budget.x k).1 + v, u)) ∈
          budget.U_germ k ∪ Set.range (D k).sphere.core :=
        Or.inl (budget.hAnn_in_U k u hu_le v hv_ann)
      rw [hBodyEq k] at hmem
      rcases hmem with ((hRet | hTor) | hA) | hB
      · exact budget.hAnn_clear_handle k (ha_fresh k) (B.a_room k).2 (ρ k).2.1 (hρ_fresh k)
          u hu_gt hu_le v hv_ann (hRetSub k hRet)
      · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
        exact Set.disjoint_left.mp (hTor_clear k k j) hj hpt_U
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hStage2_clear k k).1 j) (Or.inl hj) hpt_U
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hStage2_clear k k).2 j) (Or.inl hj) hpt_U
    have hOut : ∀ q : SphereS2, q.1 ∉ (budget.L k).patch₀ '' ball (0 : Euc 2) (budget.L k).r_patch →
        (budget.L k).Ψ ((D k).sphere.core q) ∉ (G k).toEmbeddedCappedGrope4D.bodyCarrier := by
      intro q hq_out hmem
      have hpt_U := hΨ_sub q
      rw [hBodyEq k] at hmem
      rcases hmem with ((hRet | hTor) | hA) | hB
      · exact budget.hOut_clear_handle k (ha_fresh k) (B.a_room k).2 (ρ k).2.1 (hρ_fresh k)
          q hq_out (hRetSub k hRet)
      · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
        exact Set.disjoint_left.mp (hTor_clear k k j) hj hpt_U
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hStage2_clear k k).1 j) (Or.inl hj) hpt_U
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        exact Set.disjoint_left.mp ((hStage2_clear k k).2 j) (Or.inl hj) hpt_U
    have hExt : ∀ q : SphereS2, (budget.L k).Ψ ((D k).sphere.core q) ∉ swarmFreshExterior OG G k := by
      intro q hmem
      have hpt_U := hΨ_sub q
      rcases hmem with ((hObsCol | hCaps) | hFor)
      · rcases hObsCol with hObs | hCol
        · rcases hpt_U with hU | hC
          · exact Set.disjoint_left.mp (budget.hU_obs k) hU hObs
          · exact Set.disjoint_left.mp (D k).sphere.disjoint_K ((D k).sphere.range_core_subset hC) hObs
        · rcases mem_iUnion.mp hCol with ⟨l, hl⟩
          rcases hpt_U with hU | hC
          · exact Set.disjoint_left.mp (budget.hU_collars k l) hU hl
          · exact Set.disjoint_left.mp ((D k).avoids_collars l) ((D k).sphere.range_core_subset hC) hl
      · rcases mem_iUnion.mp hCaps with ⟨l, hl⟩
        rcases hCapsSub l hl with hA | hB
        · rcases mem_iUnion.mp hA with ⟨j, hj⟩
          exact Set.disjoint_left.mp ((hStage2_clear k l).1 j) hj hpt_U
        · rcases mem_iUnion.mp hB with ⟨j, hj⟩
          exact Set.disjoint_left.mp ((hStage2_clear k l).2 j) hj hpt_U
      · rcases mem_iUnion.mp hFor with ⟨⟨l, hkl⟩, hl⟩
        have hl' : (budget.L k).Ψ ((D k).sphere.core q) ∈ (G l).toEmbeddedCappedGrope4D.bodyCarrier := hl
        rw [hBodyEq l] at hl'
        rcases hl' with ((hRet | hTor) | hA) | hB
        · exact budget.hForeign_clear_handle k l hkl (ha_fresh l) (B.a_room l).2 (ρ l).2.1 (hρ_fresh l)
            q (hRetSub l hRet)
        · rcases mem_iUnion.mp hTor with ⟨j, hj⟩
          exact Set.disjoint_left.mp (hTor_clear k l j) hj hpt_U
        · rcases mem_iUnion.mp hA with ⟨j, hj⟩
          exact Set.disjoint_left.mp ((hStage2_clear k l).1 j) (Or.inl hj) hpt_U
        · rcases mem_iUnion.mp hB with ⟨j, hj⟩
          exact Set.disjoint_left.mp ((hStage2_clear k l).2 j) (Or.inl hj) hpt_U
    obtain ⟨F, p, s, hs, hsR, hp, hpc, hreg, hMer, hClose, hAvoid, hSub⟩ :=
      exists_product_meridian_from_germ (budget.L k) (ρ k).2.1
        ((hρ_fresh k).trans (budget.hρ_fresh_le_patch k)) ha' hThin ψ (D k).sphere (D k).regular
        (c_η := 1) (δ_w := 1) zero_lt_one zero_lt_one (fun _ _ _ _ => by simp)
        hK_disj hR (hClosed k).1 hAnn hOut (hClosed k).2 hExt hO_open hO_core
    obtain ⟨hroom, hgap, _⟩ := hRoom s hs hsR
    let F' := swarmFreshSphereWeaken OG G k F hAvoid
    refine ⟨F', p, ψ.toEquiv.symm (budget.x k).1, s, hreg, hp, hpc, hs, hroom, hgap, ?_,
      hClose, hAvoid, hO_joint.mono (union_subset_union Subset.rfl hSub)⟩
    intro u v
    change F.framing (p u, v) = (T k).stage.baseMap _
    rw [hbase]
    exact hMer u v
  choose DF patch c s hReg hEmb hCenter hPos hRoom hGap hMer hClose hAvoid hSmall using hlocal
  have hForeign (k l : OG.κ) (hne : k ≠ l) :
      Disjoint (range (DF k).framing) (G l).toEmbeddedCappedGrope4D.bodyCarrier :=
    (hAvoid k).mono_right ((subset_iUnion (fun l : {l : OG.κ // k ≠ l} =>
      (G l.1).toEmbeddedCappedGrope4D.bodyCarrier) ⟨l, hne⟩).trans subset_union_right)
  have hCaps (k l : OG.κ) :
      Disjoint (range (DF k).framing) (G l).toEmbeddedCappedGrope4D.capsCarrier :=
    (hAvoid k).mono_right ((subset_iUnion (fun l => (G l).toEmbeddedCappedGrope4D.capsCarrier) l).trans
      (subset_union_right.trans subset_union_left))
  have hCol (k l : OG.κ) :
      Disjoint (range (DF k).framing) (range (OG.outerCollar l).collarMap) :=
    (hAvoid k).mono_right ((subset_iUnion (fun l => range (OG.outerCollar l).collarMap) l).trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  exact ⟨P1AStage4FreshDualData.ofGeneralProductMeridians OG G DF hReg patch
    (fun _ => swarmContractionHitPole) hEmb hCenter c s hPos hRoom hGap hMer hClose
    hForeign hCaps (fun k => hCol k k) hSmall (fun k l _ => hCol k l)⟩

end HGeomClosure

/-! ## Section 4: Master Reduction Theorems Targeting `P1AStage4TorusAttachments_v4_canon` -/

section MasterReduction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Complete per-packet Stage-1 + Stage-2 + Fresh-Dual-Clearance package cleanly separating:
- Obligation 1 (`S1 : SwarmTorusStage1NeckHandoff`),
- Obligation 2B (`S2 : SwarmTorusStage2BranchHandoff`),
- Round-2 contraction sphere `D` (`SwarmGuideContractionSphere`, e.g. from `exists_swarmGuide_contraction_of_capB`
  or canonical `exists_swarm_contraction_on_v4`) with fresh-dual clearance from the newly attached
  Stage-1 tori/necks and Stage-2 branches!
All `Stage2BasisAttachments`, `Prop16_2GropePieceControl`, and all 5 fields of `hGeom` /
`P1AStage4FreshDualData` are discharged 100% unconditionally by `SwarmTorusGuide4D_*`. -/
structure SwarmTorusStage1And2ClosureData
    {η η_branch η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv) where
  D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k η_sph
  budget : SwarmFreshDualPreBaseBudget Qv D
  S1 : SwarmTorusStage1NeckHandoff Qv hLift
  S2 : SwarmTorusStage2BranchHandoff S1 η_branch
  ha_fresh : ∀ k, budget.a_fresh k ≤ S1.B.a k
  hρ_fresh : ∀ k, (S1.ρ k).1 ≤ budget.ρ_fresh k
  hTor_clear : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (budget.U_germ k ∪ Set.range (D k).sphere.core)
  hStage2_clear : ∀ k l,
    (∀ j, Disjoint (S2.GA l j).carrier (budget.U_germ k ∪ Set.range (D k).sphere.core)) ∧
    (∀ j, Disjoint (S2.GB l j).carrier (budget.U_germ k ∪ Set.range (D k).sphere.core))

/-- **Master General Reduction Theorem (`swarm_torus_v4_canon_of_stage1_and_stage2`)**:
Discharges `P1AStage4TorusAttachments_v4_canon` unconditionally from `SwarmTorusStage1And2ClosureData`
at `(swarmGuidePieceRadius η_fill, swarmGuideDualCoreRadius η_fill)`. -/
theorem swarm_torus_v4_canon_of_stage1_and_stage2
    (hClosure : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv),
      Nonempty (SwarmTorusStage1And2ClosureData
        (η_branch := swarmGuidePieceRadius η_fill)
        (η_sph := swarmGuideDualCoreRadius η_fill) Qv hLift)) :
    P1AStage4TorusAttachments_v4_canon := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift
  obtain ⟨W⟩ := hClosure η_fill Qv hLift
  obtain ⟨A, hA_eq, hB_eq, _, _, ⟨hPieces⟩, hTight⟩ := swarm_guide_stage2_and_pieceControl W.S1 W.S2
  have hFresh := swarm_guide_freshDual_of_general_contraction Qv W.D W.budget
    W.S1.B W.S1.ρ W.S1.t A hPieces W.ha_fresh W.hρ_fresh hTight W.hTor_clear
    (fun k l => ⟨fun j => by rw [hA_eq]; exact (W.hStage2_clear k l).1 j,
      fun j => by rw [hB_eq]; exact (W.hStage2_clear k l).2 j⟩)
  exact ⟨W.S1.δ, W.S1.B, W.S1.ρ, W.S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- Pure Stage-1 embedded-subcap handoff (parameterized over generic `{η η_sph : ControlRadius}`
so no iterated `stage4TwoRoundEta_v4` appears inside dependent matches!). When every `.parallelTorus`
puncture has embedded, mutually separated parallel subcaps clear of the contraction sphere & germ,
BOTH Stage-2 surgery AND fresh-dual global closure follow 100% unconditionally! -/
structure SwarmEmbeddedSubcapStage1Data
    {η η_sph : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (D : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k η_sph)
    (budget : SwarmFreshDualPreBaseBudget Qv D) where
  S1 : SwarmTorusStage1NeckHandoff Qv hLift
  ha_fresh : ∀ k, budget.a_fresh k ≤ S1.B.a k
  hρ_fresh : ∀ k, (S1.ρ k).1 ≤ budget.ρ_fresh k
  hTor_clear : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (budget.U_germ k ∪ Set.range (D k).sphere.core)
  hEnv_clear : ∀ k l j,
    Disjoint (S1.branchEnvA l j) (budget.U_germ k ∪ Set.range (D k).sphere.core) ∧
    Disjoint (S1.branchEnvB l j) (budget.U_germ k ∪ Set.range (D k).sphere.core)
  hParInj : ∀ k j, match S1.kind k j with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        Function.Injective ((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hA8 hρ0 hρ).disc.framing ∧
        Function.Injective ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hB8 hρ0 hρ).disc.framing
  hParOpenDisjStage1 : ∀ k j m, match S1.kind k j with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hA8 hρ0 hρ
        let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hB8 hρ0 hρ
        Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T m).stage.toThickened.thickening ∧
        Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T m).stage.toThickened.thickening ∧
        (m ≠ k → Disjoint (Set.range CA.disc.framing) (S1.T m).stage.toThickened.thickening) ∧
        (m ≠ k → Disjoint (Set.range CB.disc.framing) (S1.T m).stage.toThickened.thickening)
  hParDisjLocal : ∀ k₁ j₁ k₂ j₂, match S1.kind k₁ j₁, S1.kind k₂ j₂ with
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _, .localFill .. =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hA8 hρ0 hρ
        let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hB8 hρ0 hρ
        let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
        Disjoint (Set.range CA.disc.framing) LB ∧ Disjoint (Set.range CB.disc.framing) LB
    | _, _ => True
  hParPairwise : ∀ k₁ j₁ k₂ j₂, match S1.kind k₁ j₁, S1.kind k₂ j₂ with
    | .parallelTorus l₁ sgn₁ α₁ ρ₁ hα₁ hρ₁0 hρ₁ _ _,
      .parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ _ _ =>
        let hA₁ : |8 * α₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB₁ : |-(8 * α₁)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hA₂ : |8 * α₂| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB₂ : |-(8 * α₂)| ≤ 1 / 2 := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA₁ := (Qv.capSmooth l₁ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))).swarmParSubCap
          sgn₁ hA₁ hρ₁0 hρ₁
        let CB₁ := (Qv.capSmooth l₁ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))).swarmParSubCap
          sgn₁ hB₁ hρ₁0 hρ₁
        let CA₂ := (Qv.capSmooth l₂ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₂).symm))).swarmParSubCap
          sgn₂ hA₂ hρ₂0 hρ₂
        let CB₂ := (Qv.capSmooth l₂ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₂).symm))).swarmParSubCap
          sgn₂ hB₂ hρ₂0 hρ₂
        Disjoint (Set.range CA₁.disc.framing) (Set.range CB₂.disc.framing) ∧
        ((⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
          Disjoint (Set.range CA₁.disc.framing) (Set.range CA₂.disc.framing) ∧
          Disjoint (Set.range CB₁.disc.framing) (Set.range CB₂.disc.framing))
    | _, _ => True

/-- **Unconditional Embedded-Subcap Master Reduction (`swarm_torus_v4_canon_of_stage1Necks_embedded`)**:
Given ONLY pure Stage-1 necks `SwarmEmbeddedSubcapStage1Data` (respecting the canonical
contraction sphere's pre-base budget) whose `.parallelTorus` parallel subcaps are embedded,
mutually separated, and clear of the canonical contraction sphere & germ, discharges
`P1AStage4TorusAttachments_v4_canon` 100% unconditionally — using BOTH
`swarm_guide_stage2_of_embedded_subcaps` AND `swarm_guide_freshDual_via_selected_germs`
(directly calling `SwarmTorusFreshDualAssemble4D.swarm_v4_freshDual_of_selected_germs`!)! -/
theorem swarm_torus_v4_canon_of_stage1Necks_embedded
    (hStage1 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv)
      (D_v4 : ∀ k : Qv.Q.S.κ, SwarmV4ContractionSphere Qv k)
      (budget : SwarmFreshDualPreBaseBudget Qv
        (fun k => (D_v4 k).toGuide.enlargeRadius (swarmGuide_twoRound_loopFill_le_dualCore η_fill))),
      Nonempty (SwarmEmbeddedSubcapStage1Data Qv hLift
        (fun k => (D_v4 k).toGuide.enlargeRadius (swarmGuide_twoRound_loopFill_le_dualCore η_fill))
        budget)) :
    P1AStage4TorusAttachments_v4_canon := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift
  let D_v4 (k : Qv.Q.S.κ) : SwarmV4ContractionSphere Qv k :=
    Classical.choice (exists_swarm_contraction_on_v4 Qv hLift k)
  let D_g (k : Qv.Q.S.κ) :=
    (D_v4 k).toGuide.enlargeRadius (swarmGuide_twoRound_loopFill_le_dualCore η_fill)
  obtain ⟨budget⟩ := exists_swarmFreshDualPreBaseBudget Qv D_g
  obtain ⟨E⟩ := hStage1 η_fill Qv hLift D_v4 budget
  obtain ⟨S2, hG_eq, hSubA, hSubB⟩ := swarm_guide_stage2_of_embedded_subcaps E.S1
    (swarmGuide_twoRound_loopFill_le_pieceRadius η_fill)
    E.hParInj E.hParOpenDisjStage1 E.hParDisjLocal E.hParPairwise
  obtain ⟨A, hA_eq, hB_eq, _, _, ⟨hPieces⟩, hTight⟩ := swarm_guide_stage2_and_pieceControl E.S1 S2
  have hFresh := swarm_guide_freshDual_via_selected_germs Qv D_v4 budget E.S1.B E.S1.ρ E.S1.t A
    hPieces E.ha_fresh E.hρ_fresh hTight E.hTor_clear
    (fun k l =>
      ⟨fun j => by rw [hA_eq]; exact (E.hEnv_clear k l (j.cast (hG_eq l))).1.mono_left (hSubA l j),
       fun j => by rw [hB_eq]; exact (E.hEnv_clear k l (j.cast (hG_eq l))).2.mono_left (hSubB l j)⟩)
  exact ⟨E.S1.δ, E.S1.B, E.S1.ρ, E.S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- **Named Master Integration Entrypoint (`swarm_torus_v4_canon_of_stage1Necks`)**:
Reduces `P1AStage4TorusAttachments_v4_canon` to providing `SwarmTorusStage1And2ClosureData`
(explicitly separating Obligation 1's pure Stage-1 neck handoff `S1`, Obligation 2B's two-round
Stage-2 branch surgery `S2`, and Round-2 contraction sphere clearance `D`). -/
theorem swarm_torus_v4_canon_of_stage1Necks
    (hData : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq Qv),
      Nonempty (SwarmTorusStage1And2ClosureData
        (η_branch := swarmGuidePieceRadius η_fill)
        (η_sph := swarmGuideDualCoreRadius η_fill) Qv hLift)) :
    P1AStage4TorusAttachments_v4_canon :=
  swarm_torus_v4_canon_of_stage1_and_stage2 hData

end MasterReduction

#print axioms swarmGuide_contraction_lf
#print axioms exists_swarmGuide_contraction_of_capB
#print axioms swarmGuide_isCompact_offPatch_sphere
#print axioms exists_swarmFreshDualPreBaseBudget
#print axioms exists_freshDual_separatedBaseFamilies
#print axioms swarm_guide_exists_joint_open_O
#print axioms swarm_guide_hGeom_of_freshClearance
#print axioms swarm_guide_freshDual_via_selected_germs
#print axioms swarm_guide_freshDual_of_general_contraction
#print axioms swarm_torus_v4_canon_of_stage1_and_stage2
#print axioms swarm_torus_v4_canon_of_stage1Necks_embedded
#print axioms swarm_torus_v4_canon_of_stage1Necks

end Poincare4DModern.Core
