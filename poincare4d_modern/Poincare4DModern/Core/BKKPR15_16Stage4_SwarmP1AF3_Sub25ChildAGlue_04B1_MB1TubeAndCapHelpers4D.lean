import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_43_WideDirectCaps4D

/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 04B1: `M_B1` Tube Radius & Cap Assembly Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04B1_MB1TubeAndCapHelpers4D`)

Defines the Case-A wide `ChildA` cap bundle `Sub25ChildAGlueWideChildACaps`, derived exterior
clearances (`hOpenA_loc`, `hOpenA_ownCol`, `hOpenA_forCol`), the smooth cap constructor
`sub25ChildAGlue_buildCaseACap`, radial-rotation injectivity `sub25ChildAGlue_inner_radRot_inj`,
and the per-label `sep.M_B1` central normal-tube clearance theorem `sub25ChildAGlue_exists_MB1_tube_radius`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radius complete Case-A `ChildA` direct-cap package on a wide body `B`. -/
structure Sub25ChildAGlueWideChildACapsGen
    {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}
    (Good : ∀ {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}, SmoothCap4D b → Prop)
    (B : CdxUltra25WideBodyDataGen η_body GN) where
  CA : ∀ x (j : Fin (B.branch x).g), SmoothCap4D ((B.branch x).bA j)
  hFinA : ∀ x j, (CA x j).disc.doublePoints.Finite
  hGoodA : ∀ x j, Good (CA x j)
  hSub_MB1 : ∀ x j,
    Set.range (CA x j).disc.framing ⊆
      Set.range (sep.M_B1 (r2bChildATargetLabel sep (Sel.partner x ((B.branch x).puncEquiv j)).1)).disc.framing
  hOpenA_body : ∀ x j y,
    Disjoint ((CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (B.branch y).bodyEnv
  hOpenA_stage1 : ∀ x j l,
    Disjoint ((CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening
  hOpenA_ext : ∀ x j,
    Disjoint ((CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)

/-- Concrete `η_fill` alias for `Sub25ChildAGlueWideChildACapsGen`. -/
abbrev Sub25ChildAGlueWideChildACaps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterData W}
    (B : CdxUltra25WideBodyData GN) :=
  Sub25ChildAGlueWideChildACapsGen sep (fun {b} C => CdxUltra25TopCapGood (sep := sep) (b := b) C) B

lemma Sub25ChildAGlueWideChildACapsGen.hOpenA_loc
    {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}
    {Good : ∀ {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}, SmoothCap4D b → Prop}
    {B : CdxUltra25WideBodyDataGen η_body GN}
    (A : Sub25ChildAGlueWideChildACapsGen sep Good B)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g) :
    Disjoint ((A.CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (s2bLocalFillGropeUnion S1) := by
  refine (A.hOpenA_ext x j).mono_right fun z hz => ?_
  obtain ⟨⟨l, k⟩, hk⟩ := mem_iUnion.mp hz
  refine Or.inl (Or.inr (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨k, ?_⟩⟩))
  cases hkind : S1.kind l k with
  | parallelTorus => simp [hkind] at hk
  | localFill _ fill _ _ _ _ _ _ =>
    rw [hkind] at hk
    obtain ⟨_, ⟨p, hp, rfl⟩, heq⟩ := (union_subset fill.hGA_sub fill.hGB_sub) hk
    exact ⟨_, ⟨p, hp.1.le, rfl⟩, heq⟩

lemma Sub25ChildAGlueWideChildACapsGen.hOpenA_ownCol
    {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}
    {Good : ∀ {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}, SmoothCap4D b → Prop}
    {B : CdxUltra25WideBodyDataGen η_body GN}
    (A : Sub25ChildAGlueWideChildACapsGen sep Good B)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g) :
    Disjoint ((A.CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) :=
  (A.hOpenA_ext x j).mono_right (SwarmV5Close.v5cStage1ExtObstacle_ownCollar_sub S1 x.1)

lemma Sub25ChildAGlueWideChildACapsGen.hOpenA_forCol
    {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}
    {Good : ∀ {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}, SmoothCap4D b → Prop}
    {B : CdxUltra25WideBodyDataGen η_body GN}
    (A : Sub25ChildAGlueWideChildACapsGen sep Good B)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g)
    (l : Qv.Q.S.κ) (hl : l ≠ x.1) :
    Disjoint ((A.CA x j).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (Set.range (Qv.Q.S.outerCollar l).collarMap) :=
  (A.hOpenA_ext x j).mono_right (SwarmV5Close.v5cStage1ExtObstacle_foreignCollar_sub S1 hl.symm)

/-- Build the `C^∞` `SmoothCap4D ((B.branch x).bA j)` from `Sub25ChildAGlueCaseAModelTaperData`. -/
def sub25ChildAGlue_buildCaseACap
    {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}
    {B : CdxUltra25WideBodyDataGen η_body GN}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {j : Fin (B.branch x).g}
    {r_near δ_t δ_w : ℝ}
    (T : Sub25ChildAGlueCaseAModelTaperData sep B x j r_near δ_t δ_w)
    (hOpen_body : Disjoint
      ((fun q : StandardHandle =>
          (sep.M_B1 (r2bChildATargetLabel sep (Sel.partner x ((B.branch x).puncEquiv j)).1)).disc.extMap
            (T.F_cap (handleToEuc4 q))) '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      (B.branch x).bodyEnv) :
    SmoothCap4D ((B.branch x).bA j) := by
  let l_y := r2bChildATargetLabel sep (Sel.partner x ((B.branch x).puncEquiv j)).1
  let M_opp := sep.M_B1 l_y
  let extF : Euc4 → M := fun z => M_opp.disc.extMap (T.F_cap z)
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extF :=
    M_opp.disc.contMDiff_extMap.comp T.hF_cd.contMDiff
  have hF_std : ∀ q : StandardHandle, ∃ q' : StandardHandle, T.F_cap (handleToEuc4 q) = handleToEuc4 q' := by
    intro q; obtain ⟨h1, h2⟩ := T.hF_maps q
    exact ⟨(⟨euc4FstCLM (T.F_cap (handleToEuc4 q)), mem_closedBall_zero_iff.mpr h1⟩,
      ⟨euc4SndCLM (T.F_cap (handleToEuc4 q)), mem_closedBall_zero_iff.mpr h2⟩),
      (euc2ProdToEuc4_euc4ToEuc2Prod (T.F_cap (handleToEuc4 q))).symm⟩
  have hBij : ∀ q : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extF (handleToEuc4 q)) ∘ extF) (handleToEuc4 q)) := by
    intro q; obtain ⟨q', hq'⟩ := hF_std q
    have hdiff_F : DifferentiableAt ℝ T.F_cap (handleToEuc4 q) := T.hF_cd.contDiffAt.differentiableAt (by simp)
    have hdiff_M : DifferentiableAt ℝ
        (chartAt Euc4 (M_opp.disc.extMap (handleToEuc4 q')) ∘ M_opp.disc.extMap) (handleToEuc4 q') := by
      have hcdM : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ M_opp.disc.extMap (handleToEuc4 q') :=
        M_opp.disc.contMDiff_extMap.contMDiffAt
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (M_opp.disc.extMap (handleToEuc4 q'))) (M_opp.disc.extMap (handleToEuc4 q')) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp (handleToEuc4 q') hcdM).contDiffAt).differentiableAt (by simp)
    have heq_fn : chartAt Euc4 (extF (handleToEuc4 q)) ∘ extF =
        (chartAt Euc4 (M_opp.disc.extMap (handleToEuc4 q')) ∘ M_opp.disc.extMap) ∘ T.F_cap := by
      funext z; change chartAt Euc4 (M_opp.disc.extMap (T.F_cap (handleToEuc4 q))) (M_opp.disc.extMap (T.F_cap z)) = _
      rw [hq']; rfl
    rw [heq_fn, fderiv_comp (handleToEuc4 q) (hq'.symm ▸ hdiff_M) hdiff_F]
    have hM_bij : Function.Bijective (fderiv ℝ
        (chartAt Euc4 (M_opp.disc.extMap (handleToEuc4 q')) ∘ M_opp.disc.extMap) (T.F_cap (handleToEuc4 q))) := by
      rw [hq']; exact M_opp.bij_fderiv q'
    exact hM_bij.comp (T.hF_bij q)
  have hDisjK : Disjoint (Set.range fun q : StandardHandle => extF (handleToEuc4 q))
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
    refine M_opp.disc.disjoint_K.mono_left ?_
    rintro _ ⟨q, rfl⟩; obtain ⟨q', hq'⟩ := hF_std q
    exact ⟨q', by change M_opp.disc.framing q' = M_opp.disc.extMap (T.F_cap (handleToEuc4 q)); rw [hq', M_opp.disc.extMap_eq]⟩
  exact {
    disc := {
      framing := ⟨fun q => extF (handleToEuc4 q), hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun q => T.hF_bdy q
      disjoint_K := hDisjK
      locally_injective := locally_injective_of_bij_fderiv_disc hext_sm hBij
      extMap := extF
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl }
    bij_fderiv := hBij
    open_disj_bdy := hOpen_body.mono_right (by
      rw [(B.branch x).hBody_eq]; rintro _ ⟨q, rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, _, s2bCollarOutPt_mem_model false q, ((B.branch x).hbA_eq j q).symm⟩)) }

/-- Injectivity of the inner radial-profile + rotation map on `{‖u‖ ≤ 19/32}`. -/
lemma sub25ChildAGlue_inner_radRot_inj
    {ρ_rad : ℝ → ℝ} (hρ_id : ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 16 → ρ_rad t = t)
    (hρ_mono : StrictMonoOn ρ_rad (Set.Icc (0 : ℝ) (19 / 32)))
    (θ_rot : ℝ) {u₁ u₂ : Euc 2} (hu₁ : ‖u₁‖ ≤ 19 / 32) (hu₂ : ‖u₂‖ ≤ 19 / 32)
    (hEq : (if u₁ = 0 then (0 : Euc 2) else (ρ_rad ‖u₁‖ / ‖u₁‖) • rotAngle2D θ_rot u₁) =
      (if u₂ = 0 then (0 : Euc 2) else (ρ_rad ‖u₂‖ / ‖u₂‖) • rotAngle2D θ_rot u₂)) :
    u₁ = u₂ := by
  have hρ0 : ρ_rad 0 = 0 := hρ_id 0 le_rfl (by norm_num)
  have hρ_pos : ∀ {t : ℝ}, 0 < t → t ≤ 19 / 32 → 0 < ρ_rad t := fun ht0 htle => by
    rw [← hρ0]; exact hρ_mono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, htle⟩ ht0
  have hnorm_img : ∀ {u : Euc 2}, ‖u‖ ≤ 19 / 32 →
      ‖if u = 0 then (0 : Euc 2) else (ρ_rad ‖u‖ / ‖u‖) • rotAngle2D θ_rot u‖ = ρ_rad ‖u‖ := by
    intro u hu; by_cases h0 : u = 0
    · simp [h0, hρ0]
    · simp only [h0, ↓reduceIte]
      have hup : 0 < ‖u‖ := norm_pos_iff.mpr h0
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hρ_pos hup hu).le hup.le), norm_rotAngle2D,
        div_mul_cancel₀ _ hup.ne']
  have hnorm_eq : ‖u₁‖ = ‖u₂‖ :=
    hρ_mono.injOn ⟨norm_nonneg u₁, hu₁⟩ ⟨norm_nonneg u₂, hu₂⟩ (by rw [← hnorm_img hu₁, ← hnorm_img hu₂, hEq])
  by_cases h1 : u₁ = 0
  · subst h1; simp only [norm_zero] at hnorm_eq; exact (norm_eq_zero.mp hnorm_eq.symm).symm
  · have h2 : u₂ ≠ 0 := by intro h; subst h; rw [norm_zero] at hnorm_eq; exact h1 (norm_eq_zero.mp hnorm_eq)
    simp only [h1, h2, ↓reduceIte, hnorm_eq] at hEq
    have hrot := smul_right_injective _ (div_pos (hρ_pos (norm_pos_iff.mpr h2) hu₂) (norm_pos_iff.mpr h2)).ne' hEq
    simpa only [r2b_rotAngle2D_comp_neg] using congrArg (rotAngle2D (-θ_rot)) hrot

/-- Per-label Case-A (`sep.M_B1`) central normal-tube clearance radius directly on `B`. -/
lemma sub25ChildAGlue_exists_MB1_tube_radius
    {η η_cap η_pre2 η_sep η_tor η_branch η_arm η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterDataGen η_arm W}
    (B : CdxUltra25WideBodyDataGen η_body GN) :
    ∃ ρ_tube : Qv.Q.S.κ → ℝ, (∀ l, 0 < ρ_tube l ∧ ρ_tube l ≤ 1 / 25) ∧
      (∀ l, Disjoint ((sep.M_B1 l).disc.framing '' {q : StandardHandle | ‖(q.2 : Euc 2)‖ ≤ ρ_tube l})
        ((⋃ k, (S1.T k).stage.toThickened.thickening) ∪
         (⋃ k, SwarmV5Close.v5cStage1ExtObstacle S1 k) ∪
         (⋃ y, (B.branch y).bodyEnv))) ∧
      (∀ l, Disjoint ((sep.M_B1 l).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(q.2 : Euc 2)‖ ≤ ρ_tube l})
        (v0AllCapBdy Qv)) ∧
      (∀ l (u w : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 → ‖(w : Euc 2)‖ ≤ ρ_tube l → (w : Euc 2) 1 ≠ 0 →
        (sep.M_B1 l).disc.framing (u, w) ∉ ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let Z_loc : Set M := ⋃ k₂ : Qv.Q.S.κ, ⋃ j₂ : Fin (S1.C k₂).g,
    match S1.kind k₂ j₂ with
    | .localFill .. =>
        (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
    | .parallelTorus .. => ∅
  let Z_glob : Set M :=
    (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪ Z_loc ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
    (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (B.branch y).bodyEnv)
  have hZ1_cl : IsClosed (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
    (extra05E_stage1_thickening_lf S1).isClosed_iUnion fun l => (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  have hZloc_cl : IsClosed Z_loc := by
    have hF_cont (k₂ : Qv.Q.S.κ) : Continuous ((S1.B.base k₂).F (S1.ρ k₂)) := by
      have ha_room := S1.B.a_room k₂
      have ha_pos : 0 < S1.B.a k₂ := lt_trans (Qv.Q.bandStart_pos k₂) ha_room.1
      exact (Qv.Q.S.whitney k₂).contMDiff_extMap.continuous.comp
        ((contDiff_affDisc4DInv 0 2).comp ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp
          (contDiff_affDisc4D 0 2))).continuous
    have hPer_cpt (k₂ : Qv.Q.S.κ) (j₂ : Fin (S1.C k₂).g) : IsCompact (match S1.kind k₂ j₂ with
        | .localFill .. => (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
        | .parallelTorus .. => ∅) := by
      cases S1.kind k₂ j₂ with
      | parallelTorus => exact isCompact_empty
      | localFill =>
        exact ((isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
          continuous_const).isCompact.image isEmbedding_handleToEuc4.continuous).image (hF_cont k₂)
    have hSub_k (k₂ : Qv.Q.S.κ) :
        (⋃ j₂ : Fin (S1.C k₂).g, match S1.kind k₂ j₂ with
          | .localFill .. => (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂})
          | .parallelTorus .. => ∅) ⊆ Set.range (Qv.Q.S.whitney k₂).framing := by
      refine iUnion_subset fun j₂ => ?_
      cases S1.kind k₂ j₂ with
      | parallelTorus => exact empty_subset _
      | localFill =>
        rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
        let s : ℝ := thinNormalScale (S1.ρ k₂).1 (2 * S1.B.a k₂) (2 * ‖(p.1 : Euc 2)‖)
        have hρle1 : (S1.ρ k₂).1 ≤ 1 := (S1.ρ k₂).2.2.trans (S1.B.base k₂).ρmax_le
        have hs0 : 0 ≤ s := le_trans (S1.ρ k₂).2.1.le (thinNormalScale_bounds hρle1 _).1
        have hs1 : s ≤ 1 := (thinNormalScale_bounds hρle1 _).2
        let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩)
        refine ⟨q, ?_⟩
        change (Qv.Q.S.whitney k₂).framing q = (Qv.Q.S.whitney k₂).extMap (preparedThinMap (S1.ρ k₂).1 (S1.B.a k₂) (handleToEuc4 p))
        rw [← (Qv.Q.S.whitney k₂).extMap_eq q]; congr 1
        simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
          handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), q]
        congr 1; ext <;> simp [s, smul_smul]
    exact (Qv.Q.S.whitney_lf.subset hSub_k).isClosed_iUnion fun k₂ => (isCompact_iUnion (hPer_cpt k₂)).isClosed
  have hZglob_cl : IsClosed Z_glob :=
    ((hZ1_cl.union hZloc_cl).union (SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv)).union B.hBody_union_cl
  have hExt_sub : (⋃ k, (S1.T k).stage.toThickened.thickening) ∪
      (⋃ k, SwarmV5Close.v5cStage1ExtObstacle S1 k) ∪ (⋃ y, (B.branch y).bodyEnv) ⊆ Z_glob := by
    rintro pt ((hT | hExt) | hB)
    · exact Or.inl (Or.inl (Or.inl hT))
    · rcases mem_iUnion.mp hExt with ⟨k, (hFor | hLoc) | (hOwn | hForC)⟩
      · rcases mem_iUnion.mp hFor with ⟨l, hl⟩; exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l.1, hl⟩)))
      · rcases mem_iUnion.mp hLoc with ⟨k₂, hk₂⟩
        rcases mem_iUnion.mp hk₂ with ⟨j₂, hj₂⟩
        refine Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨j₂, ?_⟩⟩)))
        cases hk : S1.kind k₂ j₂ <;> simp only [hk] at hj₂ ⊢ <;> exact hj₂
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨k, Set.image_subset_range _ _ hOwn⟩))
      · rcases mem_iUnion.mp hForC with ⟨l, hl⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l.1, hl⟩))
    · exact Or.inr hB
  let K58 : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 5 / 8}
  have hK58_cpt : IsCompact K58 := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have hCore_glob (l : Qv.Q.S.κ) : Disjoint (Set.range (sep.M_B1 l).disc.core) Z_glob := by
    have hSub_ex : Set.range (sep.M_B1 l).disc.core ⊆ SwarmV5.swarmRound2ExactDualCore Qv l (sep.M_B1 l) := subset_union_right
    refine ((Disjoint.union_right
      (disjoint_iUnion_right.mpr fun k => by
        rw [S1.stage1_thickening_eq k]
        exact Disjoint.union_right ((sep.hM1_clear_retBase l k).symm.mono_left subset_union_right)
          (disjoint_iUnion_right.mpr fun j => (sep.hM1_clear_stage1Tor l k j).symm.mono_left (hSub_ex.trans subset_union_right)))
      (disjoint_iUnion_right.mpr fun k₂ => disjoint_iUnion_right.mpr fun j₂ => by
        cases hk : S1.kind k₂ j₂ with
        | parallelTorus => exact Set.disjoint_empty _
        | localFill =>
          exact (sep.hM1_clear_localFill_closed l k₂ j₂ (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])).symm.mono_left
            (hSub_ex.trans subset_union_right))).union_right
      (disjoint_iUnion_right.mpr fun k => sep.validMB1.hOuterCollarCore l k)).union_right
      (disjoint_iUnion_right.mpr fun y => ((B.branch y).hBody_clear_MA1_exact l).symm.mono_left (hSub_ex.trans subset_union_right))
  have hPer (l : Qv.Q.S.κ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 25 ∧
      Disjoint ((sep.M_B1 l).disc.framing '' {q : StandardHandle | ‖(q.2 : Euc 2)‖ ≤ ρ}) Z_glob ∧
      Disjoint ((sep.M_B1 l).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 5 / 8 ∧ ‖(q.2 : Euc 2)‖ ≤ ρ})
        (v0AllCapBdy Qv) ∧
      (∀ (u w : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 → ‖(w : Euc 2)‖ ≤ ρ → (w : Euc 2) 1 ≠ 0 →
        (sep.M_B1 l).disc.framing (u, w) ∉ ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    obtain ⟨ρ1, hρ1, _, h1⟩ := r2b_smoothCap_tube_disj_closed (sep.M_B1 l) isCompact_univ hZglob_cl
      (by simpa [Set.image_univ] using hCore_glob l)
    obtain ⟨ρ2, hρ2, _, h2⟩ := r2b_smoothCap_tube_disj_closed (sep.M_B1 l) hK58_cpt (v0AllCapBdy_isClosed Qv)
      (r2b_MB1_inner58_clear_capBdy sep l)
    obtain ⟨ρ3, hρ3, _, h3⟩ := r2b_MB1_innerHalf_nonzeroW1_clear_neckSlab Qv hLift
      hFull.cornerChart_imgBall_pairwise_disjoint hFull.cornerChart_lf sep l
    let ρ := min (min ρ1 ρ2) (min ρ3 (1 / 25))
    refine ⟨ρ, lt_min (lt_min hρ1 hρ2) (lt_min hρ3 (by norm_num)), (min_le_right _ _).trans (min_le_right _ _), ?_, ?_,
      fun u w hu hw hw1 => h3 u w hu (hw.trans ((min_le_right _ _).trans (min_le_left _ _))) hw1⟩
    · refine h1.mono_left (Set.image_mono fun q hq => ?_)
      exact ⟨trivial, hq.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    · refine h2.mono_left (Set.image_mono fun q hq => ?_)
      exact ⟨hq.1, hq.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  choose ρ_tube hρ0 hρle hGlob hBdy hNS using hPer
  exact ⟨ρ_tube, fun l => ⟨hρ0 l, hρle l⟩, fun l => (hGlob l).mono_right hExt_sub, hBdy, hNS⟩

#print axioms Poincare4DModern.Core.sub25ChildAGlue_inner_radRot_inj
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_MB1_tube_radius

end Poincare4DModern.Core
