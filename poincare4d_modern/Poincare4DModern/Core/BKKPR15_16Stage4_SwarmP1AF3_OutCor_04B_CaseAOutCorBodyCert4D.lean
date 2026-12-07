import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04B0_TightWidePlan4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGN4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_WideBodyData4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedLongitude4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_CaseAGenericFromBCores4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_InitialNoHitClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_WideMeridianExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_04B`: Certified Case-A Exterior-Corridor Body & Concrete Child Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_04B_CaseAOutCorBodyCert4D`)

Bridges `OutCor_04B0` (`outCor_exists_wideGlobalPlan_tight_*`) and the wide Case-A body pipeline
(`CdxUltra25_27..36`, `CdxUltra25_35Child`, `CdxUltra25_WideMeridianExit4D`) directly to the
non-vacuous concrete-body interface `Sub25SealOutCorBodyCert` (`sub25SealOutCorSpec`) of
`Sub25Seal_01_ConcreteSub25Assembly4D` and `Frontier_Swarm_V11`:

1. **Concrete Certified Case-A Body (`OutCorCaseAConcreteShellWitnessGen`,
   `OutCorCaseABodyCertWithMarginGen`, `outCor_literal_wide_body_with_cert_and_witness`,
   `outCor_exists_caseA_outCorCertifiedBody_limitClear`,
   `outCor_exists_caseA_outCorCertifiedBody_closedLoc`,
   `outCor_exists_outCorCertifiedBody_of_initial_B_cores_closedLoc`)**:
   produces a literal `Body : Extra05ESub25BodyData G` together with BOTH
   - `Sub25SealOutCorBodyCert Body` (`hBody_union_cl`, anti-Obstruction-18 `hBA_sub_Mopp`,
     injective Voronoi charts `V_inj`, and control-diameter neighborhoods `U_mer`), AND
   - `OutCorCaseAConcreteShellWitness b Body` (exact Case-A `bA`/`bB` formulas in both
     `s2bShellPinched false` and `cdxUltra25_widePinchedA`, sharp bounds `0 < τ`, `|τ| ≤ 1/32`,
     `|φ| ≤ 1/64`, `|s| ≤ 1/64`, `|τ| + (5/4) * ε_t1 ≤ 1/16`, `ε_s < b t`, and full open-domain
     regularity/injectivity/clearances/budgets).
2. **Framed Meridian Exit Corollary (`outCor_caseA_concreteBody_framed_meridian_exit`)**:
   extracts an injective continuous framed `ChildB` exit collar `H : C(unitInterval × attachingRegion, M)`
   on every puncture of any `OutCorCaseAConcreteShellWitnessGen`-certified body.
3. **Non-Vacuous Round-1 & `V0Sub2_5_Stage2GropeResolution_V3` Bridges**:
   replaces the disproved unrestricted `∀ Body` child factories in `CdxUltra25_34` (ruled out by
   `CdxUltra25_35Child_GuardedFactoryScope4D`) with the concrete `Sub25SealConcreteChildAFactory
   sub25SealOutCorSpec` / `Sub25SealConcreteChildBFactory sub25SealOutCorSpec` factories (and even
   sharper concrete shell-witness child builders), keeping all remaining hypotheses explicit.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Generic Concrete Case-A Shell Witness & Framed Meridian Exit -/

section GenericWitness

variable {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- Generic concrete wide Case-A shell witness for a literal Stage-2 body `Body`, exposing every
geometric parameter needed simultaneously by `ChildA` (`Cdx25P1_16B..19`) and `ChildB`
(`CdxUltra25_WideMeridianExit4D`, `Cdx25B_33`). Parameterized over abstract control radii so
structure elaboration is instantaneous. -/
structure OutCorCaseAConcreteShellWitnessGen
    (η_branch : ControlRadius)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (Body : Extra05ESub25BodyData G) where
  hCaseA_target : ∀ x (j : Fin (Body.branch x).genus),
    ((Body.branch x).target j).2.1.isRight = false
  τ : ∀ x, Fin (Body.branch x).genus → ℝ
  φ : ∀ x, Fin (Body.branch x).genus → ℝ
  s : ∀ x, Fin (Body.branch x).genus → ℝ
  ε_s : ∀ x, Fin (Body.branch x).genus → ℝ
  ε_t0 : ∀ x, Fin (Body.branch x).genus → ℝ
  ε_t1 : ∀ x, Fin (Body.branch x).genus → ℝ
  sgn : ∀ x, Fin (Body.branch x).genus → Bool
  hp_params : ∀ x j, S2BShellParams (τ x j) (φ x j) (s x j) (ε_s x j) (ε_t0 x j) (ε_t1 x j)
  hτ_pos : ∀ x j, 0 < τ x j
  hτ_tight : ∀ x j, |τ x j| ≤ 1 / 32
  hφ_tight : ∀ x j, |φ x j| ≤ 1 / 64
  hs_tight : ∀ x j, |s x j| ≤ 1 / 64
  htilt : ∀ x j, |τ x j| + (5 / 4 : ℝ) * ε_t1 x j ≤ 1 / 16
  hmargin : ∀ x j, ε_s x j < b (s2bParBranchTorusIdx ((Body.branch x).target j))
  hbA_wide : ∀ x j (q : attachingRegion),
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    ((Body.branch x).bA j).map q =
      (S1.t t.1).torusMap t.2.1
        (cdxUltra25_widePinchedA (τ x j) (φ x j) (s x j) (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j)
          (torusBasisAMap q))
  hbA_old : ∀ x j (q : attachingRegion),
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    ((Body.branch x).bA j).map q =
      (S1.t t.1).torusMap t.2.1
        (s2bShellPinched false (τ x j) (φ x j) (s x j) (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j)
          (torusBasisAMap q))
  hbB_wide : ∀ x j (q : attachingRegion),
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    ((Body.branch x).bB j).map q =
      (S1.t t.1).torusMap t.2.1
        (cdxUltra25_widePinchedA (τ x j) (φ x j) (s x j) (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j)
          (torusBasisBMap q))
  hF_regular : ∀ x j,
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    let F := (S1.t t.1).torusMap t.2.1 ∘
      cdxUltra25_widePinchedA (τ x j) (φ x j) (s x j) (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j)
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F swarmParTorusOpenDom ∧
    (∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
    Set.InjOn F swarmParTorusOpenDom ∧
    Disjoint (F '' swarmParTorusOpenDom)
      (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
        cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    HasControlDiameter r η (F '' swarmParTorusOpenDom) ∧
    HasControlDiameter r η_branch (F '' swarmParTorusOpenDom)
  hF_clear_ext : ∀ x j,
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    let F := (S1.t t.1).torusMap t.2.1 ∘
      cdxUltra25_widePinchedA (τ x j) (φ x j) (s x j) (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j)
    Disjoint (F '' swarmParTorusOpenDom) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)

/-- Combined concrete certificate pairing `Sub25SealOutCorBodyCert Body` (for `Sub25Seal_01` /
`Frontier_Swarm_V11`) with the exact Case-A shell witness `OutCorCaseAConcreteShellWitnessGen`. -/
structure OutCorCaseABodyCertWithMarginGen
    (η_branch : ControlRadius)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (Body : Extra05ESub25BodyData G) where
  cert : Sub25SealOutCorBodyCert Body
  shell : OutCorCaseAConcreteShellWitnessGen η_branch b Body

/-- Every puncture of an `OutCorCaseAConcreteShellWitnessGen`-certified body automatically admits
an injective continuous framed `ChildB` meridian exit collar starting on `((Body.branch x).bB j).map`,
clearing its own closed wide shell, `v6StepDKbB Qv`, all Stage-1 thickenings,
`cdxUltra25_fixedShellObs`, and `v5cStage1ExtObstacle`, with both `η` and `η_branch` control
diameters. -/
theorem outCor_caseA_concreteBody_framed_meridian_exit
    {η_branch : ControlRadius}
    {b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    {Body : Extra05ESub25BodyData G}
    (W : OutCorCaseAConcreteShellWitnessGen η_branch b Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 16) :
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    let F := (S1.t t.1).torusMap t.2.1 ∘
      cdxUltra25_widePinchedA (W.τ x j) (W.φ x j) (W.s x j)
        (W.ε_s x j) (W.ε_t0 x j) (W.ε_t1 x j) (W.sgn x j)
    let Z := (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
      cdxUltra25_fixedShellObs sep t.1 t.2.1) ∪ SwarmV5Close.v5cStage1ExtObstacle S1 x.1
    ∃ H : C(unitInterval × attachingRegion, M),
      Function.Injective H ∧
      (∀ p, H p = F (cdxUltra25_wideExitRawFramed d p)) ∧
      (∀ q : attachingRegion, H (0, q) = ((Body.branch x).bB j).map q) ∧
      (∀ p : unitInterval × attachingRegion, 0 < (p.1 : ℝ) →
        H p ∉ F '' swarmFullThickTorus4D ∧ H p ∉ Z) ∧
      HasControlDiameter r η (Set.range H) ∧
      HasControlDiameter r η_branch (Set.range H) := by
  dsimp only
  have hreg := W.hF_regular x j
  exact cdxUltra25_lifted_wide_framed_exit _
    hreg.1.continuousOn hreg.2.2.1 (fun q => (W.hbB_wide x j q).symm) _
    (Disjoint.union_right hreg.2.2.2.1 (W.hF_clear_ext x j))
    η η_branch hreg.2.2.2.2.1 hreg.2.2.2.2.2 hd0 hd

end GenericWitness

/-! ## Section 2: Canonical Certified Case-A Exterior-Corridor Bodies -/

section CanonicalCertifiedBody

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- Canonical Case-A shell witness instantiated at `η_branch = SwarmV5.swarmGuidePieceRadius η_fill`. -/
abbrev OutCorCaseAConcreteShellWitness
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (Body : Extra05ESub25BodyData G) :=
  OutCorCaseAConcreteShellWitnessGen (SwarmV5.swarmGuidePieceRadius η_fill) b Body

/-- Canonical paired certificate (`Sub25SealOutCorBodyCert` + `OutCorCaseAConcreteShellWitness`). -/
abbrev OutCorCaseABodyCertWithMargin
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ)
    (Body : Extra05ESub25BodyData G) :=
  OutCorCaseABodyCertWithMarginGen (SwarmV5.swarmGuidePieceRadius η_fill) b Body

/-- From a tight wide global plan `W` + glued necks `GN` + wide body `B`, constructs a literal
`Body : Extra05ESub25BodyData G` simultaneously carrying `Sub25SealOutCorBodyCert Body` and
`OutCorCaseAConcreteShellWitness b Body`. -/
theorem outCor_literal_wide_body_with_cert_and_witness
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterData W}
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hTight : OutCorTightShellBounds W.old)
    {b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (hMargin : ∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1))
    (hOuterExt : ∀ p s, Disjoint (cdxUltra25_widePlanTEnd W.old p s '' swarmParTorusOpenDom)
      (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1))
    (B : CdxUltra25WideBodyData GN) :
    ∃ Body : Extra05ESub25BodyData G,
      Nonempty (OutCorCaseABodyCertWithMargin b Body) := by
  classical
  have hOuter : ∀ p : S2BPuncIdx Sel,
      Disjoint (GN.outerShell p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    fun p => (hOuterExt p (GN.glued p).sgnV1).mono_left
      ((GN.hOuter_sub_shell p).trans (Set.image_mono swarmFullThickTorus4D_subset_openDom))
  obtain ⟨Body, hEnv, f, hF⟩ := cdxUltra25_literal_wide_body_with_longitude_contained
    hCaseA hOuter B hTight.hτ_tight hTight.hs_tight
  have hBodyCl : IsClosed (⋃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch x).bodyEnv) := by
    have heq : (⋃ x, (Body.branch x).bodyEnv) = ⋃ x, (B.branch x).bodyEnv :=
      congrArg (fun g : _ → Set M => ⋃ x, g x) (funext hEnv)
    rw [heq]
    exact B.hBody_union_cl
  have hSmall (l : Qv.Q.S.κ) :
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T l).stage.toThickened.thickening :=
    hasControlDiameter_mono_radius (extra05E_capSep_twoRoundEta_le η_fill) (S1.stage1_small_capSep l)
  have hU (l : Qv.Q.S.κ) :=
    s2b_exists_open_nhd_controlDiam P.continuous_r (S1.T l).stage.toThickened.isCompact_thickening (hSmall l)
  choose U hUo hUsub hUsmall using hU
  let pOf (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :
      S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv (f x j)⟩
  have htarget_eq (x) (j : Fin (Body.branch x).genus) :
      (Body.branch x).target j = (Sel.partner (pOf x j).1 (pOf x j).2).1 := (hF x j).2.2.1
  have ht_eq (x) (j : Fin (Body.branch x).genus) :
      s2bParBranchTorusIdx ((Body.branch x).target j) =
        s2bParBranchTorusIdx (Sel.partner (pOf x j).1 (pOf x j).2).1 :=
    congrArg s2bParBranchTorusIdx (htarget_eq x j)
  let cert : Sub25SealOutCorBodyCert Body := {
    hBody_union_cl := hBodyCl
    hBA_sub_Mopp := by
      intro x j
      dsimp only
      rw [r2bChildAMOppCap_range_eq, (hF x j).2.2.2.1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hF x j).2.2.2.2
    V_inj := V.V_inj
    hVinj_open := V.hVinj_open
    hMod_Vinj := V.hMod_Vinj
    hVinj_dom := V.hVinj_dom
    hVinj_inj := V.hVinj_inj
    U_mer := fun x j => U (s2bParBranchTorusIdx ((Body.branch x).target j)).1
    hUmer_open := fun x j => hUo _
    hUmer_small := fun x j => hUsmall _
    hUmer_stage1 := fun x j => hUsub _
  }
  let shell : OutCorCaseAConcreteShellWitness b Body := {
    hCaseA_target := fun x j => (hF x j).2.2.2.1
    τ := fun x j => W.old.τ_star (pOf x j)
    φ := fun x j => W.old.φ_star (pOf x j)
    s := fun x j => W.old.s_star (pOf x j)
    ε_s := fun x j => W.old.ε_s (pOf x j)
    ε_t0 := fun x j => W.old.ε_t0 (pOf x j)
    ε_t1 := fun x j => W.old.ε_t1 (pOf x j)
    sgn := fun x j => (GN.glued (pOf x j)).sgnV1
    hp_params := fun x j => W.old.hp_params (pOf x j)
    hτ_pos := fun x j => hTight.hτ_pos (pOf x j)
    hτ_tight := fun x j => hTight.hτ_tight (pOf x j)
    hφ_tight := fun x j => hTight.hφ_tight (pOf x j)
    hs_tight := fun x j => hTight.hs_tight (pOf x j)
    htilt := fun x j => hTight.htilt (pOf x j)
    hmargin := fun x j => by rw [ht_eq x j]; exact hMargin (pOf x j)
    hbA_wide := fun x j q => by
      dsimp only
      rw [(hF x j).1, (B.branch x).hbA_eq (f x j) q]
      have hρ := ((B.branch x).hρx_le (f x j)).trans (GN.hρcap_le_max (pOf x j))
      have h1 := (GN.glued (pOf x j)).hbasisA_eq (B.branch x).hρx0 hρ q
      change (GN.glued (pOf x j)).torusMap (B.branch x).ρ_x (torusBasisAMap q) = _
      rw [h1, ht_eq x j]
      rfl
    hbA_old := fun x j q => by
      dsimp only
      rw [(hF x j).1, (B.branch x).hbA_eq (f x j) q]
      have h1 := cdxUltra25_wideGlued_basisA_old_eq W GN (pOf x j) (hCaseA (pOf x j))
        (B.branch x).hρx0 ((B.branch x).hρx_le (f x j)) q
      change (GN.glued (pOf x j)).torusMap (B.branch x).ρ_x (torusBasisAMap q) = _
      rw [h1, ht_eq x j]
      unfold s2bPlanTEnd
      simp only [hCaseA (pOf x j)]
    hbB_wide := fun x j q => by
      dsimp only
      rw [(hF x j).2.1, (B.branch x).hbB_eq (f x j) q]
      have hρ := ((B.branch x).hρx_le (f x j)).trans (GN.hρcap_le_max (pOf x j))
      have h1 := (GN.glued (pOf x j)).hbasisB_eq (B.branch x).hρx0 hρ q
      change (GN.glued (pOf x j)).torusMap (B.branch x).ρ_x (torusBasisBMap q) = _
      rw [h1, ht_eq x j]
      rfl
    hF_regular := fun x j => by
      dsimp only
      rw [ht_eq x j]
      exact W.regular (pOf x j) (GN.glued (pOf x j)).sgnV1
    hF_clear_ext := fun x j => by
      dsimp only
      rw [ht_eq x j]
      exact hOuterExt (pOf x j) (GN.glued (pOf x j)).sgnV1
  }
  exact ⟨Body, ⟨{ cert := cert, shell := shell }⟩⟩

/-- End-to-end concrete certified Case-A body existence under the compact unit-normal limit guard
`cdxUltra25_selectedLimitClear Sel` and an arbitrary positive torus-indexed ceiling `b`. -/
theorem outCor_exists_caseA_outCorCertifiedBody_limitClear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ Body : Extra05ESub25BodyData G,
      Nonempty (OutCorCaseABodyCertWithMargin b Body) := by
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B, _, hρB_cl, hρB_disj⟩ :=
    s2b_exists_bB_thin_rho Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hClear
  obtain ⟨W, hTight, hMargin, hOuterExt⟩ :=
    outCor_exists_wideGlobalPlan_tight_limitClear (Sel := Sel) (V := V) hFull hCr hClear hExt
      hGuard hCaseA hρB_cl hρB_disj b hb
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨B⟩ := cdxUltra25_exists_wideBodyData Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    hFull hCr outCaps S1 hClear hExt sep G Sel V hρB_cl hρB_disj W GN hCaseA
  exact outCor_literal_wide_body_with_cert_and_witness hCaseA hTight hMargin hOuterExt B

/-- End-to-end concrete certified Case-A body existence under `V0Stage1ClosedLocalFillClear S1`
and an arbitrary positive torus-indexed ceiling `b`. -/
theorem outCor_exists_caseA_outCorCertifiedBody_closedLoc
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ Body : Extra05ESub25BodyData G,
      Nonempty (OutCorCaseABodyCertWithMargin b Body) :=
  outCor_exists_caseA_outCorCertifiedBody_limitClear hFull hCr hClear hExt Sel
    (cdxUltra25_selectedLimitClear_of_closedLoc hClosed) hCaseA b hb

end CanonicalCertifiedBody

/-! ## Section 3: Non-Vacuous Concrete Round-1 & `Sub2.5` Bridges (Replacing Universal Child Factories) -/

section ConcreteRound1Bridges

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- Under initial B-core collective injectivity and `V0Stage1ClosedLocalFillClear S1`, produces a
preferred generic cap family `G`, an all-Case-A selection `Sel`, and a literal `Body` carrying BOTH
`Sub25SealOutCorBodyCert Body` AND `OutCorCaseAConcreteShellWitness b Body` for any positive
torus-indexed ceiling `b`. -/
theorem outCor_exists_outCorCertifiedBody_of_initial_B_cores_closedLoc
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (hB_core : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v))
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
      ∃ Sel : Extra05EPunctureSelection G,
        (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
        ∃ Body : Extra05ESub25BodyData G,
          Nonempty (OutCorCaseABodyCertWithMargin b Body) := by
  obtain ⟨G, Sel, hA⟩ := cdxUltra25_exists_generic_caseA_of_initial_B_cores hFull hB_core
  have hCaseA (p : S2BPuncIdx Sel) := hA p.1 p.2
  obtain ⟨Body, hCert⟩ := outCor_exists_caseA_outCorCertifiedBody_closedLoc hFull subset_union_right
    hClear.1 hClear.2.1 hClosed Sel hCaseA b hb
  exact ⟨G, Sel, hCaseA, Body, hCert⟩

/-- Non-vacuous Round-1 closure from Case-A selection + compact unit-normal limit guard
`cdxUltra25_selectedLimitClear Sel` + the concrete `sub25SealOutCorSpec` child factories
(Slots 3 & 4 of `Frontier_Swarm_V11`, immune to `CdxUltra25_35Child_GuardedFactoryScope4D`). -/
theorem outCor_round1_of_caseA_limitClear_and_outCorChildren
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hChildA : Sub25SealConcreteChildAFactory sub25SealOutCorSpec)
    (hChildB : Sub25SealConcreteChildBFactory sub25SealOutCorSpec) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨Body, ⟨hBoth⟩⟩ := outCor_exists_caseA_outCorCertifiedBody_limitClear hFull subset_union_right
    hClear.1 hClear.2.1 Sel hGuard hCaseA (fun _ => 1) (fun _ => one_pos)
  obtain ⟨chA⟩ := hChildA η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body hBoth.cert
  obtain ⟨chB⟩ := hChildB η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body hBoth.cert
  exact cdx25B_round1_of_joint_data probe hClear.1 Body chA chB

/-- Non-vacuous replacement of `CdxUltra25_34.cdxUltra25_round1_of_initial_B_cores_closedLoc_children`:
replaces the disproved unrestricted `∀ Body` child factories with the concrete `sub25SealOutCorSpec`
`ChildA` & `ChildB` factories. -/
theorem outCor_round1_of_initial_B_cores_closedLoc_and_outCorChildren
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (hB_core : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v))
    (hChildA : Sub25SealConcreteChildAFactory sub25SealOutCorSpec)
    (hChildB : Sub25SealConcreteChildBFactory sub25SealOutCorSpec) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨G, Sel, _, Body, ⟨hBoth⟩⟩ :=
    outCor_exists_outCorCertifiedBody_of_initial_B_cores_closedLoc hFull probe hClear hClosed hB_core
      (fun _ => 1) (fun _ => one_pos)
  obtain ⟨chA⟩ := hChildA η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body hBoth.cert
  obtain ⟨chB⟩ := hChildB η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body hBoth.cert
  exact cdx25B_round1_of_joint_data probe hClear.1 Body chA chB

/-- Concrete shell-witness Round-1 closure: child builders only need to handle ONE chosen `Body`
carrying BOTH `Sub25SealOutCorBodyCert Body` AND `OutCorCaseAConcreteShellWitness b Body` for a
caller-selected positive torus-indexed ceiling `b`. -/
theorem outCor_round1_of_caseA_limitClear_and_concreteShellChildren
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ j, 0 < b j)
    (hChildA : ∀ Body : Extra05ESub25BodyData G,
      OutCorCaseABodyCertWithMargin b Body → Nonempty (Extra05ESub25ChildAData Body))
    (hChildB : ∀ Body : Extra05ESub25BodyData G,
      OutCorCaseABodyCertWithMargin b Body → Nonempty (Extra05ESub25ChildBData Body)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨Body, ⟨hBoth⟩⟩ := outCor_exists_caseA_outCorCertifiedBody_limitClear hFull subset_union_right
    hClear.1 hClear.2.1 Sel hGuard hCaseA b hb
  obtain ⟨chA⟩ := hChildA Body hBoth
  obtain ⟨chB⟩ := hChildB Body hBoth
  exact cdx25B_round1_of_joint_data probe hClear.1 Body chA chB

/-- Top-level reduction to literal untouched `V0Sub2_5_Stage2GropeResolution_V3`: in each instance,
either initial cores are already jointly injective (no shells/children needed), OR a Case-A
selection with `cdxUltra25_selectedLimitClear` exists together with concrete shell-certified
`ChildA`/`ChildB` builders. -/
theorem outCor_sub25V3_of_initial_or_caseA_limitClear_concreteChildren
    (hBranch : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (outCaps : Sub24OutwardCaps Qv hLift)
        (probe : Sub24ForeignBaseProbe Qv hLift)
        {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
        (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
        (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
        ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
          V0Stage1ClearV3 ε
            (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
          ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1),
            Function.Injective (fun p :
              SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
                (extra05E_sub25_initCap sep p.1).disc.core p.2) ∨
            ∃ G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
                (extra05E_sub25_initCap sep) P.orient
                (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep),
              ∃ Sel : Extra05EPunctureSelection G,
                cdxUltra25_selectedLimitClear Sel ∧
                (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) ∧
                ∃ b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ, (∀ j, 0 < b j) ∧
                  (∀ Body : Extra05ESub25BodyData G,
                    OutCorCaseABodyCertWithMargin b Body → Nonempty (Extra05ESub25ChildAData Body)) ∧
                  (∀ Body : Extra05ESub25BodyData G,
                    OutCorCaseABodyCertWithMargin b Body → Nonempty (Extra05ESub25ChildBData Body))) :
    V0Sub2_5_Stage2GropeResolution_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep
  rcases hBranch η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep with
    hInj | ⟨G, Sel, hGuard, hCaseA, b, hb, hChildA, hChildB⟩
  · exact cdxUltra25_round1_of_initial_joint_inj hFull probe hClear hInj
  · exact outCor_round1_of_caseA_limitClear_and_concreteShellChildren hFull probe hClear G Sel
      hGuard hCaseA b hb hChildA hChildB

end ConcreteRound1Bridges

#print axioms outCor_caseA_concreteBody_framed_meridian_exit
#print axioms outCor_literal_wide_body_with_cert_and_witness
#print axioms outCor_exists_caseA_outCorCertifiedBody_limitClear
#print axioms outCor_exists_caseA_outCorCertifiedBody_closedLoc
#print axioms outCor_exists_outCorCertifiedBody_of_initial_B_cores_closedLoc
#print axioms outCor_round1_of_caseA_limitClear_and_outCorChildren
#print axioms outCor_round1_of_initial_B_cores_closedLoc_and_outCorChildren
#print axioms outCor_round1_of_caseA_limitClear_and_concreteShellChildren
#print axioms outCor_sub25V3_of_initial_or_caseA_limitClear_concreteChildren

end Poincare4DModern.Core
