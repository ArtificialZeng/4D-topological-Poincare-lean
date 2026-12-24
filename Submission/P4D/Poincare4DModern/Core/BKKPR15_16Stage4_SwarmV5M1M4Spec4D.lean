import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Canon4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1D_ManifoldRibbonPushoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_GropeHeightRaisingAndContraction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 `v5_canon` Frozen M1–M4 Typed Sublemma Checklist & Diffeomorphism Transport Lemma

Implements the frozen, single-unified-base `(B, ε_off, U)` interface ordered by
`coord_lead/W2/CLAUDE_LEAD_MSG_03.md` (§1–§2) for discharging the sole remaining Frontier #2 field
`final_cap_whitney_clear` (`SwarmV5TubedCapsPackage`) and closing `P1AWhitneyCompletionHyp_v5_canon`.

## Audited Verification of Claude Lead Msg 03 §1 (1a–1d)
1. **(1a) Parallel copy of `Σ_k` (NOT `Σ_k` itself)**: `SwarmV5M1SymContractionFamily` contracts a
   parallel copy of `Σ_k` in a shifted chart `C_par k` disjoint from ALL original Clifford torus
   thickenings and punctures (`⋃ l, (B.S3.pkg.lift l).model.toThickened.thickening ∪ Set.range (B.S3.pkg.lift l).punctureCap.disc.framing`),
   embedding `#48`'s compiled `SwarmW13SymContractionSphere` so `M2` and `M3` directly receive the
   4D ribbon push-off (`Part1C`) and local ribbon filling homotopy (`Part1D`) engines with ZERO
   adversarial sphere gap.
2. **(1b) Zero Whitney-interior disjointness conflict**: Verified line-by-line across
   `Stage3CleanDualOutput` (`BKKPR15_16Stage4Prop16_1Builder4D.lean:50-120`),
   `SwarmW09Stage3Package` (`SwarmWhitney09A_CapPairingAndClearance4D.lean:1503-1553`), and
   `SwarmW07CliffordPackage` (`SwarmWhitney07A_CliffordAssembly4D.lean:1982-2033`): NO field forbids
   transverse interior intersections between distinct Whitney discs `W'_k` and `W'_l` (`k ≠ l`).
3. **(1c) Single diffeomorphism transport lemma (`swarmV5_m2_transport_of_diffeo`)**: Proved
   unconditionally below. Any family `φ : B.S3.S.κ → SmoothDiffeo4D M` fixing `F'` obstacle,
   all outer collars, the protected outer band `bandStart k ≤ ‖p.1‖`, all original Clifford
   thickenings & punctures, and an open neighborhood of `B.S3.pkg.q k` transports ALL unary
   Whitney fields of `Stage3CleanDualOutput`, `SwarmW07CliffordPackage`, and
   `SwarmW09Stage3Package` in one shot, keeping `κ`, `F'`, `G'`, `whitneyPair`, `outerCollar`,
   `pkg.CC`, and `pkg.lift` **definitionally equal** (`rfl`).
4. **(1d) Explicit finite-transversality prerequisite (`cap_whitney_transverse`)**: Audited
   `SwarmW12UncondMeridianTubing` (`CapsAndClause64D.lean:657-765`): it does NOT yet provide
   transversality between `U.meridianA_tubed / U.meridianB_tubed` and the Whitney discs `W'_l`.
   It is therefore frozen explicitly as a typed obligation (`cap_whitney_transverse` +
   `cap_whitney_avoid_poles`) inside `SwarmV5M2PushedWhitney` (prerequisite M0 / M2).

## Frozen Milestones (All Universally Quantified Over the SAME `(B, ε_off, U)`)
- **M1 (`SwarmV5M1Hyp`)**: `Nonempty (SwarmV5M1SymContractionFamily B U)`
- **M2 (`SwarmV5M2Hyp`)**: `Nonempty (SwarmV5M2PushedWhitney B U m1)` (uses `swarmV5_m2_transport_of_diffeo`)
- **M3 (`SwarmV5M3Hyp`)**: `Nonempty (SwarmV5M3FinalTubedCaps B U m1 m2)` (`SwarmV5TubedCapsPackage m2.S3'`)
- **M4 (`swarmV5_m4_p1aWhitneyCompletionHyp_v5_canon_of_M1_M2_M3`)**: Proved unconditionally below;
  combines `M1 + M2 + M3` with `swarmW12_exists_preparedStage3Bundle`,
  `swarmW12_exists_uncondMeridianTubing`, and `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`
  to yield literal `Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section V5M1M4Spec

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Claude Lead (1c) Single Diffeomorphism Transport Lemma (`W'_k = φ_k ∘ W_k`) -/

/-- Push a `CInfFramedDisc b` forward by a global `SmoothDiffeo4D M` that fixes `Obs` and `b`
pointwise (preserving boundary agreement, obstacle disjointness, local injectivity, and `C^∞`
global extension). -/
def swarmV5_pushFramedDisc
    {Obs : Set M} {b : FramedDiskBoundary M Obs}
    (φ : SmoothDiffeo4D M) (D : CInfFramedDisc b)
    (hFixObs : ∀ x ∈ Obs, φ x = x)
    (hFixBdy : ∀ p : attachingRegion, φ (b.map p) = b.map p) :
    CInfFramedDisc b where
  framing := φ.toContinuousMap.comp D.framing
  agrees_boundary := fun p => by
    change φ (D.framing p.1) = b.map p
    rw [D.agrees_boundary p, hFixBdy p]
  disjoint_K := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hObs
    have hpre : D.framing p = φ (D.framing p) :=
      φ.injective (hFixObs _ hObs).symm
    exact Set.disjoint_left.mp D.disjoint_K ⟨p, rfl⟩ (hpre ▸ hObs)
  locally_injective := fun p => by
    obtain ⟨U, hU, hInj⟩ := D.locally_injective p
    exact ⟨U, hU, fun x hx y hy hEq => hInj hx hy (φ.injective hEq)⟩
  extMap := φ ∘ D.extMap
  contMDiff_extMap := φ.contMDiff_fwd.comp D.contMDiff_extMap
  extMap_eq := fun p => congrArg φ (D.extMap_eq p)

omit [SecondCountableTopology M] in
lemma swarmV5_pushFramedDisc_bij
    {Obs : Set M} {b : FramedDiskBoundary M Obs}
    (φ : SmoothDiffeo4D M) (D : CInfFramedDisc b)
    (hFixObs : ∀ x ∈ Obs, φ x = x) (hFixBdy : ∀ p : attachingRegion, φ (b.map p) = b.map p)
    (hBij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmV5_pushFramedDisc φ D hFixObs hFixBdy).extMap (handleToEuc4 p)) ∘
        (swarmV5_pushFramedDisc φ D hFixObs hFixBdy).extMap) (handleToEuc4 p)) := by
  let z0 : Euc4 := handleToEuc4 p
  let x0 : M := D.extMap z0
  let y0 : M := φ x0
  let e1 := chartAt Euc4 x0
  let e2 := chartAt Euc4 y0
  let g : Euc4 → Euc4 := e1 ∘ D.extMap
  let f : Euc4 → Euc4 := e2 ∘ φ ∘ e1.symm
  let f_inv : Euc4 → Euc4 := e1 ∘ φ.toHomeomorph.symm ∘ e2.symm
  have hg_cd : ContDiffAt ℝ ∞ g z0 :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e1.open_source.mem_nhds (mem_chart_source Euc4 x0))).comp z0 (D.contMDiff_extMap z0))
  have hf_cd : ContDiffAt ℝ ∞ f (e1 x0) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e1.symm (e1 x0) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := x0)).contMDiffAt
        (e1.open_target.mem_nhds (mem_chart_target Euc4 x0))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ x0 := φ.contMDiff_fwd x0
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e2 y0 :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y0)).contMDiffAt
        (e2.open_source.mem_nhds (mem_chart_source Euc4 y0))
    have he1 : e1.symm (e1 x0) = x0 := e1.left_inv (mem_chart_source Euc4 x0)
    have h2' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ (e1.symm (e1 x0)) := by simpa [he1] using h2
    have h21 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ ∘ e1.symm) (e1 x0) :=
      h2'.comp (e1 x0) h1
    have h3' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e2 ((φ ∘ e1.symm) (e1 x0)) := by
      simpa [Function.comp_apply, he1, y0] using h3
    have h321 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e2 ∘ φ ∘ e1.symm) (e1 x0) :=
      h3'.comp (e1 x0) h21
    exact contMDiffAt_iff_contDiffAt.mp h321
  have hfinv_cd : ContDiffAt ℝ ∞ f_inv (e2 y0) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e2.symm (e2 y0) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := y0)).contMDiffAt
        (e2.open_target.mem_nhds (mem_chart_target Euc4 y0))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ.toHomeomorph.symm y0 := φ.contMDiff_bwd y0
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e1 x0 :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := x0)).contMDiffAt
        (e1.open_source.mem_nhds (mem_chart_source Euc4 x0))
    have he2 : e2.symm (e2 y0) = y0 := e2.left_inv (mem_chart_source Euc4 y0)
    have hφinv : φ.toHomeomorph.symm y0 = x0 := φ.toHomeomorph.symm_apply_apply x0
    have h2' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ.toHomeomorph.symm (e2.symm (e2 y0)) := by
      simpa [he2] using h2
    have h21 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ.toHomeomorph.symm ∘ e2.symm) (e2 y0) :=
      h2'.comp (e2 y0) h1
    have h3' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e1 ((φ.toHomeomorph.symm ∘ e2.symm) (e2 y0)) := by
      simpa [Function.comp_apply, he2, hφinv] using h3
    have h321 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e1 ∘ φ.toHomeomorph.symm ∘ e2.symm) (e2 y0) :=
      h3'.comp (e2 y0) h21
    exact contMDiffAt_iff_contDiffAt.mp h321
  have hf_val : f (e1 x0) = e2 y0 := by
    simp [f, y0, e1.left_inv (mem_chart_source Euc4 x0)]
  have hfinv_val : f_inv (e2 y0) = e1 x0 := by
    simp [f_inv, y0, e2.left_inv (mem_chart_source Euc4 y0), φ.toHomeomorph.symm_apply_apply]
  have hcomp_fg : (e2 ∘ (swarmV5_pushFramedDisc φ D hFixObs hFixBdy).extMap) =ᶠ[𝓝 z0] (f ∘ g) := by
    filter_upwards [(D.contMDiff_extMap.continuous.continuousAt).preimage_mem_nhds
      (e1.open_source.mem_nhds (mem_chart_source Euc4 x0))] with z hz
    simp only [Function.comp_apply, swarmV5_pushFramedDisc, f, g]
    rw [e1.left_inv hz]
  have hLR : (f_inv ∘ f) =ᶠ[𝓝 (e1 x0)] id := by
    have hU1 : e1.target ∈ 𝓝 (e1 x0) := e1.open_target.mem_nhds (mem_chart_target Euc4 x0)
    have hU2 : (φ ∘ e1.symm) ⁻¹' e2.source ∈ 𝓝 (e1 x0) := by
      have hc : ContinuousAt (φ ∘ e1.symm) (e1 x0) :=
        φ.continuous.continuousAt.comp (e1.continuousOn_symm.continuousAt hU1)
      exact hc.preimage_mem_nhds (by
        simpa [Function.comp_apply, e1.left_inv (mem_chart_source Euc4 x0), y0] using
          e2.open_source.mem_nhds (mem_chart_source Euc4 y0))
    filter_upwards [hU1, hU2] with w hw1 hw2
    simp only [Function.comp_apply, f_inv, f, id_eq]
    have h1 : e2.symm (e2 (φ (e1.symm w))) = φ (e1.symm w) := e2.left_inv hw2
    rw [h1, φ.toHomeomorph.symm_apply_apply, e1.right_inv hw1]
  have hRL : (f ∘ f_inv) =ᶠ[𝓝 (e2 y0)] id := by
    have hV1 : e2.target ∈ 𝓝 (e2 y0) := e2.open_target.mem_nhds (mem_chart_target Euc4 y0)
    have hV2 : (φ.toHomeomorph.symm ∘ e2.symm) ⁻¹' e1.source ∈ 𝓝 (e2 y0) := by
      have hc : ContinuousAt (φ.toHomeomorph.symm ∘ e2.symm) (e2 y0) :=
        φ.toHomeomorph.symm.continuous.continuousAt.comp (e2.continuousOn_symm.continuousAt hV1)
      exact hc.preimage_mem_nhds (by
        simpa [Function.comp_apply, e2.left_inv (mem_chart_source Euc4 y0), y0,
          φ.toHomeomorph.symm_apply_apply] using
          e1.open_source.mem_nhds (mem_chart_source Euc4 x0))
    filter_upwards [hV1, hV2] with w hw1 hw2
    simp only [Function.comp_apply, f, f_inv, id_eq]
    have h1 : e1.symm (e1 (φ.toHomeomorph.symm (e2.symm w))) = φ.toHomeomorph.symm (e2.symm w) :=
      e1.left_inv hw2
    rw [h1, φ.toHomeomorph.apply_symm_apply, e2.right_inv hw1]
  have hdf : DifferentiableAt ℝ f (e1 x0) := hf_cd.differentiableAt (by simp)
  have hdfinv : DifferentiableAt ℝ f_inv (e2 y0) := hfinv_cd.differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ g z0 := hg_cd.differentiableAt (by simp)
  have hL : (fderiv ℝ f_inv (e2 y0)).comp (fderiv ℝ f (e1 x0)) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← hf_val, ← fderiv_comp (e1 x0) (by simpa [hf_val] using hdfinv) hdf,
      hLR.fderiv_eq, fderiv_id]
  have hR : (fderiv ℝ f (e1 x0)).comp (fderiv ℝ f_inv (e2 y0)) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← hfinv_val, ← fderiv_comp (e2 y0) (by simpa [hfinv_val] using hdf) hdfinv,
      hRL.fderiv_eq, fderiv_id]
  have hbij_f : Function.Bijective (fderiv ℝ f (e1 x0)) := by
    constructor
    · intro u v huv
      have h1 : (fderiv ℝ f_inv (e2 y0)) (fderiv ℝ f (e1 x0) u) = u := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L u) hL
      have h2 : (fderiv ℝ f_inv (e2 y0)) (fderiv ℝ f (e1 x0) v) = v := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L v) hL
      rw [← h1, huv, h2]
    · intro v
      refine ⟨fderiv ℝ f_inv (e2 y0) v, ?_⟩
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L => L v) hR
  have hfd_eq : fderiv ℝ (e2 ∘ (swarmV5_pushFramedDisc φ D hFixObs hFixBdy).extMap) z0 =
      (fderiv ℝ f (e1 x0)).comp (fderiv ℝ g z0) := by
    rw [hcomp_fg.fderiv_eq]
    exact fderiv_comp z0 (by simpa [g, x0] using hdf) hdg
  change Function.Bijective (fderiv ℝ (e2 ∘ (swarmV5_pushFramedDisc φ D hFixObs hFixBdy).extMap) z0)
  rw [hfd_eq]
  exact hbij_f.comp (hBij p)

/-- **Claude Lead (1c) Single Transport Theorem (`swarmV5_m2_transport_of_diffeo`)**:
Given `B : SwarmW12PreparedStage3Bundle η_fill P A` and a family of global `C^∞` diffeomorphisms
`φ : B.S3.S.κ → SmoothDiffeo4D M` fixing:
1. `stage3WhitneyObstacle P B.S3.S.F'`,
2. all outer collars `⋃ l, Set.range (B.S3.S.outerCollar l).collarMap`,
3. each Whitney disc's protected band `(B.S3.S.whitney k).framing '' {p | B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖}`,
4. all original Clifford torus thickenings and punctures, and
5. an open neighborhood `V_q k` of `B.S3.pkg.q k`,

together with the 4 global/pairwise properties of the pushed discs (`small`, `lf`, `transverse`,
`no_triple`), produces a complete updated `SwarmW09Stage3Package η_fill P` whose `κ`, `F'`, `G'`,
`whitneyPair`, `b_W`, `outerCollar`, `pkg.CC`, and `pkg.lift` are **definitionally equal** to
`B.S3`'s! -/
def swarmV5_m2_transport_of_diffeo
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (φ : B.S3.S.κ → SmoothDiffeo4D M)
    (hFixObs : ∀ k, ∀ x ∈ stage3WhitneyObstacle P B.S3.S.F', φ k x = x)
    (hFixCollar : ∀ k l, ∀ x ∈ Set.range (B.S3.S.outerCollar l).collarMap, φ k x = x)
    (hFixBand : ∀ k (p : StandardHandle), B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
      φ k ((B.S3.S.whitney k).framing p) = (B.S3.S.whitney k).framing p)
    (hFixBodyPunc : ∀ k l, ∀ x ∈ (B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (B.S3.pkg.lift l).punctureCap.disc.framing, φ k x = x)
    (hFixQNbhd : ∀ k, ∃ V : Set M, IsOpen V ∧ B.S3.pkg.q k ∈ V ∧ ∀ x ∈ V, φ k x = x)
    (hW'_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
      (Set.range (φ k ∘ (B.S3.S.whitney k).framing)))
    (hW'_lf : LocallyFinite fun k => Set.range (φ k ∘ (B.S3.S.whitney k).framing))
    (hW'_transverse : ∀ (k l : B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
      IsManifoldTransverseAt 4 (φ k ∘ discCoreMap4D (B.S3.S.whitney k))
        (φ l ∘ discCoreMap4D (B.S3.S.whitney l)) x.1 y.1)
    (hW'_no_triple : ∀ (k l m : B.S3.S.κ) (x y z : ClosedD2),
      (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
      φ k ((B.S3.S.whitney k).core x) = φ l ((B.S3.S.whitney l).core y) →
      φ k ((B.S3.S.whitney k).core x) ≠ φ m ((B.S3.S.whitney m).core z)) :
    SwarmW09Stage3Package η_fill P := by
  have hFixBdy : ∀ k (p : attachingRegion), φ k ((B.S3.S.b_W k).map p) = (B.S3.S.b_W k).map p := by
    intro k p
    have h1 : (B.S3.S.whitney k).framing p.1 = (B.S3.S.b_W k).map p :=
      (B.S3.S.whitney k).agrees_boundary p
    have hnorm : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    rw [← h1]
    exact hFixBand k p.1 (by linarith [B.S3.bandStart_lt_half k])
  let W' : ∀ k : B.S3.S.κ, CInfFramedDisc (B.S3.S.b_W k) :=
    fun k => swarmV5_pushFramedDisc (φ k) (B.S3.S.whitney k) (hFixObs k) (hFixBdy k)
  let S' : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) := {
    F' := B.S3.S.F'
    G' := B.S3.S.G'
    F'_bij := B.S3.S.F'_bij
    F'_dp_open := B.S3.S.F'_dp_open
    F'_small := B.S3.S.F'_small
    G'_small := B.S3.S.G'_small
    FG'_lf := B.S3.S.FG'_lf
    F'_int_disj_bdy := B.S3.S.F'_int_disj_bdy
    F'_disj_bdy_ne := B.S3.S.F'_disj_bdy_ne
    G'_bij := B.S3.S.G'_bij
    G'_disj_bdy := B.S3.S.G'_disj_bdy
    geom_dual_diag := B.S3.S.geom_dual_diag
    geom_dual_diag_unique := B.S3.S.geom_dual_diag_unique
    geom_dual_off_diag := B.S3.S.geom_dual_off_diag
    geom_dual_transverse := B.S3.S.geom_dual_transverse
    FF_ne_balanced := B.S3.S.FF_ne_balanced
    FF_self_balanced := B.S3.S.FF_self_balanced
    no_triple := B.S3.S.no_triple
    κ := B.S3.S.κ
    whitneyPair := B.S3.S.whitneyPair
    whitneyPair_covers := B.S3.S.whitneyPair_covers
    b_W := B.S3.S.b_W
    b_W_pw := B.S3.S.b_W_pw
    whitney := W'
    whitney_small := hW'_small
    whitney_lf := hW'_lf
    whitney_bij_fderiv := fun k =>
      swarmV5_pushFramedDisc_bij (φ k) (B.S3.S.whitney k) (hFixObs k) (hFixBdy k)
        (B.S3.S.whitney_bij_fderiv k)
    whitney_dp_open := fun k x y hne hEq =>
      B.S3.S.whitney_dp_open k x y hne ((φ k).injective hEq)
    whitney_finite_dp := fun k =>
      (B.S3.S.whitney_finite_dp k).subset fun p hp => ⟨hp.1, (φ k).injective hp.2⟩
    b_W_K := B.S3.S.b_W_K
    outerCollar := B.S3.S.outerCollar
    whitneyPair_in_collar := B.S3.S.whitneyPair_in_collar
    outerCollar_small := B.S3.S.outerCollar_small
    outerCollar_lf := B.S3.S.outerCollar_lf
    outerCollar_pw := B.S3.S.outerCollar_pw
    outerCollar_avoid_bdy := B.S3.S.outerCollar_avoid_bdy
    movingDisc := B.S3.S.movingDisc
    movingPatch := B.S3.S.movingPatch
    movingPatch_open := B.S3.S.movingPatch_open
    moving_inj := B.S3.S.moving_inj }
  have hFixBody : ∀ k l, ∀ x ∈ (B.S3.pkg.lift l).model.toThickened.thickening, φ k x = x :=
    fun k l x hx => hFixBodyPunc k l x (Or.inl hx)
  have hFixPunc : ∀ k l, ∀ x ∈ Set.range (B.S3.pkg.lift l).punctureCap.disc.framing, φ k x = x :=
    fun k l x hx => hFixBodyPunc k l x (Or.inr hx)
  have hq_mem_body : ∀ k, B.S3.pkg.q k ∈ (B.S3.pkg.lift k).model.toThickened.thickening := fun k => by
    have hcore : B.S3.pkg.q k ∈ (B.S3.pkg.lift k).model.toThickened.coreSurface := by
      have := B.S3.pkg.body_hit k
      have hmem : B.S3.pkg.q k ∈ ({B.S3.pkg.q k} : Set M) := Set.mem_singleton _
      rw [← this] at hmem
      exact hmem.1
    exact (B.S3.pkg.lift k).model.toThickened.coreSurface_subset hcore
  have hFix_q : ∀ k l, φ l (B.S3.pkg.q k) = B.S3.pkg.q k :=
    fun k l => hFixBody l k (B.S3.pkg.q k) (hq_mem_body k)
  let CC' : SwarmW07CleanCornerChart S' (stage4PieceRadius_A3 η_fill) B.S3.cornerSide := {
    chart := B.S3.pkg.CC.chart
    clean := B.S3.pkg.CC.clean
    planeA := B.S3.pkg.CC.planeA
    planeB := B.S3.pkg.CC.planeB
    avoids_K_bdy := B.S3.pkg.CC.avoids_K_bdy
    no_other_dp := B.S3.pkg.CC.no_other_dp
    avoids_G := B.S3.pkg.CC.avoids_G
    pairwise_disjoint := B.S3.pkg.CC.pairwise_disjoint
    locally_finite := B.S3.pkg.CC.locally_finite }
  let pkg' : SwarmW07CliffordPackage S' B.S3.cornerSide := {
    CC := CC'
    clifford := B.S3.pkg.clifford
    clifford_torus := B.S3.pkg.clifford_torus
    clifford_tubNhd := B.S3.pkg.clifford_tubNhd
    clifford_capA := B.S3.pkg.clifford_capA
    clifford_capB := B.S3.pkg.clifford_capB
    lift := B.S3.pkg.lift
    lift_eq_canonical := B.S3.pkg.lift_eq_canonical
    q := B.S3.pkg.q
    q_eq := B.S3.pkg.q_eq
    q_core := fun k => by
      obtain ⟨x, hx⟩ := B.S3.pkg.q_core k
      exact ⟨x, by change φ k ((B.S3.S.whitney k).core x) = _; rw [hx, hFix_q k k]⟩
    q_clean := fun k l hne ⟨x, hx⟩ => by
      change φ l ((B.S3.S.whitney l).core x) = B.S3.pkg.q k at hx
      rw [← hFix_q k l] at hx
      exact B.S3.pkg.q_clean k l hne ⟨x, (φ l).injective hx⟩
    body_hit := fun k => by
      ext y; constructor
      · rintro ⟨hyB, x, hx⟩
        change φ k ((B.S3.S.whitney k).core x) = y at hx
        have hyT : y ∈ (B.S3.pkg.lift k).model.toThickened.thickening :=
          (B.S3.pkg.lift k).model.toThickened.coreSurface_subset hyB
        rw [← hFixBody k k y hyT] at hx
        have hx' := (φ k).injective hx
        have hmem : y ∈ (B.S3.pkg.lift k).model.toThickened.coreSurface ∩
            Set.range (B.S3.S.whitney k).core := ⟨hyB, x, hx'⟩
        rwa [B.S3.pkg.body_hit k] at hmem
      · rintro rfl
        have h1 : B.S3.pkg.q k ∈ (B.S3.pkg.lift k).model.toThickened.coreSurface ∩
            Set.range (B.S3.S.whitney k).core := by rw [B.S3.pkg.body_hit k]; rfl
        obtain ⟨x, hx⟩ := h1.2
        exact ⟨h1.1, x, by change φ k ((B.S3.S.whitney k).core x) = _; rw [hx, hFix_q k k]⟩
    body_off_diag := fun k l hne => by
      rw [Set.disjoint_left]
      rintro y hyB ⟨x, hx⟩
      change φ l ((B.S3.S.whitney l).core x) = y at hx
      have hyT := (B.S3.pkg.lift k).model.toThickened.coreSurface_subset hyB
      rw [← hFixBody l k y hyT] at hx
      exact Set.disjoint_left.mp (B.S3.pkg.body_off_diag k l hne) hyB ⟨x, (φ l).injective hx⟩
    body_foreign_whitney_clear := fun k l hne => by
      rw [Set.disjoint_left]
      rintro y hyT ⟨x, hx⟩
      change φ l ((B.S3.S.whitney l).core x) = y at hx
      rw [← hFixBody l k y hyT] at hx
      exact Set.disjoint_left.mp (B.S3.pkg.body_foreign_whitney_clear k l hne) hyT ⟨x, (φ l).injective hx⟩
    body_own_whitney_model := fun k => by
      rintro y ⟨⟨x, hx⟩, hyBP⟩
      change φ k ((B.S3.S.whitney k).core x) = y at hx
      rw [← hFixBodyPunc k k y hyBP] at hx
      exact B.S3.pkg.body_own_whitney_model k ⟨⟨x, (φ k).injective hx⟩, hyBP⟩
    body_transverse := fun k => by
      obtain ⟨x, hx, hqeq, htr⟩ := B.S3.pkg.body_transverse k
      obtain ⟨V, hVopen, hqV, hVfix⟩ := hFixQNbhd k
      refine ⟨x, by change φ k ((B.S3.S.whitney k).core x) = _; rw [hx, hFix_q k k], hqeq, ?_⟩
      intro hEq
      have hmap_ev : (discCoreMap4D (W' k)) =ᶠ[𝓝 x.1] discCoreMap4D (B.S3.S.whitney k) := by
        have hcont : ContinuousAt (discCoreMap4D (B.S3.S.whitney k)) x.1 :=
          (swarmW03_contMDiff_discCoreMap4D (B.S3.S.whitney k)).continuous.continuousAt
        have hxV : discCoreMap4D (B.S3.S.whitney k) x.1 ∈ V := by
          rw [discCoreMap4D_eq_core, hx]; exact hqV
        filter_upwards [hcont.preimage_mem_nhds (hVopen.mem_nhds hxV)] with u hu
        change φ k (discCoreMap4D (B.S3.S.whitney k) u) = discCoreMap4D (B.S3.S.whitney k) u
        exact hVfix _ hu
      have hEq0 : discCoreMap4D (B.S3.S.whitney k) x.1 =
          (B.S3.pkg.CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 ((0 : Euc 2) 0, (0 : Euc 2) 1)) := by
        rw [← hmap_ev.self_of_nhds]; exact hEq
      have htr0 := htr hEq0
      dsimp only at htr0 ⊢
      have he_eq : chartAt Euc4 (discCoreMap4D (W' k) x.1) =
          chartAt Euc4 (discCoreMap4D (B.S3.S.whitney k) x.1) := by
        rw [hmap_ev.self_of_nhds]
      have hfd : fderiv ℝ (chartAt Euc4 (discCoreMap4D (W' k) x.1) ∘ discCoreMap4D (W' k)) x.1 =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D (B.S3.S.whitney k) x.1) ∘
            discCoreMap4D (B.S3.S.whitney k)) x.1 := by
        rw [he_eq]
        exact (hmap_ev.fun_comp _).fderiv_eq
      rw [hfd, he_eq]
      exact htr0
    body_pw := B.S3.pkg.body_pw
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_left]
      rintro y hyP hU
      obtain ⟨l, x, hx⟩ := Set.mem_iUnion.mp hU
      change φ l ((B.S3.S.whitney l).core x) = y at hx
      rw [← hFixPunc l k y hyP] at hx
      exact Set.disjoint_left.mp (B.S3.pkg.puncture_avoids_whitney k) hyP
        (Set.mem_iUnion.mpr ⟨l, x, (φ l).injective hx⟩)
    puncture_foreign_clear := B.S3.pkg.puncture_foreign_clear
    body_collar_clear := B.S3.pkg.body_collar_clear
    puncture_collar_clear := B.S3.pkg.puncture_collar_clear
    meridianA_unique_hit := B.S3.pkg.meridianA_unique_hit
    meridianB_unique_hit := B.S3.pkg.meridianB_unique_hit }
  let pushTubes' : S'.Stage3FramingPushoutTubes := {
    tube := fun i => {
      base := (B.S3.pushTubes.tube i).base
      base_open := (B.S3.pushTubes.tube i).base_open
      base_subset := (B.S3.pushTubes.tube i).base_subset
      radius := (B.S3.pushTubes.tube i).radius
      radius_gt_one := (B.S3.pushTubes.tube i).radius_gt_one
      map := (B.S3.pushTubes.tube i).map
      isOpenEmbedding := (B.S3.pushTubes.tube i).isOpenEmbedding
      extends_framing := (B.S3.pushTubes.tube i).extends_framing
      fixed_on_axis := (B.S3.pushTubes.tube i).fixed_on_axis
      small := (B.S3.pushTubes.tube i).small }
    pairwise_disjoint := B.S3.pushTubes.pairwise_disjoint
    covers := B.S3.pushTubes.covers
    avoids_inner_half := B.S3.pushTubes.avoids_inner_half }
  let charts' : S'.OuterCollarMatchesTwistedModel := {
    moving_sheet := B.S3.charts.moving_sheet
    moving_frontier := B.S3.charts.moving_frontier
    collisions_covered := B.S3.charts.collisions_covered
    stationary_sheet := B.S3.charts.stationary_sheet
    stationary_injective := B.S3.charts.stationary_injective }
  exact {
    S := S'
    pushTubes := pushTubes'
    charts := charts'
    excision := B.S3.excision
    collarDomain := B.S3.collarDomain
    collarExt := B.S3.collarExt
    collarDomain_open := B.S3.collarDomain_open
    collarDomain_contains := B.S3.collarDomain_contains
    collarExt_smooth := B.S3.collarExt_smooth
    collarExt_regular := B.S3.collarExt_regular
    collarExt_eq := B.S3.collarExt_eq
    inner_match := fun k p hp => by
      have h1 := B.S3.inner_match k p hp
      change (B.S3.S.outerCollar k).collarMap p = φ k ((B.S3.S.whitney k).framing (preparedInnerHandle p hp))
      rw [← h1]
      exact (hFixCollar k k _ ⟨p, rfl⟩).symm
    central_core_clear := fun k x hx hmem => by
      change φ k ((B.S3.S.whitney k).core x) ∈ _ at hmem
      have hcol : φ k ((B.S3.S.whitney k).core x) ∈ Set.range (B.S3.S.outerCollar k).collarMap := by
        rcases hmem with ⟨p, _, hp⟩; exact ⟨p, hp⟩
      have hpre : (B.S3.S.whitney k).core x = φ k ((B.S3.S.whitney k).core x) :=
        (φ k).injective (hFixCollar k k _ hcol).symm
      exact B.S3.central_core_clear k x hx (hpre ▸ hmem)
    foreign_core_clear := fun k l hne => by
      rw [Set.disjoint_left]
      rintro y ⟨x, hx⟩ hyC
      change φ k ((B.S3.S.whitney k).core x) = y at hx
      rw [← hFixCollar k l y hyC] at hx
      exact Set.disjoint_left.mp (B.S3.foreign_core_clear k l hne) ⟨x, (φ k).injective hx⟩ hyC
    bandStart := B.S3.bandStart
    bandStart_pos := B.S3.bandStart_pos
    bandStart_lt_half := B.S3.bandStart_lt_half
    band_regular_injective := fun k p q hp hq hne hEq =>
      B.S3.band_regular_injective k p q hp hq hne ((φ k).injective hEq)
    band_own_clear := fun k p hp1 hp2 hmem => by
      change φ k ((B.S3.S.whitney k).framing p) ∈ _ at hmem
      rw [hFixBand k p hp1] at hmem
      exact B.S3.band_own_clear k p hp1 hp2 hmem
    band_foreign_clear := fun k l hne p hp hmem => by
      change φ k ((B.S3.S.whitney k).framing p) ∈ _ at hmem
      rw [hFixBand k p hp] at hmem
      exact B.S3.band_foreign_clear k l hne p hp hmem
    whitney_transverse := hW'_transverse
    whitney_no_triple := hW'_no_triple
    cornerSide := B.S3.cornerSide
    pkg := pkg'
    private_hit_room := fun k => by
      obtain ⟨x, hx, hx0, hxb, huniq⟩ := B.S3.private_hit_room k
      refine ⟨x, by change φ k ((B.S3.S.whitney k).core x) = _; rw [hx, hFix_q k k], hx0, hxb, ?_⟩
      intro l y hy
      change φ l ((B.S3.S.whitney l).core y) = B.S3.pkg.q k at hy
      rw [← hFix_q k l] at hy
      exact huniq l y ((φ l).injective hy) }

/-! ## Section 2: Frozen M1–M3 Typed Interfaces on the Single Unified Base `(B, ε_off, U)` -/

/-- **Milestone M1 (`SwarmV5M1SymContractionFamily`)**:
Parallel-copy symmetric contraction 2-spheres built via `#48`'s compiled
`SwarmW13SymContractionSphere` on shifted parallel-copy charts `C_par k` (contracting a
**parallel copy** of `Σ_k`, NOT `Σ_k` itself, along pushoffs `MA_par k, MB_par k` of
`U.meridianA_tubed k, U.meridianB_tubed k`, per BKKPR p. 231 and Claude Lead Msg 03 §1a).
Universally parameterized over the single unified `(B, ε_off, U)`. -/
structure SwarmV5M1SymContractionFamily
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    {ε_off : B.S3.S.κ → Bool → ℝ}
    (U : SwarmW12UncondMeridianTubing B ε_off) where
  C_par : B.S3.S.κ → SmoothChart4D M K
  hR_par : ∀ k, 4 * (C_par k).scale < (C_par k).radius
  C_par_pw : Pairwise (fun k l => Disjoint (C_par k).imgBall (C_par l).imgBall)
  C_par_sub_corner : ∀ k, (C_par k).imgBall ⊆ (B.S3.pkg.CC.chart k).chart.imgBall
  b_MA_par : B.S3.S.κ → FramedDiskBoundary M K
  b_MB_par : B.S3.S.κ → FramedDiskBoundary M K
  MA_par : ∀ k, CInfFramedDisc (b_MA_par k)
  MB_par : ∀ k, CInfFramedDisc (b_MB_par k)
  ε_sym : B.S3.S.κ → ℝ
  ηM_sym : B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 4
  hηM_pos : ∀ k, 0 < ηM_sym k
  hε_le_ηM : ∀ k, ε_sym k ≤ ηM_sym k / 2
  hMA_col : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (MA_par k).framing p = (C_par k).scaledEmbed (symFlatMeridianA (ηM_sym k) p)
  hMB_col : ∀ k (p : StandardHandle), 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
    (MB_par k).framing p = (C_par k).scaledEmbed (symFlatMeridianB (ηM_sym k) p)
  sym : ∀ k, SwarmW13SymContractionSphere (C_par k) (MA_par k) (MB_par k) (ε_sym k) (ηM_sym k)
  sym_avoid_obs : ∀ k, Disjoint (Set.range (sym k).sphere.framing) (stage3WhitneyObstacle P B.S3.S.F')
  sym_avoid_collar : ∀ k l, Disjoint (Set.range (sym k).sphere.framing) (Set.range (B.S3.S.outerCollar l).collarMap)
  sym_avoid_orig_body_punc : ∀ k l,
    Disjoint (Set.range (sym k).sphere.framing)
      ((B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (B.S3.pkg.lift l).punctureCap.disc.framing)
  chart_avoid_obs : ∀ k, Disjoint ((C_par k).scaledEmbed '' Metric.ball (0 : Euc4) 2)
    (stage3WhitneyObstacle P B.S3.S.F')
  chart_avoid_orig_body_punc : ∀ k l,
    Disjoint ((C_par k).scaledEmbed '' Metric.ball (0 : Euc4) 2)
      ((B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (B.S3.pkg.lift l).punctureCap.disc.framing)
  sym_small : ∀ k, HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (sym k).sphere.framing ∪ (C_par k).scaledEmbed '' Metric.ball (0 : Euc4) 2 ∪
      Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
  sym_lf : LocallyFinite fun k => Set.range (sym k).sphere.framing
  sym_q_on_W : ∀ k, ∃ x : ClosedD2,
    (B.S3.S.whitney k).core x = (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∧
    0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < B.S3.bandStart k
  sym_q_ne_pkg_q : ∀ k l, (C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ≠ B.S3.pkg.q l

/-- The `k`-th symmetric contraction sphere `S_sym k` of an `M1` family. -/
abbrev SwarmV5M1SymContractionFamily.S_sym
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {B : SwarmW12PreparedStage3Bundle η_fill P A}
    {ε_off : B.S3.S.κ → Bool → ℝ}
    {U : SwarmW12UncondMeridianTubing B ε_off}
    (m1 : SwarmV5M1SymContractionFamily B U) (k : B.S3.S.κ) : CInfFramedSphere M K :=
  (m1.sym k).sphere

/-- The unique Whitney-intersection pole point `sym_q k = (m1.S_sym k).core symHitPole`. -/
abbrev SwarmV5M1SymContractionFamily.sym_q
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {B : SwarmW12PreparedStage3Bundle η_fill P A}
    {ε_off : B.S3.S.κ → Bool → ℝ}
    {U : SwarmW12UncondMeridianTubing B ε_off}
    (m1 : SwarmV5M1SymContractionFamily B U) (k : B.S3.S.κ) : M :=
  (m1.C_par k).scaledEmbed (DiffTop.cliffordParam 1 (0, 0))

/-- **Milestone M2 (`SwarmV5M2PushedWhitney`)**:
Pushed Whitney disc package `S3'` (obtained via `swarmV5_m2_transport_of_diffeo` from `B.S3` by
moving ONLY Whitney discs `W_l → W'_l = φ_l ∘ W_l` off `m1.S_sym k`, leaving `F'`, `G'`, original
tori `Σ_k`, punctures, and outer collars fixed — Claude Lead Msg 03 §1b–§1c), satisfying:
1. `m1.S_sym k ∩ W'_l` is empty for `k ≠ l` and equals the unique transverse pole `{m1.sym_q k}`
   for `k = l`;
2. **Explicit prerequisite M0 (§1d)**: finite transversality between `U.meridianA_tubed /
   U.meridianB_tubed` and `W'_l`, avoiding `m1.sym_q l` and `B.S3.pkg.q l`. -/
structure SwarmV5M2PushedWhitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    {ε_off : B.S3.S.κ → Bool → ℝ}
    (U : SwarmW12UncondMeridianTubing B ε_off)
    (m1 : SwarmV5M1SymContractionFamily B U) where
  φ : B.S3.S.κ → SmoothDiffeo4D M
  hFixObs : ∀ k, ∀ x ∈ stage3WhitneyObstacle P B.S3.S.F', φ k x = x
  hFixCollar : ∀ k l, ∀ x ∈ Set.range (B.S3.S.outerCollar l).collarMap, φ k x = x
  hFixBand : ∀ k (p : StandardHandle), B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    φ k ((B.S3.S.whitney k).framing p) = (B.S3.S.whitney k).framing p
  hFixBodyPunc : ∀ k l, ∀ x ∈ (B.S3.pkg.lift l).model.toThickened.thickening ∪
    Set.range (B.S3.pkg.lift l).punctureCap.disc.framing, φ k x = x
  hFixQNbhd : ∀ k, ∃ V : Set M, IsOpen V ∧ B.S3.pkg.q k ∈ V ∧ ∀ x ∈ V, φ k x = x
  hW'_small_fine : ∀ k, HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (φ k ∘ (B.S3.S.whitney k).framing))
  hW'_lf : LocallyFinite fun k => Set.range (φ k ∘ (B.S3.S.whitney k).framing)
  hW'_transverse : ∀ (k l : B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (φ k ∘ discCoreMap4D (B.S3.S.whitney k))
      (φ l ∘ discCoreMap4D (B.S3.S.whitney l)) x.1 y.1
  hW'_no_triple : ∀ (k l m : B.S3.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    φ k ((B.S3.S.whitney k).core x) = φ l ((B.S3.S.whitney l).core y) →
    φ k ((B.S3.S.whitney k).core x) ≠ φ m ((B.S3.S.whitney m).core z)
  sym_hit_unique : ∀ k, ∃ x : ClosedD2,
    φ k ((B.S3.S.whitney k).core x) = m1.sym_q k ∧
    IsManifoldTransverseAt 4 (φ k ∘ discCoreMap4D (B.S3.S.whitney k))
      (fun v : Euc 2 => (m1.S_sym k).extMap (sphereReflectTo symHitPole (sphereS2HemispherePlus v), 0))
      x.1 0 ∧
    (∀ u : SphereS2, ∀ y : ClosedD2,
      (m1.S_sym k).core u = φ k ((B.S3.S.whitney k).core y) → u = symHitPole ∧ y = x)
  sym_off_diag : ∀ k l, k ≠ l →
    Disjoint (Set.range (m1.S_sym k).framing) (Set.range (φ l ∘ (B.S3.S.whitney l).core))
  /-- **Explicit Claude Lead §1d Prerequisite (M0)**: finite transverse intersections between the
  fixed intermediate tubed caps `U.meridianA_tubed / U.meridianB_tubed` and the pushed Whitney
  discs `W'_l`. (Finiteness follows automatically by compactness of `ClosedD2 × ClosedD2`.) -/
  cap_whitney_transverse : ∀ k l (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (U.meridianB_tubed k) else discCoreMap4D (U.meridianA_tubed k))
      (φ l ∘ discCoreMap4D (B.S3.S.whitney l)) x.1 y.1
  cap_whitney_avoid_poles : ∀ k l (b : Bool) (x : ClosedD2),
    (if b then (U.meridianB_tubed k).core else (U.meridianA_tubed k).core) x ≠ m1.sym_q l ∧
    (if b then (U.meridianB_tubed k).core else (U.meridianA_tubed k).core) x ≠ B.S3.pkg.q l

/-- Canonical transported `SwarmW09Stage3Package` produced by `M2` via `swarmV5_m2_transport_of_diffeo`. -/
def SwarmV5M2PushedWhitney.S3'
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {B : SwarmW12PreparedStage3Bundle η_fill P A}
    {ε_off : B.S3.S.κ → Bool → ℝ}
    {U : SwarmW12UncondMeridianTubing B ε_off}
    {m1 : SwarmV5M1SymContractionFamily B U}
    (m2 : SwarmV5M2PushedWhitney B U m1) :
    SwarmW09Stage3Package η_fill P :=
  swarmV5_m2_transport_of_diffeo B m2.φ m2.hFixObs m2.hFixCollar m2.hFixBand m2.hFixBodyPunc
    m2.hFixQNbhd
    (fun k x hx y hy => (m2.hW'_small_fine k x hx y hy).trans_le
      (chainControlRadius_le_self (stage4PieceRadius_A3 η_fill) (by omega) (r x)))
    m2.hW'_lf m2.hW'_transverse m2.hW'_no_triple

/-- **Milestone M3 (`SwarmV5M3FinalTubedCaps`)**:
Final caps `capA, capB` obtained by piping `U.meridianA_tubed / U.meridianB_tubed` at each finite
transverse intersection with `m2.S3'.S.whitney l` into a parallel copy of `m1.S_sym l`, delivering
a complete `SwarmV5TubedCapsPackage m2.S3'` (including `capA/B_whitney_clear`, `capA/B_collar_clear`,
`capA/B_int_disj_core`, `cap_transverse`, `distinct_pair_fill`, `self_pair_fill`,
`transverse_small`, `transverse_lf`). -/
structure SwarmV5M3FinalTubedCaps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    {ε_off : B.S3.S.κ → Bool → ℝ}
    (U : SwarmW12UncondMeridianTubing B ε_off)
    (m1 : SwarmV5M1SymContractionFamily B U)
    (m2 : SwarmV5M2PushedWhitney B U m1) where
  caps : SwarmV5TubedCapsPackage m2.S3'

/-! ## Section 3: Gateable Prop-Level Milestones M1–M3 & Unconditional Master Assembly M4 -/

/-- Gateable Prop-level statement for **M1** (universally quantified over unified `(B, ε_off, U)`). -/
def SwarmV5M1Hyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (ε_off : B.S3.S.κ → Bool → ℝ) (_hε_off : ∀ k b, 0 < ε_off k b)
    (U : SwarmW12UncondMeridianTubing B ε_off),
    Nonempty (SwarmV5M1SymContractionFamily B U)

/-- Gateable Prop-level statement for **M2** (universally quantified over unified `(B, ε_off, U, m1)`). -/
def SwarmV5M2Hyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (ε_off : B.S3.S.κ → Bool → ℝ) (_hε_off : ∀ k b, 0 < ε_off k b)
    (U : SwarmW12UncondMeridianTubing B ε_off)
    (m1 : SwarmV5M1SymContractionFamily B U),
    Nonempty (SwarmV5M2PushedWhitney B U m1)

/-- Gateable Prop-level statement for **M3** (universally quantified over unified `(B, ε_off, U, m1, m2)`). -/
def SwarmV5M3Hyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (B : SwarmW12PreparedStage3Bundle η_fill P A)
    (ε_off : B.S3.S.κ → Bool → ℝ) (_hε_off : ∀ k b, 0 < ε_off k b)
    (U : SwarmW12UncondMeridianTubing B ε_off)
    (m1 : SwarmV5M1SymContractionFamily B U)
    (m2 : SwarmV5M2PushedWhitney B U m1),
    Nonempty (SwarmV5M3FinalTubedCaps B U m1 m2)

/-- **Milestone M4 Master Assembly (`swarmV5_m4_p1aWhitneyCompletionHyp_v5_canon_of_M1_M2_M3`)**:
Unconditionally wires `M1 + M2 + M3` atop Claude-gated `swarmW12_exists_preparedStage3Bundle`,
`swarmW12_exists_uncondMeridianTubing`, and `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`
to prove literal **`Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon`**! -/
theorem swarmV5_m4_p1aWhitneyCompletionHyp_v5_canon_of_M1_M2_M3
    (hM1 : SwarmV5M1Hyp) (hM2 : SwarmV5M2Hyp) (hM3 : SwarmV5M3Hyp) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨B⟩ := swarmW12_exists_preparedStage3Bundle η_fill P A
  obtain ⟨U⟩ := swarmW12_exists_uncondMeridianTubing B (fun _ _ => (1 : ℝ)) (fun _ _ => zero_lt_one)
  obtain ⟨m1⟩ := hM1 η_fill P A B (fun _ _ => (1 : ℝ)) (fun _ _ => zero_lt_one) U
  obtain ⟨m2⟩ := hM2 η_fill P A B (fun _ _ => (1 : ℝ)) (fun _ _ => zero_lt_one) U m1
  obtain ⟨m3⟩ := hM3 η_fill P A B (fun _ _ => (1 : ℝ)) (fun _ _ => zero_lt_one) U m1 m2
  exact ⟨m2.S3', B.hcoreF, fun i => by change (B.S3.S.G' i).core = _; rw [B.hG_eq], ⟨m3.caps⟩⟩

end V5M1M4Spec

end Poincare4DModern.Core
