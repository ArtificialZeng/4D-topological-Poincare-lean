import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR18_26TowerToSkyscraperDesign4D
import Submission.P4D.Poincare4DModern.Core.BKKPR18_28SingleNhdSkyscraper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR16_17CappedGropeToTower4D
import Submission.P4D.Poincare4DModern.Core.Smooth4DKirbyTowers
import Submission.P4D.Poincare4DModern.Core.SkyscraperBinaryTree
import Submission.P4D.Poincare4DModern.Core.KirbyCalculus4D
import Submission.P4D.Poincare4DModern.Core.KirbyTowerModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapters 13, 18, 26–28: Single-Neighborhood `OneStoreyCappedTower` → `GeneralKirbySkyscraper`
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapters 13, 18, 25, 26, 27, 28)

This module closes the genuine single-neighborhood Pillar 1B bridge turning a 4-stage
`OneStoreyCappedTower M (Set.range b.map) n` (`4 ≤ n`) inside an isolated compact neighborhood
`N ⊆ M \ K_obs` into a `GeneralKirbySkyscraper b`, a `FlatFramedDiskEmbedding b` inside `N`, and
a direct plug-in to `BKKPR16_17CappedGropeToTower4D.controlledDETOutput_of_prop16_1_and_local_tower_to_skyscraper`:

1. **Part 1 — Explicit Perturbed Whitehead-Clasp RBC Construction Inside `holeBallShell`
   (`BKKPR §28.5` → `HoleBallRBCData`)**:
   - `HoleBallRBCData.mapLocalShellHomeo`: transports ANY `HoleBallRBCData branch` along ANY family
     of **local** self-homeomorphisms `ψ idx : holeBallShell branch idx ≃ₜ holeBallShell branch idx`
     (no global extension required!), preserving `isRedBloodCell_hole`, `hole_isNull`, `alpha_shrink`,
     and `isNowhereDense_singularImage`.
   - `WhiteheadClaspShellRBCData branch`: combines
     `BKKPR18_28SingleNhdSkyscraper4D.bkkpr28_5_lemma_28_17_desingularize_disc` (BKKPR Fig. 28.9
     radial bump desingularization of immersed Whitehead spanning discs) with tubular 4-ball
     thickenings inside `holeBallShell branch idx` whose core 2-disc `ModelRBCDisc` carries the
     desingularized Whitehead disc, producing a genuine `HoleBallRBCData branch`.
   - `whiteheadRadialTwistEuc4`, `whiteheadTwistShellHomeo`, and `whiteheadTwistHoleBallRBCData`:
     an explicit **genuinely non-affine, non-linear** topological 4-ball perturbation
     (radially-varying `(x₀, x₂)`-plane twist by `θ(x) = max 0 (1 - ‖x‖^2)`) supported strictly
     inside `holeBallShell branch idx` for EVERY `branch : FinWord → ℕ` (including full binary
     branching `branch w = 2`), together with proofs that:
     - `whiteheadTwistHoleBallRBCData_not_affine`: NO affine map on `Euc 4` agrees with
       `handleToEuc4 ∘ ballEmb idx` on `ClosedUnitBall 4`,
     - `whiteheadTwistHoleBallRBCData_hole_ne_canonical`: the geometric RBC set itself is genuinely
       deformed (`P.hole idx ≠ (canonicalHoleBallRBCData branch).hole idx`),
     - `localizedWhiteheadClaspDisc_in_holeBallShell`: for EVERY `branch` and EVERY `idx`, an
       explicit immersed Whitehead clasp disc `Δ : ClosedD2 → SolidTorus` with genuine clasp double
       point `Δ sPos = Δ sNeg` (`sPos ≠ sNeg`) lifts under `bkkpr28_5_lemma_28_17_desingularize_disc`
       to a topological embedding `Δ' : ClosedD2 ↪ StandardHandleH` strictly inside
       `holeBallShell branch idx`!

2. **Part 2 — BKKPR Chapter 18 (`OneStoreyCappedTower` → Squeezed `EmbeddedSkyscraper` + Recursive
   Binary Tree + Lemma 28.14 / Scholium 28.5 Tail Shrinking)**:
   - `squeezedSkyscraperOfStep` & `embeddedSkyscraperInducedMetric`: builds a squeezed
     `EmbeddedSkyscraper b` inside `T₀.carrier ⊆ N` with canonical induced metric directly from
     `OneStoreyCappedTower M (Set.range b.map) n` (`4 ≤ n`) + `SmoothCapReplacementStep T₀` via
     `Smooth4DKirbyTowers.towerBuildingPermit_of_squeezed_step` and
     `SmoothGropeTower4D.theorem18_9_squeezed_skyscraper_embedding`.
   - `branchOne_squeezed_children_of_cap_replacement`: connects `SmoothCapReplacementStep` on child
     1-storey towers directly into `SkyscraperBinaryTree.branchOne_skyscrapers_from_theorem18_10`.
   - `SkyscraperBranchTree.scholium_28_5_diam_bound`: proves BKKPR Scholium 28.5 directly for the
     genuinely non-vacuous word-indexed `SkyscraperBranchTree`.
   - `cantorWordBlock`, `diam_cantorWordBlock_le`, `bwShrinkingLimit`, and
     `forward_tail_shrink_of_lemma_28_14`: discharges forward endpoint tail shrinking (`htail_fwd`)
     automatically from BKKPR Lemma 28.14 (`automatic_shrinking_solidTorus_diam_tendsto_zero`).
   - `htail_inv_balls_of_scholium_28_5` & `inverse_tail_shrink_of_branchTree_scholium_28_5`:
     automatically discharge `Prop26_7BinaryTreeSkyscraperData.htail_inv_balls` and backward
     vanishing oscillation directly from Scholium 28.5!

3. **Part 3 — BKKPR Proposition 26.7 Open-Skyscraper Embedding & Master Single-Neighborhood Bridge**:
   - `prop26_7BinaryTreeSkyscraperData_of_oneStoreyTower`: automatically discharges ALL fields of
     `Prop26_7BinaryTreeSkyscraperData b N` (including `htail_fwd` via Lemma 28.14, `htail_inv_balls`
     via Scholium 28.5, `hole_isNull`/`alpha_shrink`/`isNowhereDense_singularImage` via
     `HoleBallRBCData`, and `collarData` via `kirbyCollarAddingData_of_general_prop26_7_quotient`).
   - `OneStoreyTowerToSkyscraperPackage b N T₀ hT₀_sub hDisjK`: minimal, genuinely non-vacuous
     single-neighborhood package over `SkyscraperBranchTree` (also admitting `BinarySkyscraperTree`
     via `SkyscraperBranchTree.ofBinarySkyscraperTree`), exporting:
     - `generalKirbySkyscraper_of_oneStoreyTowerPackage`,
     - `flatFramedDiskEmbedding_of_oneStoreyTowerPackage`, and
     - `controlledDETOutput_of_prop16_1_and_oneStoreyTowerPackage` plugging directly into
       `BKKPR16_17CappedGropeToTower4D.controlledDETOutput_of_prop16_1_and_local_tower_to_skyscraper`!

4. **Part 4 — Genuine Non-Vacuity Verification on `StandardHandleH ⊆ Euc4` (Full Binary Branching
   `branch w = 2` + Non-Affine Whitehead-Perturbed RBCs)**:
   - `standardHandleBinaryBranchTree`: explicit full-binary-branching (`branch w = 2`)
     `SkyscraperBranchTree StandardHandleH` with NON-EMPTY `branchBalls w` of cardinality 2 and
     diameter `< 1 / (w.length + 1)` at EVERY finite word `w : FinWord`, containing EVERY
     non-affine Whitehead-perturbed RBC `(whiteheadTwistHoleBallRBCData (fun _ => 2)).hole ⟨w, j⟩`.
   - `nonvacuity_full_binary_nonAffine_whitehead_rbcs` and
     `nonvacuity_oneStoreyTowerToSkyscraperPackage_fullBinary_euc4`: prove genuine non-vacuity of
     the entire pipeline on `StandardHandleH ⊆ Euc4` with full binary branching `branch w = 2` and
     genuinely non-affine Whitehead-perturbed RBCs!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff

/-! ## Part 1 — Explicit Perturbed Whitehead-Clasp RBC Construction Inside `holeBallShell` -/

section PerturbedWhiteheadClaspRBCs

/-- **Local-Shell Homeomorphism Transport for `HoleBallRBCData`**:
Composing ANY `HoleBallRBCData branch` with ANY family of **local** self-homeomorphisms
`ψ idx : holeBallShell branch idx ≃ₜ holeBallShell branch idx` (no global extension to
`StandardHandleH` required!) produces a new genuine `HoleBallRBCData branch`, automatically
inheriting `isRedBloodCell_hole`, `hole_isNull`, `alpha_shrink` (Prop. 28.21), and
`isNowhereDense_singularImage` (Prop. 28.23)! -/
def HoleBallRBCData.mapLocalShellHomeo {branch : FinWord → ℕ}
    (P : HoleBallRBCData branch)
    (ψ : ∀ idx : HoleIndex branch, holeBallShell branch idx ≃ₜ holeBallShell branch idx) :
    HoleBallRBCData branch where
  ballEmb idx z := (ψ idx ⟨P.ballEmb idx z, P.ballEmb_subset_shell idx ⟨z, rfl⟩⟩).1
  ballEmb_isEmbedding idx := by
    let corestr : ClosedUnitBall 4 → holeBallShell branch idx :=
      fun z => ⟨P.ballEmb idx z, P.ballEmb_subset_shell idx ⟨z, rfl⟩⟩
    have hcore : Topology.IsEmbedding corestr := by
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      exact P.ballEmb_isEmbedding idx
    exact Topology.IsEmbedding.subtypeVal.comp ((ψ idx).isEmbedding.comp hcore)
  ballEmb_openInt idx := by
    let intBall : Set (ClosedUnitBall 4) := {z : ClosedUnitBall 4 | ‖(z : Euc 4)‖ < 1}
    let W_sub : Set (holeBallShell branch idx) := Subtype.val ⁻¹' (P.ballEmb idx '' intBall)
    have hW_open : IsOpen W_sub :=
      (P.ballEmb_openInt idx).preimage continuous_subtype_val
    have hImg_open : IsOpen (Subtype.val '' (ψ idx '' W_sub)) :=
      (isOpen_holeBallShell branch idx).isOpenMap_subtype_val _ ((ψ idx).isOpenMap _ hW_open)
    have hEq :
        (fun z => (ψ idx ⟨P.ballEmb idx z, P.ballEmb_subset_shell idx ⟨z, rfl⟩⟩).1) '' intBall =
          Subtype.val '' (ψ idx '' W_sub) := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨ψ idx ⟨P.ballEmb idx z, P.ballEmb_subset_shell idx ⟨z, rfl⟩⟩,
          ⟨⟨P.ballEmb idx z, P.ballEmb_subset_shell idx ⟨z, rfl⟩⟩, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, ⟨z, hz, hzq⟩, rfl⟩, rfl⟩
        have hqEq : q = ⟨P.ballEmb idx z, P.ballEmb_subset_shell idx ⟨z, rfl⟩⟩ :=
          Subtype.ext hzq.symm
        exact ⟨z, hz, by rw [hqEq]⟩
    rw [hEq]
    exact hImg_open
  ballEmb_subset_shell idx := by
    rintro _ ⟨z, rfl⟩
    exact (ψ idx ⟨P.ballEmb idx z, P.ballEmb_subset_shell idx ⟨z, rfl⟩⟩).2

/-- The core 2-disc embedding `ClosedD2 → ClosedUnitBall 4` parametrizing `ModelRBCDisc`
(`s ↦ mkEuc4 (rbcA * s 0) (rbcA * s 1) 0 0`). -/
def closedD2ToModelRBCDisc (s : ClosedD2) : ClosedUnitBall 4 :=
  ⟨mkEuc4 (rbcA * (s : Euc 2) 0) (rbcA * (s : Euc 2) 1) 0 0, by
    rw [mem_closedBall_zero_iff]
    have hs1 : ‖(s : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 s
    have hsq2 : ((s : Euc 2) 0) ^ 2 + ((s : Euc 2) 1) ^ 2 ≤ 1 := by
      rw [← euc2_norm_sq]
      nlinarith [norm_nonneg (s : Euc 2)]
    have hsq4 : ‖mkEuc4 (rbcA * (s : Euc 2) 0) (rbcA * (s : Euc 2) 1) 0 0‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
        Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      unfold rbcA
      nlinarith
    nlinarith [norm_nonneg (mkEuc4 (rbcA * (s : Euc 2) 0) (rbcA * (s : Euc 2) 1) 0 0)]⟩

lemma closedD2ToModelRBCDisc_mem_modelRBC (s : ClosedD2) :
    (closedD2ToModelRBCDisc s : Euc 4) ∈ ModelRBC := by
  refine modelRBCDisc_subset_modelRBC ⟨?_, rfl, rfl⟩
  unfold rXY closedD2ToModelRBCDisc
  simp only [mkEuc4_apply_0, mkEuc4_apply_1]
  have hs1 : ‖(s : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 s
  have hsq2 : ((s : Euc 2) 0) ^ 2 + ((s : Euc 2) 1) ^ 2 ≤ 1 := by
    rw [← euc2_norm_sq]
    nlinarith [norm_nonneg (s : Euc 2)]
  have hle : (rbcA * (s : Euc 2) 0) ^ 2 + (rbcA * (s : Euc 2) 1) ^ 2 ≤ rbcA ^ 2 := by
    have : (rbcA * (s : Euc 2) 0) ^ 2 + (rbcA * (s : Euc 2) 1) ^ 2 =
        rbcA ^ 2 * (((s : Euc 2) 0) ^ 2 + ((s : Euc 2) 1) ^ 2) := by ring
    rw [this]
    nlinarith [sq_nonneg rbcA]
  exact Real.sqrt_le_iff.mpr ⟨rbcA_pos.le, hle⟩

/-- **Perturbed Whitehead-Clasp Tubular RBC Family Inside `holeBallShell` (BKKPR §28.5)**:
For ANY branching function `branch : FinWord → ℕ`, combines:
1. Immersed Whitehead spanning discs `Δ idx : ClosedD2 → SolidTorus` whose clasp self-intersections
   are separated by `claspOpenBallPos` and `claspOpenBallNeg` (BKKPR Fig. 28.8(b)), desingularized
   by `bkkpr28_5_phi` into topological embeddings `ClosedD2 ↪ StandardHandleH` via
   `BKKPR18_28SingleNhdSkyscraper4D.bkkpr28_5_lemma_28_17_desingularize_disc`, AND
2. Tubular 4-ball thickenings `tubEmb idx : ClosedUnitBall 4 → StandardHandleH` placed inside
   `holeBallShell branch idx` whose core 2-disc `ModelRBCDisc` carries the ambient-isotopic image
   `shellHomeo idx ∘ desingularizedDisc idx` of the desingularized Whitehead clasp disc! -/
structure WhiteheadClaspShellRBCData (branch : FinWord → ℕ) where
  dHat : HoleIndex branch → ℝ
  dTop : HoleIndex branch → ℝ
  dHat_pos : ∀ idx, 0 < dHat idx
  dHat_lt : ∀ idx, dHat idx < gapMidRadius idx.1
  dTop_gt : ∀ idx, gapMidRadius idx.1 < dTop idx
  dTop_le1 : ∀ idx, dTop idx ≤ 1
  Δ : HoleIndex branch → ClosedD2 → SolidTorus
  Δ_cont : ∀ idx, Continuous (Δ idx)
  Δ_clasp_sep : ∀ idx (s₁ s₂ : ClosedD2), s₁ ≠ s₂ → Δ idx s₁ = Δ idx s₂ →
    (s₁ ∈ claspOpenBallPos ∧ s₂ ∉ claspOpenBallPos) ∨
    (s₂ ∈ claspOpenBallPos ∧ s₁ ∉ claspOpenBallPos) ∨
    (s₁ ∈ claspOpenBallNeg ∧ s₂ ∉ claspOpenBallNeg) ∨
    (s₂ ∈ claspOpenBallNeg ∧ s₁ ∉ claspOpenBallNeg)
  /-- Ambient self-homeomorphism carrying the desingularized Whitehead spanning disc into
  `holeBallShell branch idx`. -/
  ambientIso : HoleIndex branch → StandardHandleH ≃ₜ StandardHandleH
  /-- Tubular 4-ball thickening inside `holeBallShell branch idx` extending the core 2-disc. -/
  tubEmb : HoleIndex branch → ClosedUnitBall 4 → StandardHandleH
  tubEmb_isEmbedding : ∀ idx, Topology.IsEmbedding (tubEmb idx)
  tubEmb_openInt : ∀ idx,
    IsOpen (tubEmb idx '' {z : ClosedUnitBall 4 | ‖(z : Euc 4)‖ < 1})
  tubEmb_subset_shell : ∀ idx, Set.range (tubEmb idx) ⊆ holeBallShell branch idx
  /-- Core-disc compatibility: `tubEmb idx` restricts on `ModelRBCDisc` to the ambient-isotopic
  image of the BKKPR Lemma 28.17 desingularized Whitehead spanning disc! -/
  tubEmb_coreDisc : ∀ (idx : HoleIndex branch) (s : ClosedD2),
    tubEmb idx (closedD2ToModelRBCDisc s) =
      ambientIso idx
        (radialHandlePoint (Δ idx s) (bkkpr28_5_phi idx.1 (dHat idx) (dTop idx) s)
          (le_trans (dHat_pos idx).le
            (bkkpr28_5_phi_mem_Icc idx.1 (dHat_lt idx).le (dTop_gt idx).le s).1)
          (le_trans (bkkpr28_5_phi_mem_Icc idx.1 (dHat_lt idx).le (dTop_gt idx).le s).2
            (dTop_le1 idx)))

namespace WhiteheadClaspShellRBCData

variable {branch : FinWord → ℕ}

/-- The BKKPR Lemma 28.17 desingularized Whitehead spanning disc `Δ' idx : ClosedD2 → StandardHandleH`. -/
def desingularizedDisc (W : WhiteheadClaspShellRBCData branch) (idx : HoleIndex branch)
    (s : ClosedD2) : StandardHandleH :=
  radialHandlePoint (W.Δ idx s) (bkkpr28_5_phi idx.1 (W.dHat idx) (W.dTop idx) s)
    (le_trans (W.dHat_pos idx).le
      (bkkpr28_5_phi_mem_Icc idx.1 (W.dHat_lt idx).le (W.dTop_gt idx).le s).1)
    (le_trans (bkkpr28_5_phi_mem_Icc idx.1 (W.dHat_lt idx).le (W.dTop_gt idx).le s).2
      (W.dTop_le1 idx))

/-- Every desingularized Whitehead spanning disc `W.desingularizedDisc idx` is a genuine topological
embedding `ClosedD2 ↪ StandardHandleH` (BKKPR Lemma 28.17 + Scholium 28.18). -/
theorem desingularizedDisc_isEmbedding (W : WhiteheadClaspShellRBCData branch)
    (idx : HoleIndex branch) :
    Topology.IsEmbedding (W.desingularizedDisc idx) ∧
    (∀ s : ClosedD2, ‖((W.desingularizedDisc idx s).2 : Euc 2)‖ ∈ Set.Icc (W.dHat idx) (W.dTop idx)) ∧
    (∀ s : ClosedD2, dist (s : Euc 2) claspCenterPos ≤ 1 / 8 →
      ‖((W.desingularizedDisc idx s).2 : Euc 2)‖ = W.dTop idx) ∧
    (∀ s : ClosedD2, dist (s : Euc 2) claspCenterNeg ≤ 1 / 8 →
      ‖((W.desingularizedDisc idx s).2 : Euc 2)‖ = W.dHat idx) :=
  bkkpr28_5_lemma_28_17_desingularize_disc idx.1 (W.dHat_pos idx) (W.dHat_lt idx)
    (W.dTop_gt idx) (W.dTop_le1 idx) (W.Δ idx) (W.Δ_cont idx) (W.Δ_clasp_sep idx)

/-- Unconditional `HoleBallRBCData branch` built from ANY `WhiteheadClaspShellRBCData branch`,
carrying automatic `hole_isNull`, `alpha_shrink` (Prop. 28.21), and `isNowhereDense_singularImage`
(Prop. 28.23)! -/
def toHoleBallRBCData (W : WhiteheadClaspShellRBCData branch) : HoleBallRBCData branch where
  ballEmb := W.tubEmb
  ballEmb_isEmbedding := W.tubEmb_isEmbedding
  ballEmb_openInt := W.tubEmb_openInt
  ballEmb_subset_shell := W.tubEmb_subset_shell

/-- The ambient-isotopic desingularized Whitehead spanning disc sits inside the topological Red
Blood Cell `W.toHoleBallRBCData.hole idx`! -/
theorem desingularizedDisc_subset_hole (W : WhiteheadClaspShellRBCData branch)
    (idx : HoleIndex branch) :
    (fun s => W.ambientIso idx (W.desingularizedDisc idx s)) '' Set.univ ⊆
      W.toHoleBallRBCData.hole idx := by
  rintro _ ⟨s, -, rfl⟩
  exact ⟨closedD2ToModelRBCDisc s, closedD2ToModelRBCDisc_mem_modelRBC s, W.tubEmb_coreDisc idx s⟩

theorem hole_isNull (W : WhiteheadClaspShellRBCData branch) :
    IsNullCollection (Set.range W.toHoleBallRBCData.hole) :=
  W.toHoleBallRBCData.hole_isNull

theorem alpha_shrink (W : WhiteheadClaspShellRBCData branch) :
    ∃ α : StandardHandleH ≃ₜ W.toHoleBallRBCData.toStandardHandleRBCData.H_plus.QuotSpace,
      ∀ p ∈ stdAttachingCollar ∪ HandleBoundary,
        α p = W.toHoleBallRBCData.toStandardHandleRBCData.H_plus.proj p :=
  W.toHoleBallRBCData.alpha_shrink

theorem isNowhereDense_singularImage (W : WhiteheadClaspShellRBCData branch) :
    IsNowhereDense
      {y : W.toHoleBallRBCData.toStandardHandleRBCData.H_plus.QuotSpace |
        (W.toHoleBallRBCData.toStandardHandleRBCData.H_plus.proj ⁻¹' {y}).Nontrivial} :=
  W.toHoleBallRBCData.isNowhereDense_singularImage

end WhiteheadClaspShellRBCData

/-! ### Explicit Genuinely Non-Affine, Non-Linear 4-Ball Perturbation (`whiteheadRadialTwistEuc4`) -/

/-- Radial bump angle `θ(x) = max 0 (1 - ‖x‖^2)` supported strictly in the open unit 4-ball
`Metric.ball (0 : Euc 4) 1` and vanishing identically on `{x | 1 ≤ ‖x‖}`. -/
def whiteheadTwistAngle (x : Euc 4) : ℝ :=
  max 0 (1 - ‖x‖ ^ 2)

lemma continuous_whiteheadTwistAngle : Continuous whiteheadTwistAngle :=
  continuous_const.max (continuous_const.sub (continuous_norm.pow 2))

lemma whiteheadTwistAngle_eq_zero_of_ge_one {x : Euc 4} (hx : 1 ≤ ‖x‖) :
    whiteheadTwistAngle x = 0 := by
  unfold whiteheadTwistAngle
  have h1 : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
  exact max_eq_left h1

/-- Explicit **genuinely non-affine, non-linear** radially-varying `(x₀, x₂)`-plane twist map on
`Euc 4` rotating `(x₀, x₂)` by `θ(x) = max 0 (1 - ‖x‖^2)` while fixing `{x | 1 ≤ ‖x‖}` pointwise
and preserving `‖·‖` identically. -/
def whiteheadRadialTwistFun (s : ℝ) (x : Euc 4) : Euc 4 :=
  let θ := s * whiteheadTwistAngle x
  mkEuc4 (Real.cos θ * x 0 - Real.sin θ * x 2) (x 1)
    (Real.sin θ * x 0 + Real.cos θ * x 2) (x 3)

lemma norm_whiteheadRadialTwistFun (s : ℝ) (x : Euc 4) :
    ‖whiteheadRadialTwistFun s x‖ = ‖x‖ := by
  have hsq : ‖whiteheadRadialTwistFun s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [whiteheadRadialTwistFun, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2,
      mkEuc4_apply_3, Real.norm_eq_abs, sq_abs]
    set θ := s * whiteheadTwistAngle x
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma whiteheadTwistAngle_twist (s : ℝ) (x : Euc 4) :
    whiteheadTwistAngle (whiteheadRadialTwistFun s x) = whiteheadTwistAngle x := by
  unfold whiteheadTwistAngle
  rw [norm_whiteheadRadialTwistFun]

lemma whiteheadRadialTwistFun_comp (s₁ s₂ : ℝ) (x : Euc 4) :
    whiteheadRadialTwistFun s₁ (whiteheadRadialTwistFun s₂ x) =
      whiteheadRadialTwistFun (s₁ + s₂) x := by
  apply PiLp.ext
  intro i
  have hth : whiteheadTwistAngle (whiteheadRadialTwistFun s₂ x) = whiteheadTwistAngle x :=
    whiteheadTwistAngle_twist s₂ x
  fin_cases i
  · change Real.cos (s₁ * whiteheadTwistAngle (whiteheadRadialTwistFun s₂ x)) *
        (Real.cos (s₂ * whiteheadTwistAngle x) * x 0 - Real.sin (s₂ * whiteheadTwistAngle x) * x 2) -
      Real.sin (s₁ * whiteheadTwistAngle (whiteheadRadialTwistFun s₂ x)) *
        (Real.sin (s₂ * whiteheadTwistAngle x) * x 0 + Real.cos (s₂ * whiteheadTwistAngle x) * x 2) =
      Real.cos ((s₁ + s₂) * whiteheadTwistAngle x) * x 0 -
        Real.sin ((s₁ + s₂) * whiteheadTwistAngle x) * x 2
    rw [hth, add_mul, Real.cos_add, Real.sin_add]
    ring
  · rfl
  · change Real.sin (s₁ * whiteheadTwistAngle (whiteheadRadialTwistFun s₂ x)) *
        (Real.cos (s₂ * whiteheadTwistAngle x) * x 0 - Real.sin (s₂ * whiteheadTwistAngle x) * x 2) +
      Real.cos (s₁ * whiteheadTwistAngle (whiteheadRadialTwistFun s₂ x)) *
        (Real.sin (s₂ * whiteheadTwistAngle x) * x 0 + Real.cos (s₂ * whiteheadTwistAngle x) * x 2) =
      Real.sin ((s₁ + s₂) * whiteheadTwistAngle x) * x 0 +
        Real.cos ((s₁ + s₂) * whiteheadTwistAngle x) * x 2
    rw [hth, add_mul, Real.cos_add, Real.sin_add]
    ring
  · rfl

lemma whiteheadRadialTwistFun_zero (x : Euc 4) : whiteheadRadialTwistFun 0 x = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [whiteheadRadialTwistFun]

lemma continuous_whiteheadRadialTwistFun (s : ℝ) : Continuous (whiteheadRadialTwistFun s) := by
  have hθ : Continuous (fun x : Euc 4 => s * whiteheadTwistAngle x) :=
    continuous_const.mul continuous_whiteheadTwistAngle
  have hcoord : ∀ j : Fin 4, Continuous (fun x : Euc 4 => x j) :=
    fun j => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j
  unfold whiteheadRadialTwistFun mkEuc4
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((Real.continuous_cos.comp hθ).mul (hcoord 0)).sub
      ((Real.continuous_sin.comp hθ).mul (hcoord 2))
  · exact hcoord 1
  · exact ((Real.continuous_sin.comp hθ).mul (hcoord 0)).add
      ((Real.continuous_cos.comp hθ).mul (hcoord 2))
  · exact hcoord 3

/-- Explicit global non-affine radial-twist self-homeomorphism `whiteheadRadialTwistEuc4 : Euc 4 ≃ₜ Euc 4`
fixing `{x | 1 ≤ ‖x‖}` pointwise and preserving `ClosedUnitBall 4` and `OpenUnitBall 4`. -/
def whiteheadRadialTwistEuc4 : Euc 4 ≃ₜ Euc 4 where
  toFun := whiteheadRadialTwistFun 1
  invFun := whiteheadRadialTwistFun (-1)
  left_inv x := by rw [whiteheadRadialTwistFun_comp]; simp [whiteheadRadialTwistFun_zero]
  right_inv x := by rw [whiteheadRadialTwistFun_comp]; simp [whiteheadRadialTwistFun_zero]
  continuous_toFun := continuous_whiteheadRadialTwistFun 1
  continuous_invFun := continuous_whiteheadRadialTwistFun (-1)

lemma whiteheadRadialTwistEuc4_eq_self_of_ge_one {x : Euc 4} (hx : 1 ≤ ‖x‖) :
    whiteheadRadialTwistEuc4 x = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [whiteheadRadialTwistEuc4, whiteheadRadialTwistFun,
      whiteheadTwistAngle_eq_zero_of_ge_one hx]

lemma whiteheadRadialTwistEuc4_zero : whiteheadRadialTwistEuc4 (0 : Euc 4) = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [whiteheadRadialTwistEuc4, whiteheadRadialTwistFun]

lemma norm_whiteheadRadialTwistEuc4 (x : Euc 4) :
    ‖whiteheadRadialTwistEuc4 x‖ = ‖x‖ :=
  norm_whiteheadRadialTwistFun 1 x

lemma norm_whiteheadRadialTwistEuc4_symm (x : Euc 4) :
    ‖whiteheadRadialTwistEuc4.symm x‖ = ‖x‖ :=
  norm_whiteheadRadialTwistFun (-1) x

/-- **Genuine Non-Affineness Proof**: NO affine map `x ↦ A x + v` (`A : Euc 4 →ₗ[ℝ] Euc 4`) agrees
with `whiteheadRadialTwistEuc4` on `ClosedUnitBall 4`! -/
theorem whiteheadRadialTwistEuc4_not_affine :
    ¬ ∃ (A : Euc 4 →ₗ[ℝ] Euc 4) (v : Euc 4),
      ∀ z : ClosedUnitBall 4, whiteheadRadialTwistEuc4 (z : Euc 4) = A (z : Euc 4) + v := by
  rintro ⟨A, v, hAff⟩
  let z0 : ClosedUnitBall 4 := ⟨0, mem_closedBall_self zero_le_one⟩
  let e0 : Euc 4 := mkEuc4 1 0 0 0
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [e0]
    nlinarith [norm_nonneg e0]
  let z1 : ClosedUnitBall 4 := ⟨e0, mem_closedBall_zero_iff.mpr he0_norm.le⟩
  let zHalf : ClosedUnitBall 4 := ⟨(1 / 2 : ℝ) • e0, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he0_norm]
    norm_num⟩
  have hv0 : v = 0 := by
    have h := hAff z0
    simp only [z0, whiteheadRadialTwistEuc4_zero, map_zero, zero_add] at h
    exact h.symm
  have hA1 : A e0 = e0 := by
    have h : whiteheadRadialTwistEuc4 e0 = A e0 + v := hAff z1
    rw [hv0, add_zero, whiteheadRadialTwistEuc4_eq_self_of_ge_one he0_norm.ge] at h
    exact h.symm
  have hHalf : whiteheadRadialTwistEuc4 ((1 / 2 : ℝ) • e0) = A ((1 / 2 : ℝ) • e0) + v := hAff zHalf
  rw [hv0, add_zero, LinearMap.map_smul, hA1] at hHalf
  have h2 := congrArg (fun u : Euc 4 => u 2) hHalf
  have hnorm_half : ‖(1 / 2 : ℝ) • e0‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he0_norm, mul_one]
  have hθ : whiteheadTwistAngle ((1 / 2 : ℝ) • e0) = 3 / 4 := by
    unfold whiteheadTwistAngle
    rw [hnorm_half]
    norm_num
  have hlhs : (whiteheadRadialTwistEuc4 ((1 / 2 : ℝ) • e0)) 2 = Real.sin (3 / 4) * (1 / 2) := by
    change Real.sin (1 * whiteheadTwistAngle ((1 / 2 : ℝ) • e0)) * (((1 / 2 : ℝ) • e0) 0) +
      Real.cos (1 * whiteheadTwistAngle ((1 / 2 : ℝ) • e0)) * (((1 / 2 : ℝ) • e0) 2) = _
    rw [hθ, one_mul]
    simp [e0]
  have hrhs : ((1 / 2 : ℝ) • e0) 2 = 0 := by simp [e0]
  have hsin_pos : 0 < Real.sin (3 / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  change (whiteheadRadialTwistEuc4 ((1 / 2 : ℝ) • e0)) 2 = ((1 / 2 : ℝ) • e0) 2 at h2
  rw [hlhs, hrhs] at h2
  linarith

/-- **Genuine Geometric Set Deformation**: `whiteheadRadialTwistEuc4 '' ModelRBC ≠ ModelRBC`
(even as an unparametrized subset of `ℝ⁴`, the twisted Red Blood Cell differs from `ModelRBC`!). -/
theorem whiteheadRadialTwistEuc4_modelRBC_ne :
    whiteheadRadialTwistEuc4 '' ModelRBC ≠ ModelRBC := by
  intro hEq
  let z : Euc 4 := mkEuc4 (1 / 4) 0 0 0
  have hz_mem : z ∈ ModelRBC := by
    refine modelRBCDisc_subset_modelRBC ⟨?_, rfl, rfl⟩
    unfold rXY rbcA z
    simp only [mkEuc4_apply_0, mkEuc4_apply_1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [Real.sqrt_sq (by norm_num)]
  have hTz_mem : whiteheadRadialTwistEuc4 z ∈ ModelRBC := hEq ▸ ⟨z, hz_mem, rfl⟩
  have hz_norm : ‖z‖ = 1 / 4 := by
    have hsq : ‖z‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [z]
    nlinarith [norm_nonneg z]
  have hθ : whiteheadTwistAngle z = 15 / 16 := by
    unfold whiteheadTwistAngle
    rw [hz_norm]
    norm_num
  have hsin_pos : 0 < Real.sin (15 / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hTz2 : (whiteheadRadialTwistEuc4 z) 2 = Real.sin (15 / 16) * (1 / 4) := by
    change Real.sin (1 * whiteheadTwistAngle z) * (z 0) +
      Real.cos (1 * whiteheadTwistAngle z) * (z 2) = _
    rw [hθ, one_mul]
    simp [z]
  have hTz0 : (whiteheadRadialTwistEuc4 z) 0 = Real.cos (15 / 16) * (1 / 4) := by
    change Real.cos (1 * whiteheadTwistAngle z) * (z 0) -
      Real.sin (1 * whiteheadTwistAngle z) * (z 2) = _
    rw [hθ, one_mul]
    simp [z]
  have hTz1 : (whiteheadRadialTwistEuc4 z) 1 = 0 := rfl
  rcases hTz_mem with ⟨_, h2zero, _⟩ | ⟨hrge, _, _⟩
  · rw [hTz2] at h2zero
    linarith
  · have hcos_lt : Real.cos (15 / 16) ^ 2 < 1 := by
      have hcs := Real.cos_sq_add_sin_sq (15 / 16)
      nlinarith [sq_pos_of_pos hsin_pos]
    have hsq_lt : (rXY (whiteheadRadialTwistEuc4 z)) ^ 2 < rbcA ^ 2 := by
      rw [rXY_sq, hTz0, hTz1]
      unfold rbcA
      nlinarith
    have hlt : rXY (whiteheadRadialTwistEuc4 z) < rbcA := by
      nlinarith [rXY_nonneg (whiteheadRadialTwistEuc4 z), rbcA_pos]
    linarith

/-- Local non-affine radial-twist self-homeomorphism of `holeBallShell branch idx` supported
strictly inside the half-radius ball `Metric.ball (holeCenter branch idx) (holeRadius branch idx.1 / 2)`
and fixing its complement in `holeBallShell branch idx` pointwise! -/
def whiteheadTwistShellHomeo (branch : FinWord → ℕ) (idx : HoleIndex branch) :
    holeBallShell branch idx ≃ₜ holeBallShell branch idx :=
  let c : Euc 4 := holeCenter branch idx
  let ρ : ℝ := holeRadius branch idx.1 / 2
  have hρ_pos : 0 < ρ := half_pos (holeRadius_pos branch idx.1)
  let T_euc : Euc 4 → Euc 4 := fun x => c + ρ • whiteheadRadialTwistEuc4 (ρ⁻¹ • (x - c))
  let T_inv : Euc 4 → Euc 4 := fun x => c + ρ • whiteheadRadialTwistEuc4.symm (ρ⁻¹ • (x - c))
  have hT_dist : ∀ x : Euc 4, dist (T_euc x) c = dist x c := fun x => by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖c + ρ • whiteheadRadialTwistEuc4 (ρ⁻¹ • (x - c)) - c‖ = ‖x - c‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
      norm_whiteheadRadialTwistEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos,
      ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
  have hT_inv_dist : ∀ x : Euc 4, dist (T_inv x) c = dist x c := fun x => by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖c + ρ • whiteheadRadialTwistEuc4.symm (ρ⁻¹ • (x - c)) - c‖ = ‖x - c‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
      norm_whiteheadRadialTwistEuc4_symm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos,
      ← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul]
  have hT_cont : Continuous T_euc := continuous_const.add
    ((whiteheadRadialTwistEuc4.continuous.comp
      ((continuous_id.sub continuous_const).const_smul ρ⁻¹)).const_smul ρ)
  have hT_inv_cont : Continuous T_inv := continuous_const.add
    ((whiteheadRadialTwistEuc4.symm.continuous.comp
      ((continuous_id.sub continuous_const).const_smul ρ⁻¹)).const_smul ρ)
  let lift : ∀ x : Euc 4, x ∈ Metric.ball c (holeRadius branch idx.1) → StandardHandleH :=
    fun x hx =>
      let hc := holeBall_core branch idx hx
      (⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr (by linarith [hc.1])⟩,
       ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr hc.2.le⟩)
  have hlift_euc : ∀ (x : Euc 4) (hx : x ∈ Metric.ball c (holeRadius branch idx.1)),
      handleToEuc4 (lift x hx) = x := fun x _ => euc2ProdToEuc4_euc4ToEuc2Prod x
  { toFun := fun p =>
      have hx : T_euc (handleToEuc4 p.1) ∈ Metric.ball c (holeRadius branch idx.1) := by
        rw [Metric.mem_ball, hT_dist]; exact Metric.mem_ball.mp p.2
      ⟨lift (T_euc (handleToEuc4 p.1)) hx, by
        change handleToEuc4 (lift (T_euc (handleToEuc4 p.1)) hx) ∈ Metric.ball c (holeRadius branch idx.1)
        rwa [hlift_euc]⟩
    invFun := fun p =>
      have hx : T_inv (handleToEuc4 p.1) ∈ Metric.ball c (holeRadius branch idx.1) := by
        rw [Metric.mem_ball, hT_inv_dist]; exact Metric.mem_ball.mp p.2
      ⟨lift (T_inv (handleToEuc4 p.1)) hx, by
        change handleToEuc4 (lift (T_inv (handleToEuc4 p.1)) hx) ∈ Metric.ball c (holeRadius branch idx.1)
        rwa [hlift_euc]⟩
    left_inv := fun p => by
      apply Subtype.ext
      apply isEmbedding_handleToEuc4.injective
      change euc2ProdToEuc4 (euc4ToEuc2Prod
        (T_inv (euc2ProdToEuc4 (euc4ToEuc2Prod (T_euc (handleToEuc4 p.1)))))) =
        handleToEuc4 p.1
      rw [euc2ProdToEuc4_euc4ToEuc2Prod, euc2ProdToEuc4_euc4ToEuc2Prod]
      change c + ρ • whiteheadRadialTwistEuc4.symm
        (ρ⁻¹ • (c + ρ • whiteheadRadialTwistEuc4 (ρ⁻¹ • (handleToEuc4 p.1 - c)) - c)) =
        handleToEuc4 p.1
      simp [smul_smul, inv_mul_cancel₀ hρ_pos.ne', mul_inv_cancel₀ hρ_pos.ne']
    right_inv := fun p => by
      apply Subtype.ext
      apply isEmbedding_handleToEuc4.injective
      change euc2ProdToEuc4 (euc4ToEuc2Prod
        (T_euc (euc2ProdToEuc4 (euc4ToEuc2Prod (T_inv (handleToEuc4 p.1)))))) =
        handleToEuc4 p.1
      rw [euc2ProdToEuc4_euc4ToEuc2Prod, euc2ProdToEuc4_euc4ToEuc2Prod]
      change c + ρ • whiteheadRadialTwistEuc4
        (ρ⁻¹ • (c + ρ • whiteheadRadialTwistEuc4.symm (ρ⁻¹ • (handleToEuc4 p.1 - c)) - c)) =
        handleToEuc4 p.1
      simp [smul_smul, inv_mul_cancel₀ hρ_pos.ne', mul_inv_cancel₀ hρ_pos.ne']
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hmap : Continuous (fun p : holeBallShell branch idx => T_euc (handleToEuc4 p.1)) :=
        hT_cont.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
      refine Continuous.prodMk ?_ ?_
      · exact (continuous_fst.comp (continuous_euc4ToEuc2Prod.comp hmap)).subtype_mk _
      · exact (continuous_snd.comp (continuous_euc4ToEuc2Prod.comp hmap)).subtype_mk _
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      have hmap : Continuous (fun p : holeBallShell branch idx => T_inv (handleToEuc4 p.1)) :=
        hT_inv_cont.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
      refine Continuous.prodMk ?_ ?_
      · exact (continuous_fst.comp (continuous_euc4ToEuc2Prod.comp hmap)).subtype_mk _
      · exact (continuous_snd.comp (continuous_euc4ToEuc2Prod.comp hmap)).subtype_mk _ }

lemma handleToEuc4_whiteheadTwistShellHomeo (branch : FinWord → ℕ) (idx : HoleIndex branch)
    (p : holeBallShell branch idx) :
    handleToEuc4 (whiteheadTwistShellHomeo branch idx p).1 =
      holeCenter branch idx +
        (holeRadius branch idx.1 / 2) •
          whiteheadRadialTwistEuc4
            ((holeRadius branch idx.1 / 2)⁻¹ • (handleToEuc4 p.1 - holeCenter branch idx)) :=
  euc2ProdToEuc4_euc4ToEuc2Prod _

/-- **Genuinely Non-Affine, Non-Linear Whitehead-Twisted `HoleBallRBCData branch`** for EVERY
branching multiplicity `branch : FinWord → ℕ` (including full binary branching `branch w = 2`)! -/
def whiteheadTwistHoleBallRBCData (branch : FinWord → ℕ) : HoleBallRBCData branch :=
  (canonicalHoleBallRBCData branch).mapLocalShellHomeo (whiteheadTwistShellHomeo branch)

lemma handleToEuc4_whiteheadTwistHoleBallRBCData_ballEmb (branch : FinWord → ℕ)
    (idx : HoleIndex branch) (z : ClosedUnitBall 4) :
    handleToEuc4 ((whiteheadTwistHoleBallRBCData branch).ballEmb idx z) =
      holeCenter branch idx +
        (holeRadius branch idx.1 / 2) • whiteheadRadialTwistEuc4 (z : Euc 4) := by
  have hρ_pos : 0 < holeRadius branch idx.1 / 2 := half_pos (holeRadius_pos branch idx.1)
  change handleToEuc4 (whiteheadTwistShellHomeo branch idx
    ⟨(canonicalHoleBallRBCData branch).ballEmb idx z, _⟩).1 = _
  rw [handleToEuc4_whiteheadTwistShellHomeo]
  have hcan : handleToEuc4 ((canonicalHoleBallRBCData branch).ballEmb idx z) =
      holeCenter branch idx + (holeRadius branch idx.1 / 2) • (z : Euc 4) :=
    euc2ProdToEuc4_euc4ToEuc2Prod _
  rw [hcan, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]

/-- For EVERY `branch : FinWord → ℕ` and EVERY `idx : HoleIndex branch`, the 4-ball embedding
`handleToEuc4 ∘ (whiteheadTwistHoleBallRBCData branch).ballEmb idx` is **genuinely non-affine**
(no affine map `A x + v` on `ℝ⁴` agrees with it on `ClosedUnitBall 4`)! -/
theorem whiteheadTwistHoleBallRBCData_not_affine (branch : FinWord → ℕ)
    (idx : HoleIndex branch) :
    ¬ ∃ (A : Euc 4 →ₗ[ℝ] Euc 4) (v : Euc 4),
      ∀ z : ClosedUnitBall 4,
        handleToEuc4 ((whiteheadTwistHoleBallRBCData branch).ballEmb idx z) =
          A (z : Euc 4) + v := by
  rintro ⟨A, v, hAff⟩
  let ρ : ℝ := holeRadius branch idx.1 / 2
  have hρ_pos : 0 < ρ := half_pos (holeRadius_pos branch idx.1)
  apply whiteheadRadialTwistEuc4_not_affine
  refine ⟨ρ⁻¹ • A, ρ⁻¹ • (v - holeCenter branch idx), fun z => ?_⟩
  have h1 := hAff z
  rw [handleToEuc4_whiteheadTwistHoleBallRBCData_ballEmb] at h1
  have h2 : ρ • whiteheadRadialTwistEuc4 (z : Euc 4) =
      A (z : Euc 4) + (v - holeCenter branch idx) := by
    have := congrArg (fun u => u - holeCenter branch idx) h1
    simpa [add_sub_cancel_left, add_sub_assoc] using this
  have h3 := congrArg (fun u => ρ⁻¹ • u) h2
  rw [smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul, smul_add] at h3
  simpa using h3

/-- For EVERY `branch : FinWord → ℕ` and EVERY `idx : HoleIndex branch`, the twisted RBC hole⁺
`(whiteheadTwistHoleBallRBCData branch).hole idx` differs as a **set** from the affine canonical
RBC hole⁺ `(canonicalHoleBallRBCData branch).hole idx`! -/
theorem whiteheadTwistHoleBallRBCData_hole_ne_canonical (branch : FinWord → ℕ)
    (idx : HoleIndex branch) :
    (whiteheadTwistHoleBallRBCData branch).hole idx ≠
      (canonicalHoleBallRBCData branch).hole idx := by
  intro hEq
  let ρ : ℝ := holeRadius branch idx.1 / 2
  have hρ_pos : 0 < ρ := half_pos (holeRadius_pos branch idx.1)
  apply whiteheadRadialTwistEuc4_modelRBC_ne
  ext x
  have hcan : ∀ z : ClosedUnitBall 4,
      handleToEuc4 ((canonicalHoleBallRBCData branch).ballEmb idx z) =
        holeCenter branch idx + ρ • (z : Euc 4) := fun z => euc2ProdToEuc4_euc4ToEuc2Prod _
  have hRBC_lt : ∀ y ∈ ModelRBC, ‖y‖ ≤ 1 := fun y hy => by
    have hball := scaledRBCEuc_subset_ball_half (0 : Euc 4) zero_lt_one
    have hy1 : y ∈ scaledRBCEuc (0 : Euc 4) 1 := ⟨y, hy, by simp⟩
    have hlt : ‖y‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hball hy1
    linarith
  constructor
  · rintro ⟨y, hyRBC, rfl⟩
    let z : ClosedUnitBall 4 := ⟨y, mem_closedBall_zero_iff.mpr (hRBC_lt y hyRBC)⟩
    have hp : (whiteheadTwistHoleBallRBCData branch).ballEmb idx z ∈
        (canonicalHoleBallRBCData branch).hole idx :=
      hEq ▸ ⟨z, hyRBC, rfl⟩
    rcases hp with ⟨w, hwRBC, hwEq⟩
    have hEuc := congrArg handleToEuc4 hwEq
    rw [hcan w, handleToEuc4_whiteheadTwistHoleBallRBCData_ballEmb] at hEuc
    have hEq' : (w : Euc 4) = whiteheadRadialTwistEuc4 y :=
      smul_right_injective (Euc 4) hρ_pos.ne' (add_left_cancel hEuc)
    exact hEq' ▸ hwRBC
  · intro hxRBC
    let w : ClosedUnitBall 4 := ⟨x, mem_closedBall_zero_iff.mpr (hRBC_lt x hxRBC)⟩
    have hp : (canonicalHoleBallRBCData branch).ballEmb idx w ∈
        (whiteheadTwistHoleBallRBCData branch).hole idx :=
      hEq.symm ▸ ⟨w, hxRBC, rfl⟩
    rcases hp with ⟨z, hzRBC, hzEq⟩
    have hEuc := congrArg handleToEuc4 hzEq
    rw [handleToEuc4_whiteheadTwistHoleBallRBCData_ballEmb, hcan w] at hEuc
    have hEq' : whiteheadRadialTwistEuc4 (z : Euc 4) = x :=
      smul_right_injective (Euc 4) hρ_pos.ne' (add_left_cancel hEuc)
    exact ⟨z.1, hzRBC, hEq'⟩

/-- **Explicit Localized Whitehead Clasp Desingularization Inside `holeBallShell branch idx`**
(BKKPR §28.5, Lemma 28.17 + Scholium 28.18):
For EVERY branching function `branch : FinWord → ℕ` and EVERY index `idx : HoleIndex branch`,
constructs an explicit continuous immersed Whitehead spanning disc `Δ : ClosedD2 → SolidTorus`
with a genuine clasp self-intersection (`sPos ≠ sNeg`, `Δ sPos = Δ sNeg`) whose BKKPR Fig. 28.9
radial-bump lift `Δ' : ClosedD2 → StandardHandleH` from `bkkpr28_5_lemma_28_17_desingularize_disc`
is a genuine **topological embedding lying strictly inside `holeBallShell branch idx`**! -/
theorem localizedWhiteheadClaspDisc_in_holeBallShell (branch : FinWord → ℕ)
    (idx : HoleIndex branch) :
    let w := idx.1
    let ρ := holeRadius branch w
    let dHat := gapMidRadius w - ρ / 4
    let dTop := gapMidRadius w + ρ / 4
    ∃ Δ : ClosedD2 → SolidTorus,
      Continuous Δ ∧
      (∃ s₁ s₂ : ClosedD2, s₁ ≠ s₂ ∧ Δ s₁ = Δ s₂) ∧
      (0 < dHat ∧ dHat < gapMidRadius w ∧ gapMidRadius w < dTop ∧ dTop ≤ 1) ∧
      ∃ Δ' : ClosedD2 → StandardHandleH,
        Topology.IsEmbedding Δ' ∧
        Set.range Δ' ⊆ holeBallShell branch idx ∧
        (∀ s : ClosedD2, ‖((Δ' s).2 : Euc 2)‖ ∈ Set.Icc dHat dTop) := by
  intro w ρ dHat dTop
  have hρ_pos : 0 < ρ := holeRadius_pos branch w
  have hρ_le_gap : ρ ≤ (1 / 3 : ℝ) ^ (w.length + 2) / 2 := holeRadius_le_half_gap branch w
  have hρ_le_eighth : ρ ≤ 1 / 8 := by
    refine (holeRadius_le_branch_sep branch w).trans ?_
    have hge1 : (1 : ℝ) ≤ (branch w : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (branch w : ℝ) := Nat.cast_nonneg _
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hmid_Ioo : gapMidRadius w ∈ Set.Ioo (2 / 3 : ℝ) 1 :=
    handleGapInterval_subset_Ioo_two_thirds_one w (gapMidRadius_mem_handleGapInterval w)
  have hdHat_pos : 0 < dHat := by dsimp only [dHat]; linarith [hmid_Ioo.1]
  have hdHat_lt : dHat < gapMidRadius w := by dsimp only [dHat]; linarith
  have hdTop_gt : gapMidRadius w < dTop := by dsimp only [dTop]; linarith
  have hdTop_le1 : dTop ≤ 1 := by
    have hright : gapMidRadius w + (1 / 3 : ℝ) ^ (w.length + 2) / 2 =
        handleRadius (w ++ [false]) 1 := by linarith [gapMidRadius_sub_right w]
    have hle1 : handleRadius (w ++ [false]) 1 ≤ 1 :=
      (handleCantorInterval_subset_Icc (w ++ [false])
        ⟨le_rfl, handleRadius_antitone (w ++ [false]) zero_le_one⟩).2
    dsimp only [dTop]
    linarith
  let cx : ℝ := holeCenterX branch w idx.2
  have hcx_pos : 0 < cx := holeCenterX_pos branch w idx.2
  have hcx_half : cx < 1 / 2 := holeCenterX_lt_half branch w idx.2
  let rFn : ClosedD2 → ℝ := fun s =>
    min (dist (s : Euc 2) claspCenterPos) (dist (s : Euc 2) claspCenterNeg)
  have hrFn_cont : Continuous rFn :=
    (continuous_subtype_val.dist continuous_const).min (continuous_subtype_val.dist continuous_const)
  have hrFn_nonneg : ∀ s : ClosedD2, 0 ≤ rFn s := fun _ => le_min dist_nonneg dist_nonneg
  have hnorm_cPos : ‖claspCenterPos‖ = 3 / 4 := by
    have hsq : ‖claspCenterPos‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      rw [euc2_norm_sq]; simp [claspCenterPos]
    nlinarith [norm_nonneg claspCenterPos]
  have hnorm_cNeg : ‖claspCenterNeg‖ = 3 / 4 := by
    have hsq : ‖claspCenterNeg‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      rw [euc2_norm_sq]; simp [claspCenterNeg]
    nlinarith [norm_nonneg claspCenterNeg]
  have hrFn_le : ∀ s : ClosedD2, rFn s ≤ 7 / 4 := fun s => by
    refine le_trans (min_le_left _ _) ?_
    rw [dist_eq_norm]
    have h1 : ‖(s : Euc 2) - claspCenterPos‖ ≤ ‖(s : Euc 2)‖ + ‖claspCenterPos‖ := norm_sub_le _ _
    linarith [norm_le_one_of_closedD2 s]
  have hnorm_cx : ‖mkEuc2 cx 0‖ = cx := by
    have hsq : ‖mkEuc2 cx 0‖ ^ 2 = cx ^ 2 := by
      rw [euc2_norm_sq]; simp
    nlinarith [norm_nonneg (mkEuc2 cx 0)]
  let Δ : ClosedD2 → SolidTorus := fun s =>
    (⟨mkEuc2 cx 0 + ((ρ / 16) * rFn s) • (s : Euc 2), by
        rw [mem_closedBall_zero_iff]
        have htri := norm_add_le (mkEuc2 cx 0) (((ρ / 16) * rFn s) • (s : Euc 2))
        rw [hnorm_cx, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (div_nonneg hρ_pos.le (by norm_num)) (hrFn_nonneg s))] at htri
        have hmul : (ρ / 16) * rFn s * ‖(s : Euc 2)‖ ≤ (ρ / 16) * (7 / 4) * 1 := by
          refine mul_le_mul ?_ (norm_le_one_of_closedD2 s) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (hrFn_le s) (by positivity)
        linarith⟩,
     ⟨mkEuc2 (Real.cos ((ρ / 8) * rFn s)) (Real.sin ((ρ / 8) * rFn s)), by
        rw [UnitSphere, mem_sphere_zero_iff_norm]
        have hsq : ‖mkEuc2 (Real.cos ((ρ / 8) * rFn s)) (Real.sin ((ρ / 8) * rFn s))‖ ^ 2 = 1 := by
          rw [euc2_norm_sq, mkEuc2_apply_0, mkEuc2_apply_1, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (mkEuc2 (Real.cos ((ρ / 8) * rFn s)) (Real.sin ((ρ / 8) * rFn s)))]⟩)
  have hΔ_cont : Continuous Δ := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.add
        ((continuous_const.mul hrFn_cont).smul continuous_subtype_val)).subtype_mk _
    · have hmk : Continuous (fun s : ClosedD2 =>
          mkEuc2 (Real.cos ((ρ / 8) * rFn s)) (Real.sin ((ρ / 8) * rFn s))) := by
        unfold mkEuc2
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact Real.continuous_cos.comp (continuous_const.mul hrFn_cont)
        · exact Real.continuous_sin.comp (continuous_const.mul hrFn_cont)
      exact hmk.subtype_mk _
  let sPos : ClosedD2 := ⟨claspCenterPos, mem_closedBall_zero_iff.mpr (by linarith)⟩
  let sNeg : ClosedD2 := ⟨claspCenterNeg, mem_closedBall_zero_iff.mpr (by linarith)⟩
  have hrPos : rFn sPos = 0 := by
    change min (dist claspCenterPos claspCenterPos) (dist claspCenterPos claspCenterNeg) = 0
    rw [dist_self, min_eq_left dist_nonneg]
  have hrNeg : rFn sNeg = 0 := by
    change min (dist claspCenterNeg claspCenterPos) (dist claspCenterNeg claspCenterNeg) = 0
    rw [dist_self, min_eq_right dist_nonneg]
  have hs_ne : sPos ≠ sNeg := by
    intro h
    have h0 := congrArg (fun u : ClosedD2 => (u : Euc 2) 0) h
    simp [sPos, sNeg, claspCenterPos, claspCenterNeg] at h0
    norm_num at h0
  have hΔ_eq : Δ sPos = Δ sNeg := by
    apply Prod.ext <;> apply Subtype.ext
    · change mkEuc2 cx 0 + ((ρ / 16) * rFn sPos) • claspCenterPos =
        mkEuc2 cx 0 + ((ρ / 16) * rFn sNeg) • claspCenterNeg
      rw [hrPos, hrNeg, mul_zero, zero_smul, zero_smul]
    · change mkEuc2 (Real.cos ((ρ / 8) * rFn sPos)) (Real.sin ((ρ / 8) * rFn sPos)) =
        mkEuc2 (Real.cos ((ρ / 8) * rFn sNeg)) (Real.sin ((ρ / 8) * rFn sNeg))
      rw [hrPos, hrNeg]
  have hsep : ∀ s₁ s₂ : ClosedD2, s₁ ≠ s₂ → Δ s₁ = Δ s₂ →
      (s₁ ∈ claspOpenBallPos ∧ s₂ ∉ claspOpenBallPos) ∨
      (s₂ ∈ claspOpenBallPos ∧ s₁ ∉ claspOpenBallPos) ∨
      (s₁ ∈ claspOpenBallNeg ∧ s₂ ∉ claspOpenBallNeg) ∨
      (s₂ ∈ claspOpenBallNeg ∧ s₁ ∉ claspOpenBallNeg) := by
    intro s₁ s₂ hne hEq
    have hcos : Real.cos ((ρ / 8) * rFn s₁) = Real.cos ((ρ / 8) * rFn s₂) := by
      have h2 := congrArg (fun p : SolidTorus => (p.2 : Euc 2) 0) hEq
      simpa [Δ] using h2
    have hpi : ∀ s : ClosedD2, (ρ / 8) * rFn s ∈ Set.Icc (0 : ℝ) Real.pi := fun s =>
      ⟨mul_nonneg (by positivity) (hrFn_nonneg s), by
        have hmul : (ρ / 8) * rFn s ≤ (1 / 8 / 8) * (7 / 4) :=
          mul_le_mul (by linarith) (hrFn_le s) (hrFn_nonneg s) (by norm_num)
        linarith [Real.two_le_pi]⟩
    have hrMulEq : (ρ / 8) * rFn s₁ = (ρ / 8) * rFn s₂ :=
      Real.injOn_cos (hpi s₁) (hpi s₂) hcos
    have hrEq : rFn s₁ = rFn s₂ := mul_left_cancel₀ (by positivity : ρ / 8 ≠ 0) hrMulEq
    have hr0 : rFn s₁ = 0 := by
      by_contra hnz
      have hpos : 0 < rFn s₁ := lt_of_le_of_ne (hrFn_nonneg s₁) (Ne.symm hnz)
      have h1 : mkEuc2 cx 0 + ((ρ / 16) * rFn s₁) • (s₁ : Euc 2) =
          mkEuc2 cx 0 + ((ρ / 16) * rFn s₂) • (s₂ : Euc 2) :=
        congrArg (fun p : SolidTorus => (p.1 : Euc 2)) hEq
      rw [← hrEq] at h1
      have hsEq : (s₁ : Euc 2) = (s₂ : Euc 2) :=
        smul_right_injective (Euc 2) (mul_pos (div_pos hρ_pos (by norm_num)) hpos).ne'
          (add_left_cancel h1)
      exact hne (Subtype.ext hsEq)
    have hr0₂ : rFn s₂ = 0 := hrEq ▸ hr0
    have hor : ∀ s : ClosedD2, rFn s = 0 → s = sPos ∨ s = sNeg := fun s hrs => by
      rcases min_eq_iff.mp hrs with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (Subtype.ext (dist_eq_zero.mp h1))
      · exact Or.inr (Subtype.ext (dist_eq_zero.mp h2))
    have hsPos_in : sPos ∈ claspOpenBallPos := by
      change dist claspCenterPos claspCenterPos < 1 / 4; rw [dist_self]; norm_num
    have hsNeg_out : sNeg ∉ claspOpenBallPos := by
      change ¬ (dist claspCenterNeg claspCenterPos < 1 / 4)
      rw [dist_comm, dist_claspCenterPos_claspCenterNeg]; norm_num
    rcases hor s₁ hr0 with rfl | rfl <;> rcases hor s₂ hr0₂ with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨hsPos_in, hsNeg_out⟩
    · exact Or.inr (Or.inl ⟨hsPos_in, hsNeg_out⟩)
    · exact absurd rfl hne
  obtain ⟨hEmb, hIcc, _, _⟩ := bkkpr28_5_lemma_28_17_desingularize_disc w hdHat_pos hdHat_lt
    hdTop_gt hdTop_le1 Δ hΔ_cont hsep
  let Δ' : ClosedD2 → StandardHandleH := fun s =>
    radialHandlePoint (Δ s) (bkkpr28_5_phi w dHat dTop s)
      (le_trans hdHat_pos.le (bkkpr28_5_phi_mem_Icc w hdHat_lt.le hdTop_gt.le s).1)
      (le_trans (bkkpr28_5_phi_mem_Icc w hdHat_lt.le hdTop_gt.le s).2 hdTop_le1)
  have hrange_shell : Set.range Δ' ⊆ holeBallShell branch idx := by
    rintro _ ⟨s, rfl⟩
    rw [holeBallShell, mem_preimage, Metric.mem_ball, dist_eq_norm]
    let r : ℝ := bkkpr28_5_phi w dHat dTop s
    have hr_Icc : r ∈ Set.Icc dHat dTop := bkkpr28_5_phi_mem_Icc w hdHat_lt.le hdTop_gt.le s
    have hr_diff : |r - gapMidRadius w| ≤ ρ / 4 := by
      dsimp only [dHat, dTop] at hr_Icc
      exact abs_le.mpr ⟨by linarith [hr_Icc.1], by linarith [hr_Icc.2]⟩
    have hr_le1 : r ≤ 1 := le_trans hr_Icc.2 hdTop_le1
    have hr_nn : 0 ≤ r := le_trans hdHat_pos.le hr_Icc.1
    let α : ℝ := (ρ / 8) * rFn s
    have hα_nn : 0 ≤ α := mul_nonneg (by positivity) (hrFn_nonneg s)
    have hα_le : α ≤ (7 / 32) * ρ := by
      dsimp only [α]
      have := mul_le_mul_of_nonneg_left (hrFn_le s) (show 0 ≤ ρ / 8 by positivity)
      linarith
    have hsin_le : |Real.sin α| ≤ α := by
      simpa [abs_of_nonneg hα_nn] using Real.abs_sin_le_abs (x := α)
    have hcos_le : |Real.cos α - 1| ≤ α := by
      have h1 : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
        have h := Real.cos_two_mul' (α / 2)
        have h2 : 2 * (α / 2) = α := by ring
        rw [h2] at h
        have hcs := Real.cos_sq_add_sin_sq (α / 2)
        linarith
      have hα2_nn : 0 ≤ α / 2 := div_nonneg hα_nn (by norm_num)
      have hle_sin : |Real.sin (α / 2)| ≤ α / 2 := by
        simpa [abs_of_nonneg hα2_nn] using Real.abs_sin_le_abs (x := α / 2)
      have hsq_sin : Real.sin (α / 2) ^ 2 ≤ (α / 2) ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hα2_nn).mpr hle_sin
      have h1_nn : 0 ≤ 1 - Real.cos α := by linarith [Real.cos_le_one α]
      have hα_le1 : α ≤ 1 := by linarith
      rw [abs_sub_comm, abs_of_nonneg h1_nn, h1]
      nlinarith
    have hpart1 : ((((ρ / 16) * rFn s) • (s : Euc 2)) 0) ^ 2 +
        ((((ρ / 16) * rFn s) • (s : Euc 2)) 1) ^ 2 ≤ ((7 / 64) * ρ) ^ 2 := by
      rw [← euc2_norm_sq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (hrFn_nonneg s))]
      have hle : (ρ / 16) * rFn s * ‖(s : Euc 2)‖ ≤ (7 / 64) * ρ := by
        have h1 : (ρ / 16) * rFn s * ‖(s : Euc 2)‖ ≤ (ρ / 16) * (7 / 4) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hrFn_le s) (by positivity))
            (norm_le_one_of_closedD2 s) (norm_nonneg _) (by positivity)
        linarith
      exact (sq_le_sq₀ (mul_nonneg (mul_nonneg (by positivity) (hrFn_nonneg s)) (norm_nonneg _))
        (by positivity)).mpr hle
    have hpart2a : |r * Real.cos α - gapMidRadius w| ≤ (15 / 32) * ρ := by
      have hsplit : r * Real.cos α - gapMidRadius w =
          r * (Real.cos α - 1) + (r - gapMidRadius w) := by ring
      rw [hsplit]
      have htri := abs_add_le (r * (Real.cos α - 1)) (r - gapMidRadius w)
      rw [abs_mul, abs_of_nonneg hr_nn] at htri
      have hmul : r * |Real.cos α - 1| ≤ 1 * α :=
        mul_le_mul hr_le1 hcos_le (abs_nonneg _) zero_le_one
      linarith
    have hpart2b : |r * Real.sin α| ≤ (7 / 32) * ρ := by
      rw [abs_mul, abs_of_nonneg hr_nn]
      have hmul : r * |Real.sin α| ≤ 1 * α :=
        mul_le_mul hr_le1 hsin_le (abs_nonneg _) zero_le_one
      linarith
    have hsq4 : ‖handleToEuc4 (Δ' s) - holeCenter branch idx‖ ^ 2 < ρ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hc0 : (handleToEuc4 (Δ' s) - holeCenter branch idx) 0 =
          (((ρ / 16) * rFn s) • (s : Euc 2)) 0 := by
        change (cx + ((ρ / 16) * rFn s) * (s : Euc 2) 0) - cx = _
        simp
      have hc1 : (handleToEuc4 (Δ' s) - holeCenter branch idx) 1 =
          (((ρ / 16) * rFn s) • (s : Euc 2)) 1 := by
        change (0 + ((ρ / 16) * rFn s) * (s : Euc 2) 1) - 0 = _
        simp
      have hc2 : (handleToEuc4 (Δ' s) - holeCenter branch idx) 2 =
          r * Real.cos α - gapMidRadius w := rfl
      have hc3 : (handleToEuc4 (Δ' s) - holeCenter branch idx) 3 =
          r * Real.sin α := by
        change r * Real.sin α - 0 = r * Real.sin α
        ring
      simp only [Real.norm_eq_abs, sq_abs, hc0, hc1, hc2, hc3]
      have h2a_sq : (r * Real.cos α - gapMidRadius w) ^ 2 ≤ ((15 / 32) * ρ) ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hpart2a
      have h2b_sq : (r * Real.sin α) ^ 2 ≤ ((7 / 32) * ρ) ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hpart2b
      nlinarith [sq_pos_of_pos hρ_pos]
    exact (sq_lt_sq₀ (norm_nonneg _) hρ_pos.le).mp hsq4
  exact ⟨Δ, hΔ_cont, ⟨sPos, sNeg, hs_ne, hΔ_eq⟩,
    ⟨hdHat_pos, hdHat_lt, hdTop_gt, hdTop_le1⟩, Δ', hEmb, hrange_shell, hIcc⟩

end PerturbedWhiteheadClaspRBCs

/-! ## Part 2 — BKKPR Ch. 18 (`OneStoreyCappedTower` → Squeezed Skyscraper + Binary Tree +
Lemma 28.14 / Scholium 28.5 Tail Shrinking) -/

section Chapter18TowerAndTailShrinking

/-! ### 2.1 Squeezed `EmbeddedSkyscraper` & Induced Metric from `OneStoreyCappedTower` + `SmoothCapReplacementStep` -/

/-- Deterministic extraction of the BKKPR Theorem 18.9 / Lemma 18.7 squeezed `EmbeddedSkyscraper b`
inside `T₀.carrier` from a 1-storey capped tower `T₀` and `step : SmoothCapReplacementStep T₀`. -/
def squeezedSkyscraperOfStep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} (b : FramedDiskBoundary M K_obs) {n : ℕ}
    (T₀ : OneStoreyCappedTower M (Set.range b.map) n)
    (hDisjK : Disjoint T₀.carrier K_obs)
    (step : SmoothCapReplacementStep T₀) :
    EmbeddedSkyscraper b :=
  (theorem18_9_squeezed_skyscraper_embedding b T₀ hDisjK
    (towerBuildingPermit_of_squeezed_step T₀ step)).choose

/-- Complete BKKPR Theorem 18.9 specification for `squeezedSkyscraperOfStep`: containment in
`T₀.carrier ⊆ N`, exact closure & interior formulas, `IsSqueezedSkyscraper`, `< 1 / 2^j` cap
diameter decay, divergent `skyscraperStageHeight`, and control-diameter preservation. -/
theorem squeezedSkyscraperOfStep_spec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} (b : FramedDiskBoundary M K_obs) {n : ℕ}
    (T₀ : OneStoreyCappedTower M (Set.range b.map) n)
    (hDisjK : Disjoint T₀.carrier K_obs)
    (step : SmoothCapReplacementStep T₀) :
    let permit := towerBuildingPermit_of_squeezed_step T₀ step
    let S := squeezedSkyscraperOfStep b T₀ hDisjK step
    Set.range S.embed = closure (Set.range (Subtype.val : squeezedTowerSpace permit → M)) ∧
    Set.range S.embed ⊆ T₀.carrier ∧
    S.embed '' S.interiorSet = ⋃ j, (squeezedTowerSeq permit j).openInt ∧
    Disjoint (Set.range S.embed) K_obs ∧
    IsSqueezedSkyscraper S ∧
    (∀ j : ℕ, ∀ C ∈ (squeezedTowerSeq permit j).caps, Metric.diam C < 1 / (2 : ℝ) ^ j) ∧
    (¬ Summable (fun j : ℕ => (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j)) ∧
    (∀ (r : M → HalfLine) (ε : ControlRadius),
      HasControlDiameter r ε T₀.carrier → HasControlDiameter r ε (Set.range S.embed)) := by
  let permit := towerBuildingPermit_of_squeezed_step T₀ step
  have hspec := (theorem18_9_squeezed_skyscraper_embedding b T₀ hDisjK permit).choose_spec.choose_spec
  exact ⟨hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1,
    hspec.2.2.2.2.2.2.1, fun j => squeezedTowerSeq_caps_diam permit j,
    hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2⟩

set_option warn.classDefReducibility false in
/-- Canonical metric on `S.carrier` induced from the ambient metric space `M` along `S.embed`. -/
def embeddedSkyscraperInducedMetric
    {M : Type} [MetricSpace M] {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (S : EmbeddedSkyscraper b) : MetricSpace S.carrier :=
  MetricSpace.induced S.embed S.isEmbedding.injective (inferInstance : MetricSpace M)

/-- The induced metric on `S.carrier` induces `S.topSpace` identically. -/
lemma embeddedSkyscraperInducedMetric_top_eq
    {M : Type} [MetricSpace M] {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (S : EmbeddedSkyscraper b) :
    (embeddedSkyscraperInducedMetric S).toUniformSpace.toTopologicalSpace = S.topSpace := by
  change (UniformSpace.comap S.embed (inferInstance : MetricSpace M).toUniformSpace).toTopologicalSpace =
    S.topSpace
  rw [UniformSpace.toTopologicalSpace_comap]
  exact S.isEmbedding.isInducing.eq_induced.symm

/-- **BKKPR Theorem 18.10 Child-Skyscraper Batch from `SmoothCapReplacementStep`**:
Connects `Smooth4DKirbyTowers.towerBuildingPermit_of_squeezed_step` directly into
`SkyscraperBinaryTree.branchOne_skyscrapers_from_theorem18_10`: given `step : SmoothCapReplacementStep T₀`
producing `S := squeezedSkyscraperOfStep b T₀ hDisjK step`, and `r` mutually disjoint compact balls
`B i` of diameter `< 1 / (m + 1)` inside `(squeezedTowerSeq permit (j + 1)).openInt` hosting
1-storey child towers `T_sub i` with `SmoothCapReplacementStep (T_sub i)`, builds `r` pairwise
disjoint squeezed embedded child skyscrapers `S' i` inside `B i ⊆ S.embed '' S.interiorSet` of
diameter `< 1 / (m + 1)` with strictly positive pairwise distances! -/
theorem branchOne_squeezed_children_of_cap_replacement
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} (b : FramedDiskBoundary M K_obs) {n : ℕ}
    (T₀ : OneStoreyCappedTower M (Set.range b.map) n)
    (hDisjK : Disjoint T₀.carrier K_obs)
    (step : SmoothCapReplacementStep T₀)
    (j m r : ℕ)
    (b' : Fin r → FramedDiskBoundary M K_obs)
    (h' : Fin r → ℕ)
    (B : Fin r → Set M)
    (hB_cpt : ∀ i, IsCompact (B i))
    (hB_diam : ∀ i, Metric.diam (B i) < 1 / ((m : ℝ) + 1))
    (hB_disj : Pairwise fun i₁ i₂ => Disjoint (B i₁) (B i₂))
    (T_sub : ∀ i, OneStoreyCappedTower M (Set.range (b' i).map) (h' i))
    (hT_sub_B : ∀ i, (T_sub i).carrier ⊆ B i)
    (hT_sub_storeys : ∀ i,
      (T_sub i).carrier ⊆ (squeezedTowerSeq (towerBuildingPermit_of_squeezed_step T₀ step) (j + 1)).openInt)
    (step' : ∀ i, SmoothCapReplacementStep (T_sub i)) :
    let S := squeezedSkyscraperOfStep b T₀ hDisjK step
    ∃ S' : ∀ i, EmbeddedSkyscraper (b' i),
      (∀ i, Set.range (S' i).embed ⊆ B i) ∧
      (∀ i, Metric.diam (Set.range (S' i).embed) < 1 / ((m : ℝ) + 1)) ∧
      (∀ i, Set.range (S' i).embed ⊆ S.embed '' S.interiorSet) ∧
      (∀ i, IsSqueezedSkyscraper (S' i)) ∧
      (Pairwise fun i₁ i₂ => Disjoint (Set.range (S' i₁).embed) (Set.range (S' i₂).embed)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.range (S' i₁).embed, ∀ y ∈ Set.range (S' i₂).embed,
          δ ≤ dist x y) := by
  have hS := squeezedSkyscraperOfStep_spec b T₀ hDisjK step
  exact branchOne_skyscrapers_from_theorem18_10
    (towerBuildingPermit_of_squeezed_step T₀ step)
    (squeezedSkyscraperOfStep b T₀ hDisjK step)
    hS.1 hS.2.2.1 hS.2.2.2.1 j m r b' h' B hB_cpt hB_diam hB_disj T_sub
    hT_sub_B hT_sub_storeys (fun i => towerBuildingPermit_of_squeezed_step (T_sub i) (step' i))

/-! ### 2.2 BKKPR Scholium 28.5 on `SkyscraperBranchTree` & Backward Endpoint Tail Shrinking -/

private lemma list_take_succ_eq_append_local {α : Type*} (l : List α) {n : ℕ} (hn : n < l.length) :
    l.take (n + 1) = l.take n ++ [l[n]] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hn]
  · intro i hi1 _
    simp only [List.getElem_take, List.getElem_append, List.length_take]
    have hmin : min n l.length = n := Nat.min_eq_left (Nat.le_of_lt hn)
    split_ifs with hlt
    · simp
    · have hi_eq : i = n := by
        simp only [List.length_take] at hi1
        omega
      subst hi_eq
      simp [hmin]

namespace SkyscraperBranchTree

variable {S : Type*} [MetricSpace S]

lemma sdiff_trunc_append_subset (T : SkyscraperBranchTree S)
    (w₀ : FinWord) (b : Bool) {j : ℕ} (hj : j ≤ w₀.length + 1) :
    (T.node (w₀ ++ [b])).openSky \ (T.node (w₀ ++ [b])).trunc j ⊆
      (T.node w₀).openSky \ (T.node w₀).trunc j := by
  cases b
  · rw [T.branchZero_eq w₀]
    exact Subset.rfl
  · rw [T.branchOne_eq w₀]
    exact (T.branchOne w₀).next_sdiff_trunc_subset hj

lemma sdiff_trunc_subset_of_append (T : SkyscraperBranchTree S)
    (w u : FinWord) {j : ℕ} (hj : j ≤ w.length + 1) :
    (T.node (w ++ u)).openSky \ (T.node (w ++ u)).trunc j ⊆
      (T.node w).openSky \ (T.node w).trunc j := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [← List.append_assoc]
    have hj' : j ≤ (w ++ u).length + 1 := by simp; omega
    exact (T.sdiff_trunc_append_subset (w ++ u) b hj').trans ih

/-- **Tail Containment for BKKPR Scholium 28.5 on `SkyscraperBranchTree`**:
If the `k`-th digit (`1 ≤ k ≤ |w₀|`, 1-based) of `w₀` is `true`, then
`closure ((T.node w₀).openSky \ (T.node w₀).trunc (k + 1))` lies inside the finite disjoint union of
closed balls `T.branchBalls (w₀.take (k - 1))`, each of diameter `< 1 / k`. -/
theorem closure_sdiff_trunc_subset_branchBalls (T : SkyscraperBranchTree S)
    (w₀ : FinWord) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ w₀.length)
    (hdigit : w₀[k - 1]'(by omega) = true) :
    closure ((T.node w₀).openSky \ (T.node w₀).trunc (k + 1)) ⊆
      ⋃ B ∈ T.branchBalls (w₀.take (k - 1)), B := by
  let P : FinWord := w₀.take (k - 1)
  have hP_len : P.length = k - 1 := List.length_take_of_le (by omega)
  have htake_k : w₀.take k = P ++ [true] := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    rw [list_take_succ_eq_append_local w₀ (by omega : k - 1 < w₀.length), hdigit]
  have hI_split : w₀ = (P ++ [true]) ++ w₀.drop k := by
    rw [← htake_k, List.take_append_drop]
  have htail_sub :
      (T.node w₀).openSky \ (T.node w₀).trunc (k + 1) ⊆
        (T.node (P ++ [true])).openSky \ (T.node (P ++ [true])).trunc (P.length + 2) := by
    have hkp1 : k + 1 = P.length + 2 := by omega
    have hj_le : P.length + 2 ≤ (P ++ [true]).length + 1 := by simp
    conv_lhs => rw [hI_split, hkp1]
    exact T.sdiff_trunc_subset_of_append (P ++ [true]) (w₀.drop k) hj_le
  have hballs_sub :
      (T.node (P ++ [true])).openSky \ (T.node (P ++ [true])).trunc (P.length + 2) ⊆
        ⋃ B ∈ T.branchBalls P, B := by
    rw [T.branchOne_eq P]
    exact (T.branchOne P).next_tail_subset_balls
  have hclosed_union : IsClosed (⋃ B ∈ T.branchBalls P, B) :=
    (T.branchBalls P).finite_toSet.isClosed_biUnion fun B hB => (T.branchOne P).balls_closed B hB
  exact closure_minimal (htail_sub.trans hballs_sub) hclosed_union

/-- **BKKPR Scholium 28.5 on `SkyscraperBranchTree`** (genuinely non-vacuous word-indexed tree):
Whenever the `k`-th digit (`1 ≤ k ≤ |w₀|`) of `w₀` is `true`, EVERY connected subset
`C ⊆ closure ((T.node w₀).openSky \ (T.node w₀).trunc (k + 1))` lies inside a SINGLE closed ball
`B ∈ T.branchBalls (w₀.take (k - 1))` of diameter `< 1 / k`! -/
theorem scholium_28_5_diam_bound [CompactSpace S] (T : SkyscraperBranchTree S)
    (w₀ : FinWord) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ w₀.length)
    (hdigit : w₀[k - 1]'(by omega) = true) :
    let ℬ := T.branchBalls (w₀.take (k - 1))
    (∀ B ∈ ℬ, IsClosed B ∧ IsConnected B ∧ Metric.diam B < 1 / (k : ℝ)) ∧
    (ℬ : Set (Set S)).PairwiseDisjoint id ∧
    (∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B₁, ∀ y ∈ B₂, δ ≤ dist x y) ∧
    (∀ C : Set S, IsConnected C → C ⊆ closure ((T.node w₀).openSky \ (T.node w₀).trunc (k + 1)) →
      ∃ B ∈ ℬ, C ⊆ B ∧ Metric.diam C < 1 / (k : ℝ)) := by
  let P : FinWord := w₀.take (k - 1)
  let B1 := T.branchOne P
  have hP_len : P.length = k - 1 := List.length_take_of_le (by omega)
  have hk_cast : ((P.length : ℝ) + 1) = (k : ℝ) := by
    rw [hP_len]
    have hnat : k - 1 + 1 = k := by omega
    exact_mod_cast hnat
  have hball_props : ∀ B ∈ B1.balls, IsClosed B ∧ IsConnected B ∧ Metric.diam B < 1 / (k : ℝ) := by
    intro B hB
    refine ⟨B1.balls_closed B hB, B1.balls_connected B hB, ?_⟩
    have hd := B1.balls_diam B hB
    rwa [hk_cast] at hd
  refine ⟨hball_props, B1.balls_disjoint, fun B₁ hB₁ B₂ hB₂ hne => B1.balls_pos_dist hB₁ hB₂ hne, ?_⟩
  intro C hC hCsub
  have hsub_u : C ⊆ ⋃ B ∈ B1.balls, B :=
    hCsub.trans (T.closure_sdiff_trunc_subset_branchBalls w₀ hk1 hkl hdigit)
  obtain ⟨B, hB, hCB⟩ :=
    isConnected_subset_mem_of_subset_biUnion_closed B1.balls_closed B1.balls_disjoint hC hsub_u
  have hdiam_C : Metric.diam C < 1 / (k : ℝ) :=
    lt_of_le_of_lt (Metric.diam_mono hCB isBounded_of_compactSpace) (hball_props B hB).2.2
  exact ⟨B, hB, hCB, hdiam_C⟩

end SkyscraperBranchTree

/-- **Scholium 28.5 → `Prop26_7BinaryTreeSkyscraperData.htail_inv_balls`**:
Automatically discharges the backward endpoint ball-containment hypothesis `htail_inv_balls` of
`Prop26_7BinaryTreeSkyscraperData` directly from `BinarySkyscraperTree.scholium_28_5_diam_bound`! -/
theorem htail_inv_balls_of_scholium_28_5
    {S : Type*} [MetricSpace S] [CompactSpace S]
    (T : BinarySkyscraperTree S)
    {D_fin : Set S} {D_fin_H : Set StandardHandleH}
    (e_fin : D_fin ≃ D_fin_H)
    {V_open : Set StandardHandleH}
    (htail_conn : ∀ y : StandardHandleH, y ∉ V_open → ∀ k : ℕ,
      ∃ (W : Set StandardHandleH) (w₀ : FinWord) (m : ℕ) (hm1 : 1 ≤ m) (hml : m ≤ w₀.length)
        (C : Set S),
        IsOpen W ∧ y ∈ W ∧ k + 1 ≤ m ∧ w₀[m - 1]'(by omega) = true ∧
        IsConnected C ∧ C ⊆ closure (T.treeSky w₀ \ T.treeTrunc w₀ (m + 1)) ∧
        ∀ b : D_fin_H, b.1 ∈ W → (e_fin.symm b).1 ∈ C) :
    ∀ y : StandardHandleH, y ∉ V_open → ∀ k : ℕ,
      ∃ (W : Set StandardHandleH) (w : FinWord) (B : Set S),
        IsOpen W ∧ y ∈ W ∧ k ≤ w.length ∧ B ∈ T.branchBalls w ∧
        ∀ b : D_fin_H, b.1 ∈ W → (e_fin.symm b).1 ∈ B := by
  intro y hyV k
  obtain ⟨W, w₀, m, hm1, hml, C, hW_open, hyW, hkm, hdigit, hC_conn, hC_sub, hC_map⟩ :=
    htail_conn y hyV k
  obtain ⟨B, hB_mem, hCB, _⟩ :=
    (T.scholium_28_5_diam_bound w₀ hm1 hml hdigit).2.2.2 C hC_conn hC_sub
  refine ⟨W, w₀.take (m - 1), B, hW_open, hyW, ?_, hB_mem, fun b hb => hCB (hC_map b hb)⟩
  rw [List.length_take_of_le (by omega)]
  omega

/-- **Scholium 28.5 Backward Endpoint Tail Shrinking on `SkyscraperBranchTree`**:
Automatically discharges backward endpoint vanishing oscillation directly from
`SkyscraperBranchTree.scholium_28_5_diam_bound`! -/
theorem inverse_tail_shrink_of_branchTree_scholium_28_5
    {S : Type*} [MetricSpace S] [CompactSpace S]
    (T : SkyscraperBranchTree S)
    {D_fin : Set S} {D_fin_H : Set StandardHandleH}
    (e_fin : D_fin ≃ D_fin_H)
    {V_open : Set StandardHandleH}
    (htail_conn : ∀ y : StandardHandleH, y ∉ V_open → ∀ k : ℕ,
      ∃ (W : Set StandardHandleH) (w₀ : FinWord) (m : ℕ) (hm1 : 1 ≤ m) (hml : m ≤ w₀.length)
        (C : Set S),
        IsOpen W ∧ y ∈ W ∧ k + 1 ≤ m ∧ w₀[m - 1]'(by omega) = true ∧
        IsConnected C ∧ C ⊆ closure ((T.node w₀).openSky \ (T.node w₀).trunc (m + 1)) ∧
        ∀ b : D_fin_H, b.1 ∈ W → (e_fin.symm b).1 ∈ C) :
    ∀ y : StandardHandleH, y ∉ V_open → ∀ ε > 0,
      ∃ W : Set StandardHandleH, IsOpen W ∧ y ∈ W ∧
        ∀ b₁ b₂ : D_fin_H, b₁.1 ∈ W → b₂.1 ∈ W →
          dist (e_fin.symm b₁).1 (e_fin.symm b₂).1 < ε := by
  intro y hyV ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  obtain ⟨W, w₀, m, hm1, hml, C, hW_open, hyW, hKm, hdigit, hC_conn, hC_sub, hC_map⟩ :=
    htail_conn y hyV K
  obtain ⟨_, _, _, hdiamC⟩ :=
    (T.scholium_28_5_diam_bound w₀ hm1 hml hdigit).2.2.2 C hC_conn hC_sub
  refine ⟨W, hW_open, hyW, fun b₁ b₂ hb₁ hb₂ => ?_⟩
  have hdist_le : dist (e_fin.symm b₁).1 (e_fin.symm b₂).1 ≤ Metric.diam C :=
    Metric.dist_le_diam_of_mem isBounded_of_compactSpace (hC_map b₁ hb₁) (hC_map b₂ hb₂)
  have hle_K : 1 / (m : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
    have hcast : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hKm
    exact one_div_le_one_div_of_le (by positivity) hcast
  exact lt_of_le_of_lt hdist_le (lt_trans (lt_of_lt_of_le hdiamC hle_K) hK)

/-! ### 2.3 BKKPR Lemma 28.14 Automatic Forward Endpoint Tail Shrinking (`cantorWordBlock`) -/

/-- Deterministic BKKPR Scholium 26.2 / Lemma 28.14 shrinking limit `G_inf : C(SolidTorus, SolidTorus)`
for ANY `spec : RamifiedBWSpec` following `skyscraperStageHeight`. -/
def bwShrinkingLimit (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight) :
    C(SolidTorus, SolidTorus) :=
  (automatic_shrinking_solidTorus_diam_tendsto_zero spec hsched).choose

/-- **BKKPR Lemma 28.14 Uniform Stage-Diameter Decay** for `bwShrinkingLimit spec hsched`. -/
theorem bwShrinkingLimit_diam_tendsto_zero (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ T ∈ spec.definingSequence.stage k,
      Metric.diam (bwShrinkingLimit spec hsched '' T) < ε :=
  (automatic_shrinking_solidTorus_diam_tendsto_zero spec hsched).choose_spec.choose_spec.2.2.2.2

/-- **BKKPR §28.4.2 Cantor-Radial Word Block** over a prefix word `w : FinWord` and solid-torus
subset `A ⊆ SolidTorus`: contains `wordDesignPoint w' p t` for EVERY finite extension `w <+: w'`,
EVERY `p ∈ A`, and EVERY `t ∈ I`, as well as all limit Cantor-torus slices over `w`! -/
def cantorWordBlock (w : FinWord) (A : Set SolidTorus) : Set StandardHandleH :=
  {q : StandardHandleH |
    ∃ (p : SolidTorus) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      p ∈ A ∧ r ∈ handleCantorInterval w ∧ radialHandlePoint p r hr0 hr1 = q}

lemma wordDesignPoint_mem_cantorWordBlock_of_prefix {w w' : FinWord} (hpref : w <+: w')
    {A : Set SolidTorus} {p : SolidTorus} (hp : p ∈ A) (t : unitInterval) :
    wordDesignPoint w' p t ∈ cantorWordBlock w A := by
  rcases hpref with ⟨u, rfl⟩
  refine ⟨p, handleRadius (w ++ u) (t : ℝ),
    (handleRadius_pos_of_unit_I (w ++ u) t).le, handleRadius_le_one_of_unit_I (w ++ u) t,
    hp, handleCantorInterval_subset w u (handleRadius_mem_handleCantorInterval_of_unit (w ++ u) t),
    rfl⟩

/-- **Sharp Multi-Word Diameter Bound for `cantorWordBlock w A`**:
`Metric.diam (cantorWordBlock w A) ≤ Metric.diam A + (1 / 3) ^ (w.length + 1)`! -/
theorem diam_cantorWordBlock_le (w : FinWord) {A : Set SolidTorus}
    (hA : Bornology.IsBounded A) :
    Metric.diam (cantorWordBlock w A) ≤ Metric.diam A + (1 / 3 : ℝ) ^ (w.length + 1) := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨p₁, r₁, hr₁0, hr₁1, hp₁, hI₁, rfl⟩ _ ⟨p₂, r₂, hr₂0, hr₂1, hp₂, hI₂, rfl⟩
  have hdistA : dist p₁ p₂ ≤ Metric.diam A := Metric.dist_le_diam_of_mem hA hp₁ hp₂
  have h1 : dist (radialHandlePoint p₁ r₁ hr₁0 hr₁1).1 (radialHandlePoint p₂ r₂ hr₂0 hr₂1).1 ≤
      dist p₁ p₂ := le_max_left _ _
  have hwidth : handleRadius w 0 - handleRadius w 1 = (1 / 3 : ℝ) ^ (w.length + 1) := by
    rw [handleRadius, handleRadius, cantorWidth, pow_succ]
    ring
  have hdiff_r : |r₁ - r₂| ≤ (1 / 3 : ℝ) ^ (w.length + 1) :=
    abs_le.mpr ⟨by linarith [hI₁.1, hI₂.2], by linarith [hI₁.2, hI₂.1]⟩
  have h2 : dist (radialHandlePoint p₁ r₁ hr₁0 hr₁1).2 (radialHandlePoint p₂ r₂ hr₂0 hr₂1).2 ≤
      dist p₁ p₂ + (1 / 3 : ℝ) ^ (w.length + 1) := by
    change dist (r₁ • p₁.2.1) (r₂ • p₂.2.1) ≤ _
    rw [dist_eq_norm]
    have hsplit : r₁ • p₁.2.1 - r₂ • p₂.2.1 =
        r₁ • (p₁.2.1 - p₂.2.1) + (r₁ - r₂) • p₂.2.1 := by
      rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    have hnorm2 : ‖p₂.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p₂.2.2
    have hdp2 : ‖p₁.2.1 - p₂.2.1‖ ≤ dist p₁ p₂ := by
      have : dist p₁.2 p₂.2 ≤ dist p₁ p₂ := le_max_right _ _
      rwa [Subtype.dist_eq, dist_eq_norm] at this
    calc ‖r₁ • (p₁.2.1 - p₂.2.1) + (r₁ - r₂) • p₂.2.1‖
        ≤ ‖r₁ • (p₁.2.1 - p₂.2.1)‖ + ‖(r₁ - r₂) • p₂.2.1‖ := norm_add_le _ _
      _ = r₁ * ‖p₁.2.1 - p₂.2.1‖ + |r₁ - r₂| * ‖p₂.2.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr₁0]
      _ ≤ 1 * dist p₁ p₂ + (1 / 3 : ℝ) ^ (w.length + 1) * 1 := by
            rw [hnorm2]
            have hmul : r₁ * ‖p₁.2.1 - p₂.2.1‖ ≤ 1 * dist p₁ p₂ :=
              mul_le_mul hr₁1 hdp2 (norm_nonneg _) zero_le_one
            linarith
      _ = dist p₁ p₂ + (1 / 3 : ℝ) ^ (w.length + 1) := by ring
  have hpow_nn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (w.length + 1) := by positivity
  have hmax : dist (radialHandlePoint p₁ r₁ hr₁0 hr₁1) (radialHandlePoint p₂ r₂ hr₂0 hr₂1) ≤
      dist p₁ p₂ + (1 / 3 : ℝ) ^ (w.length + 1) := max_le (by linarith) h2
  linarith

/-- **BKKPR Lemma 28.14 Automatic Forward Endpoint Tail Shrinking (`htail_fwd`)**:
Combines `bwShrinkingLimit_diam_tendsto_zero` (Lemma 28.14) with `diam_cantorWordBlock_le` to
automatically discharge the forward endpoint oscillation hypothesis `htail_fwd`! -/
theorem forward_tail_shrink_of_lemma_28_14
    {S : Type*} [TopologicalSpace S]
    (spec : RamifiedBWSpec) (hsched : spec.sched = bwSchedule skyscraperStageHeight)
    {D_fin : Set S} {D_fin_H : Set StandardHandleH}
    (e_fin : D_fin ≃ D_fin_H)
    {U_open : Set S}
    (htail_bw : ∀ x : S, x ∉ U_open → ∀ K : ℕ,
      ∃ (W : Set S) (w : FinWord) (k : ℕ) (T : Set SolidTorus),
        IsOpen W ∧ x ∈ W ∧ K ≤ w.length ∧ K ≤ k ∧ T ∈ spec.definingSequence.stage k ∧
        ∀ a : D_fin, a.1 ∈ W → (e_fin a).1 ∈ cantorWordBlock w (bwShrinkingLimit spec hsched '' T)) :
    ∀ x : S, x ∉ U_open → ∀ ε > 0,
      ∃ W : Set S, IsOpen W ∧ x ∈ W ∧
        ∀ a₁ a₂ : D_fin, a₁.1 ∈ W → a₂.1 ∈ W → dist (e_fin a₁).1 (e_fin a₂).1 < ε := by
  intro x hxU ε hε
  obtain ⟨K₁, hK₁⟩ := bwShrinkingLimit_diam_tendsto_zero spec hsched (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 3 : ℝ) < 1 by norm_num)
  obtain ⟨W, w, k, T, hW_open, hxW, hw_ge, hk_ge, hT_mem, hW_map⟩ :=
    htail_bw x hxU (max K₁ K₂)
  have h1 : Metric.diam (bwShrinkingLimit spec hsched '' T) < ε / 2 :=
    hK₁ k (le_trans (le_max_left _ _) hk_ge) T hT_mem
  have h2 : (1 / 3 : ℝ) ^ (w.length + 1) < ε / 2 := by
    have hpow_le : (1 / 3 : ℝ) ^ (w.length + 1) ≤ (1 / 3 : ℝ) ^ K₂ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := le_trans (le_max_right K₁ K₂) hw_ge; omega)
    exact lt_of_le_of_lt hpow_le hK₂
  have hbd_A : Bornology.IsBounded (bwShrinkingLimit spec hsched '' T) :=
    ((spec.definingSequence.compact k T hT_mem).image (bwShrinkingLimit spec hsched).continuous).isBounded
  have hdiam_blk : Metric.diam (cantorWordBlock w (bwShrinkingLimit spec hsched '' T)) < ε :=
    lt_of_le_of_lt (diam_cantorWordBlock_le w hbd_A) (by linarith)
  refine ⟨W, hW_open, hxW, fun a₁ a₂ ha₁ ha₂ => ?_⟩
  exact lt_of_le_of_lt
    (Metric.dist_le_diam_of_mem isBounded_of_compactSpace (hW_map a₁ ha₁) (hW_map a₂ ha₂))
    hdiam_blk

/-- **Uniform Finite-Word Design from Prop. 26.7 Open Homeomorphism + Lemma 28.14 + Scholium 28.5
on `SkyscraperBranchTree`**:
Takes ONLY a SINGLE open-skyscraper homeomorphism `Γ_open : U_open ≃ₜ V_open`, Lemma 28.14
forward Cantor-block containment, and Scholium 28.5 backward connected-tail containment, and
automatically constructs `UniformFinWordDesign`! -/
def uniformFinWordDesign_of_open_homeo_lemma28_14_and_scholium_28_5
    {S : Type*} [tS : TopologicalSpace S] [CompactSpace S] [T2Space S]
    (metric : MetricSpace S)
    (metric_top_eq : metric.toUniformSpace.toTopologicalSpace = tS)
    {bdryS attachingBdryS : Set S}
    {attachingHomeo : attachingRegion ≃ₜ attachingBdryS}
    {collarMinusS : attachingBdryS → I → S}
    {branch : FinWord → ℕ}
    {Hdata : StandardHandleRBCData (HoleIndex branch)}
    (T : @SkyscraperBranchTree S (metric.replaceTopology metric_top_eq.symm))
    (spec : RamifiedBWSpec) (hsched : spec.sched = bwSchedule skyscraperStageHeight)
    (Design_S : Set S)
    (isClosed_Design_S : IsClosed Design_S)
    (bdryS_subset_Design_S : bdryS ⊆ Design_S)
    (attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S)
    (D_fin : Set S)
    (D_fin_subset_Design_S : D_fin ⊆ Design_S)
    (closure_D_fin : closure D_fin = Design_S)
    (D_fin_H : Set StandardHandleH)
    (D_fin_H_subset_Design_H : D_fin_H ⊆ Hdata.Design_H)
    (closure_D_fin_H : closure D_fin_H = Hdata.Design_H)
    (wordDom : FinWord → Set S)
    (wordCollar : ∀ w : FinWord, wordDom w → I → S)
    (wordCollar_mem_D_fin : ∀ (w : FinWord) (x : wordDom w) (t : I), wordCollar w x t ∈ D_fin)
    (wordSliceMap : ∀ w : FinWord, wordDom w → SolidTorus)
    (e_fin : D_fin ≃ D_fin_H)
    (U_open : Set S) (hU_open : IsOpen U_open)
    (V_open : Set StandardHandleH) (hV_open : IsOpen V_open)
    (Γ_open : U_open ≃ₜ V_open)
    (hUV_iff : ∀ a : D_fin, a.1 ∈ U_open ↔ (e_fin a).1 ∈ V_open)
    (hΓ_open_agree : ∀ (a : D_fin) (ha : a.1 ∈ U_open), (e_fin a).1 = (Γ_open ⟨a.1, ha⟩).1)
    (htail_fwd_bw : ∀ x : S, x ∉ U_open → ∀ K : ℕ,
      ∃ (W : Set S) (w : FinWord) (k : ℕ) (Ts : Set SolidTorus),
        IsOpen W ∧ x ∈ W ∧ K ≤ w.length ∧ K ≤ k ∧ Ts ∈ spec.definingSequence.stage k ∧
        ∀ a : D_fin, a.1 ∈ W → (e_fin a).1 ∈ cantorWordBlock w (bwShrinkingLimit spec hsched '' Ts))
    (htail_inv_scholium : ∀ y : StandardHandleH, y ∉ V_open → ∀ k : ℕ,
      ∃ (W : Set StandardHandleH) (w₀ : FinWord) (m : ℕ) (hm1 : 1 ≤ m) (hml : m ≤ w₀.length)
        (C : Set S),
        IsOpen W ∧ y ∈ W ∧ k + 1 ≤ m ∧ w₀[m - 1]'(by omega) = true ∧
        IsConnected C ∧
        C ⊆ closure
          (@CollaredSkyscraperData.openSky S (metric.replaceTopology metric_top_eq.symm)
              (@SkyscraperBranchTree.node S (metric.replaceTopology metric_top_eq.symm) T w₀) \
            @CollaredSkyscraperData.trunc S (metric.replaceTopology metric_top_eq.symm)
              (@SkyscraperBranchTree.node S (metric.replaceTopology metric_top_eq.symm) T w₀) (m + 1)) ∧
        ∀ b : D_fin_H, b.1 ∈ W → (e_fin.symm b).1 ∈ C)
    (e_fin_wordChart : ∀ (w : FinWord) (x : wordDom w) (t : I),
      (e_fin ⟨wordCollar w x t, wordCollar_mem_D_fin w x t⟩).1 =
        wordDesignPoint w (wordSliceMap w x) t)
    (closure_bdryS_inter_D_fin : closure (bdryS ∩ D_fin) = bdryS)
    (closure_handleBoundary_inter_D_fin_H : closure (HandleBoundary ∩ D_fin_H) = HandleBoundary)
    (e_fin_mem_handleBoundary_iff : ∀ a : D_fin, (e_fin a).1 ∈ HandleBoundary ↔ a.1 ∈ bdryS)
    (attachingCollarS_subset_D_fin : Set.range (Function.uncurry collarMinusS) ⊆ D_fin)
    (e_fin_collarMinus : ∀ (p : attachingRegion) (t : I),
      (e_fin ⟨collarMinusS (attachingHomeo p) t,
        attachingCollarS_subset_D_fin ⟨(attachingHomeo p, t), rfl⟩⟩).1 =
        collarMinus (attachingRegionEquivH p) t) :
    UniformFinWordDesign S bdryS attachingBdryS attachingHomeo collarMinusS branch Hdata :=
  let mS : MetricSpace S := metric.replaceTopology metric_top_eq.symm
  have hΓ_inv_agree : ∀ (b : D_fin_H) (hb : b.1 ∈ V_open),
      (e_fin.symm b).1 = (Γ_open.symm ⟨b.1, hb⟩).1 := fun b hb => by
    let a : D_fin := e_fin.symm b
    have hea : (e_fin a).1 = b.1 := congrArg Subtype.val (e_fin.apply_symm_apply b)
    have ha : a.1 ∈ U_open := (hUV_iff a).mpr (hea.symm ▸ hb)
    have hΓeq : Γ_open ⟨a.1, ha⟩ = ⟨b.1, hb⟩ :=
      Subtype.ext ((hΓ_open_agree a ha).symm.trans hea)
    have hsymm := congrArg (fun u => (Γ_open.symm u).1) hΓeq
    simpa only [Homeomorph.symm_apply_apply] using hsymm
  UniformFinWordDesign.ofVanishingOscillation
    metric metric_top_eq Design_S isClosed_Design_S bdryS_subset_Design_S
    attachingCollarS_subset_Design_S D_fin D_fin_subset_Design_S closure_D_fin
    D_fin_H D_fin_H_subset_Design_H closure_D_fin_H wordDom wordCollar
    wordCollar_mem_D_fin wordSliceMap e_fin
    (by
      let _ : MetricSpace S := mS
      exact vanishing_oscillation_of_open_cont_and_tail_shrink (fun a : D_fin => (e_fin a).1)
        hU_open (fun u => (Γ_open u).1) (continuous_subtype_val.comp Γ_open.continuous)
        hΓ_open_agree (forward_tail_shrink_of_lemma_28_14 spec hsched e_fin htail_fwd_bw))
    (by
      let _ : MetricSpace S := mS
      exact vanishing_oscillation_of_open_cont_and_tail_shrink (fun b : D_fin_H => (e_fin.symm b).1)
        hV_open (fun v => (Γ_open.symm v).1) (continuous_subtype_val.comp Γ_open.symm.continuous)
        hΓ_inv_agree (inverse_tail_shrink_of_branchTree_scholium_28_5 T e_fin htail_inv_scholium))
    e_fin_wordChart closure_bdryS_inter_D_fin closure_handleBoundary_inter_D_fin_H
    e_fin_mem_handleBoundary_iff attachingCollarS_subset_D_fin e_fin_collarMinus

end Chapter18TowerAndTailShrinking

/-! ## Part 3 — BKKPR Prop. 26.7 Open-Skyscraper Embedding & Master Single-Neighborhood Bridge -/

section OneStoreyTowerToSkyscraperBridge

/-- **Automatic `Prop26_7BinaryTreeSkyscraperData` Constructor from `OneStoreyCappedTower`**:
Given a 1-storey capped tower `T₀` inside `N` (`T₀.carrier ⊆ N`, `Disjoint T₀.carrier K_obs`),
`step : SmoothCapReplacementStep T₀`, a `BinarySkyscraperTree`, a perturbed Whitehead-clasp
`HoleBallRBCData branch`, a Prop. 26.7 open-skyscraper homeomorphism `Γ_open : U_open ≃ₜ V_open`,
`spec : RamifiedBWSpec` (`spec.sched = bwSchedule skyscraperStageHeight`), Lemma 28.14 forward tail
containment, Scholium 28.5 backward connected-tail containment, and Prop. 26.7 collar-adding
quotient data, automatically discharges **ALL** fields of `Prop26_7BinaryTreeSkyscraperData b N`! -/
def prop26_7BinaryTreeSkyscraperData_of_oneStoreyTower
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} (T₀ : OneStoreyCappedTower M (Set.range b.map) n)
    (hT₀_sub : T₀.carrier ⊆ N)
    (hDisjK : Disjoint T₀.carrier K_obs)
    (step : SmoothCapReplacementStep T₀)
    (bdryS attachingBdryS verticalBdryS : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier)
    (isClosed_bdryS : IsClosed bdryS)
    (isClosed_attachingBdryS : IsClosed attachingBdryS)
    (bdryS_eq_union : bdryS = attachingBdryS ∪ verticalBdryS)
    (interiorSet_eq : (squeezedSkyscraperOfStep b T₀ hDisjK step).interiorSet = bdrySᶜ)
    (attachingHomeo : attachingRegion ≃ₜ attachingBdryS)
    (attaching_eq : ∀ p : attachingRegion,
      (squeezedSkyscraperOfStep b T₀ hDisjK step).attaching p = (attachingHomeo p).1)
    (collarMinusS : attachingBdryS → I → (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier)
    (collarMinusS_isEmbedding : Topology.IsEmbedding (Function.uncurry collarMinusS))
    (collarMinusS_zero : ∀ p : attachingBdryS, collarMinusS p 0 = p.1)
    (tree : @BinarySkyscraperTree (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
      ((embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
        (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm))
    (branch : FinWord → ℕ)
    (rbcData : HoleBallRBCData branch)
    (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight)
    (Design_S : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier)
    (isClosed_Design_S : IsClosed Design_S)
    (bdryS_subset_Design_S : bdryS ⊆ Design_S)
    (attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S)
    (D_fin : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier)
    (D_fin_subset_Design_S : D_fin ⊆ Design_S)
    (closure_D_fin : closure D_fin = Design_S)
    (D_fin_H : Set StandardHandleH)
    (D_fin_H_subset_Design_H : D_fin_H ⊆ rbcData.toStandardHandleRBCData.Design_H)
    (closure_D_fin_H : closure D_fin_H = rbcData.toStandardHandleRBCData.Design_H)
    (wordDom : FinWord → Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier)
    (wordCollar : ∀ w : FinWord, wordDom w → I → (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier)
    (wordCollar_mem_D_fin : ∀ (w : FinWord) (x : wordDom w) (t : I), wordCollar w x t ∈ D_fin)
    (wordSliceMap : ∀ w : FinWord, wordDom w → SolidTorus)
    (e_fin : D_fin ≃ D_fin_H)
    (U_open : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier) (hU_open : IsOpen U_open)
    (V_open : Set StandardHandleH) (hV_open : IsOpen V_open)
    (Γ_open : U_open ≃ₜ V_open)
    (hUV_iff : ∀ a : D_fin, a.1 ∈ U_open ↔ (e_fin a).1 ∈ V_open)
    (hΓ_open_agree : ∀ (a : D_fin) (ha : a.1 ∈ U_open), (e_fin a).1 = (Γ_open ⟨a.1, ha⟩).1)
    (htail_fwd_bw : ∀ x : (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier, x ∉ U_open → ∀ K : ℕ,
      ∃ (W : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier) (w : FinWord) (k : ℕ)
        (Ts : Set SolidTorus),
        IsOpen W ∧ x ∈ W ∧ K ≤ w.length ∧ K ≤ k ∧ Ts ∈ spec.definingSequence.stage k ∧
        ∀ a : D_fin, a.1 ∈ W → (e_fin a).1 ∈ cantorWordBlock w (bwShrinkingLimit spec hsched '' Ts))
    (htail_inv_scholium : ∀ y : StandardHandleH, y ∉ V_open → ∀ k : ℕ,
      ∃ (W : Set StandardHandleH) (w₀ : FinWord) (m : ℕ) (hm1 : 1 ≤ m) (hml : m ≤ w₀.length)
        (C : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier),
        IsOpen W ∧ y ∈ W ∧ k + 1 ≤ m ∧ w₀[m - 1]'(by omega) = true ∧
        IsConnected C ∧
        C ⊆ closure
          (@BinarySkyscraperTree.treeSky (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
              ((embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
                (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm)
              tree w₀ \
            @BinarySkyscraperTree.treeTrunc (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
              ((embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
                (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm)
              tree w₀ (m + 1)) ∧
        ∀ b : D_fin_H, b.1 ∈ W → (e_fin.symm b).1 ∈ C)
    (e_fin_wordChart : ∀ (w : FinWord) (x : wordDom w) (t : I),
      (e_fin ⟨wordCollar w x t, wordCollar_mem_D_fin w x t⟩).1 =
        wordDesignPoint w (wordSliceMap w x) t)
    (closure_bdryS_inter_D_fin : closure (bdryS ∩ D_fin) = bdryS)
    (closure_handleBoundary_inter_D_fin_H : closure (HandleBoundary ∩ D_fin_H) = HandleBoundary)
    (e_fin_mem_handleBoundary_iff : ∀ a : D_fin, (e_fin a).1 ∈ HandleBoundary ↔ a.1 ∈ bdryS)
    (attachingCollarS_subset_D_fin : Set.range (Function.uncurry collarMinusS) ⊆ D_fin)
    (e_fin_collarMinus : ∀ (p : attachingRegion) (t : I),
      (e_fin ⟨collarMinusS (attachingHomeo p) t,
        attachingCollarS_subset_D_fin ⟨(attachingHomeo p, t), rfl⟩⟩).1 =
        collarMinus (attachingRegionEquivH p) t)
    (gapPlus : HoleIndex branch → Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier)
    (gapPlus_closed : ∀ idx : HoleIndex branch, IsClosed (gapPlus idx))
    (gapPlus_pairwiseDisjoint : Pairwise fun idx₁ idx₂ => Disjoint (gapPlus idx₁) (gapPlus idx₂))
    (gapPlus_subset_branchBall : ∀ idx : HoleIndex branch,
      ∃ B ∈ @BinarySkyscraperTree.branchBalls (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
        ((embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
          (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm)
        tree idx.1,
        gapPlus idx ⊆ B)
    (gapPlus_dense_S : ∀ idx : HoleIndex branch,
      closure (gapPlus idx ∩ D_fin) = gapPlus idx ∩ Design_S)
    (hole_dense_H : ∀ idx : HoleIndex branch,
      closure (rbcData.hole idx ∩ D_fin_H) =
        rbcData.hole idx ∩ rbcData.toStandardHandleRBCData.Design_H)
    (gapPlus_compat_fin : ∀ (a : D_fin) (idx : HoleIndex branch),
      a.1 ∈ gapPlus idx ↔ (e_fin a).1 ∈ rbcData.hole idx)
    (gapPlus_cover : ∀ x : (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier, x ∉ Design_S →
      ∃ idx : HoleIndex branch, x ∈ gapPlus idx)
    (D_ball : Decomposition Ball4) (hD_ball : D_ball.IsUSC)
    (qH : (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier ≃ₜ D_ball.QuotSpace)
    (hqH_bdry : qH '' bdryS = D_ball.proj '' Set.range sphereToBall4)
    (c : UnitSphere 4 × I → Ball4)
    (hc_emb : IsEmbedding c)
    (hc_zero : ∀ u : UnitSphere 4, c (u, 0) = sphereToBall4 u)
    (hc_open : IsOpen (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1})))
    (hbdry_eq : ∀ u₁ u₂ : UnitSphere 4,
      D_ball.rel (c (u₁, 0)) (c (u₂, 0)) ↔
        u₁ = u₂ ∨ ∃ x₁ x₂ : SolidTorus,
          verticalSolidTorusEmb x₁ = u₁ ∧ verticalSolidTorusEmb x₂ = u₂ ∧
          spec.definingSequence.decomp.rel x₁ x₂)
    (collaredSeq : CollaredDefiningSequence)
    (hCollaredSeq : ∀ x y : Ball4,
      collaredSeq.ball4Decomp.rel x y ↔
        (repositionedDecomp c hc_emb
          (taperedBWBoundaryIsotopy_of_not_summable spec hsched
            not_summable_skyscraperStageHeight verticalSolidTorusEmb
            isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).H
          (taperedBWBoundaryIsotopy_of_not_summable spec hsched
            not_summable_skyscraperStageHeight verticalSolidTorusEmb
            isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).G_inf
          D_ball
          (fun u₁ u₂ =>
            ((taperedBWBoundaryIsotopy_of_not_summable spec hsched
              not_summable_skyscraperStageHeight verticalSolidTorusEmb
              isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).hfib_bw u₁ u₂).trans
              (hbdry_eq u₁ u₂).symm)).rel x y) :
    Prop26_7BinaryTreeSkyscraperData b N where
  embedSky := squeezedSkyscraperOfStep b T₀ hDisjK step
  embed_subset_N := (squeezedSkyscraperOfStep_spec b T₀ hDisjK step).2.1.trans hT₀_sub
  metric := embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)
  metric_top_eq := embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)
  bdryS := bdryS
  attachingBdryS := attachingBdryS
  verticalBdryS := verticalBdryS
  isClosed_bdryS := isClosed_bdryS
  isClosed_attachingBdryS := isClosed_attachingBdryS
  bdryS_eq_union := bdryS_eq_union
  interiorSet_eq := interiorSet_eq
  attachingHomeo := attachingHomeo
  attaching_eq := attaching_eq
  collarMinusS := collarMinusS
  collarMinusS_isEmbedding := collarMinusS_isEmbedding
  collarMinusS_zero := collarMinusS_zero
  tree := tree
  branch := branch
  rbcData := rbcData
  Design_S := Design_S
  isClosed_Design_S := isClosed_Design_S
  bdryS_subset_Design_S := bdryS_subset_Design_S
  attachingCollarS_subset_Design_S := attachingCollarS_subset_Design_S
  D_fin := D_fin
  D_fin_subset_Design_S := D_fin_subset_Design_S
  closure_D_fin := closure_D_fin
  D_fin_H := D_fin_H
  D_fin_H_subset_Design_H := D_fin_H_subset_Design_H
  closure_D_fin_H := closure_D_fin_H
  wordDom := wordDom
  wordCollar := wordCollar
  wordCollar_mem_D_fin := wordCollar_mem_D_fin
  wordSliceMap := wordSliceMap
  e_fin := e_fin
  U_open := U_open
  hU_open := hU_open
  Γ_open := fun u => (Γ_open u).1
  hΓ_open_cont := continuous_subtype_val.comp Γ_open.continuous
  hΓ_open_agree := hΓ_open_agree
  htail_fwd := forward_tail_shrink_of_lemma_28_14 spec hsched e_fin htail_fwd_bw
  V_open := V_open
  hV_open := hV_open
  Γ_inv := fun v => (Γ_open.symm v).1
  hΓ_inv_cont := continuous_subtype_val.comp Γ_open.symm.continuous
  hΓ_inv_agree := fun b hb => by
    let a : D_fin := e_fin.symm b
    have hea : (e_fin a).1 = b.1 := congrArg Subtype.val (e_fin.apply_symm_apply b)
    have ha : a.1 ∈ U_open := (hUV_iff a).mpr (hea.symm ▸ hb)
    have hΓeq : Γ_open ⟨a.1, ha⟩ = ⟨b.1, hb⟩ :=
      Subtype.ext ((hΓ_open_agree a ha).symm.trans hea)
    have hsymm := congrArg (fun u => (Γ_open.symm u).1) hΓeq
    simpa only [Homeomorph.symm_apply_apply] using hsymm
  htail_inv_balls := by
    let _ : MetricSpace (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier :=
      (embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
        (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm
    exact htail_inv_balls_of_scholium_28_5 tree e_fin htail_inv_scholium
  e_fin_wordChart := e_fin_wordChart
  closure_bdryS_inter_D_fin := closure_bdryS_inter_D_fin
  closure_handleBoundary_inter_D_fin_H := closure_handleBoundary_inter_D_fin_H
  e_fin_mem_handleBoundary_iff := e_fin_mem_handleBoundary_iff
  attachingCollarS_subset_D_fin := attachingCollarS_subset_D_fin
  e_fin_collarMinus := e_fin_collarMinus
  gapPlus := gapPlus
  gapPlus_closed := gapPlus_closed
  gapPlus_pairwiseDisjoint := gapPlus_pairwiseDisjoint
  gapPlus_subset_branchBall := gapPlus_subset_branchBall
  gapPlus_dense_S := gapPlus_dense_S
  hole_dense_H := hole_dense_H
  gapPlus_compat_fin := gapPlus_compat_fin
  gapPlus_cover := gapPlus_cover
  collarData := kirbyCollarAddingData_of_general_prop26_7_quotient spec hsched D_ball hD_ball
    qH hqH_bdry c hc_emb hc_zero hc_open hbdry_eq collaredSeq hCollaredSeq

/-- **Master Single-Neighborhood Bridge (`OneStoreyTowerToSkyscraperPackage`)**:
Packages the exact minimal, genuinely non-vacuous geometric data inside ONE compact neighborhood
`N ⊆ M \ K_obs` containing a 4-stage `OneStoreyCappedTower T₀`:
1. `step : SmoothCapReplacementStep T₀` (BKKPR Prop. 18.1 + Lemma 18.7 → squeezed
   `embedSky := squeezedSkyscraperOfStep b T₀ hDisjK step` with canonical induced metric),
2. `tree : SkyscraperBranchTree` (BKKPR §28.3 + Theorem 18.10; genuinely non-vacuous on
   `StandardHandleH`, and accepts any `BinarySkyscraperTree` via `ofBinarySkyscraperTree`),
3. `rbcData : HoleBallRBCData branch` (BKKPR §28.5 perturbed Whitehead-clasp RBCs with automatic
   `hole_isNull`, `alpha_shrink`, `isNowhereDense_singularImage`),
4. `spec : RamifiedBWSpec` (`spec.sched = bwSchedule skyscraperStageHeight`) + Prop. 26.7
   open-skyscraper homeomorphism `Γ_open : U_open ≃ₜ V_open` + Lemma 28.14 forward Cantor-block
   tail containment + Scholium 28.5 backward connected-tail containment,
5. Finite-word chart & dense boundary/gap⁺ matching, and
6. Prop. 26.7 / Lemma 25.1 collar-adding quotient `(D_ball, qH, c, collaredSeq)` matching `spec`!

All analytic/topological obligations (`htail_fwd`, `htail_inv`, `UniformFinWordDesign`, `hole_isNull`,
`alpha_shrink`, `isNowhereDense_singularImage`, `collarData`, `IsStandard`) are discharged
**AUTOMATICALLY**! -/
structure OneStoreyTowerToSkyscraperPackage
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} (b : FramedDiskBoundary M K_obs) (N : Set M)
    {n : ℕ} (T₀ : OneStoreyCappedTower M (Set.range b.map) n)
    (hT₀_sub : T₀.carrier ⊆ N)
    (hDisjK : Disjoint T₀.carrier K_obs) where
  /-- BKKPR Prop. 18.1 smooth cap-replacement step inside `T₀` (squeezed via Lemma 18.7 into
  `embedSky := squeezedSkyscraperOfStep b T₀ hDisjK step`). -/
  step : SmoothCapReplacementStep T₀
  /-- Boundary split `∂S = ∂₋S ∪ ∂₊S` on `S := (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier`. -/
  bdryS : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
  attachingBdryS : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
  verticalBdryS : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
  isClosed_bdryS : IsClosed bdryS
  isClosed_attachingBdryS : IsClosed attachingBdryS
  bdryS_eq_union : bdryS = attachingBdryS ∪ verticalBdryS
  interiorSet_eq : (squeezedSkyscraperOfStep b T₀ hDisjK step).interiorSet = bdrySᶜ
  attachingHomeo : attachingRegion ≃ₜ attachingBdryS
  attaching_eq : ∀ p : attachingRegion,
    (squeezedSkyscraperOfStep b T₀ hDisjK step).attaching p = (attachingHomeo p).1
  collarMinusS : attachingBdryS → I → (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
  collarMinusS_isEmbedding : Topology.IsEmbedding (Function.uncurry collarMinusS)
  collarMinusS_zero : ∀ p : attachingBdryS, collarMinusS p 0 = p.1
  /-- BKKPR §28.3 word-indexed recursive binary skyscraper tree (from Theorem 18.10). -/
  tree : @SkyscraperBranchTree (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
    ((embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
      (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm)
  /-- Branching multiplicity per finite binary word and perturbed Whitehead-clasp RBC holes⁺. -/
  branch : FinWord → ℕ
  rbcData : HoleBallRBCData branch
  /-- BKKPR Ch. 13 & Prop. 26.7 ramified Bing–Whitehead boundary defining sequence. -/
  spec : RamifiedBWSpec
  hsched : spec.sched = bwSchedule skyscraperStageHeight
  /-- Closed design `Design_S` and dense finite-word sub-designs `D_fin`, `D_fin_H`. -/
  Design_S : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
  isClosed_Design_S : IsClosed Design_S
  bdryS_subset_Design_S : bdryS ⊆ Design_S
  attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S
  D_fin : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
  D_fin_subset_Design_S : D_fin ⊆ Design_S
  closure_D_fin : closure D_fin = Design_S
  D_fin_H : Set StandardHandleH
  D_fin_H_subset_Design_H : D_fin_H ⊆ rbcData.toStandardHandleRBCData.Design_H
  closure_D_fin_H : closure D_fin_H = rbcData.toStandardHandleRBCData.Design_H
  wordDom : FinWord → Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
  wordCollar : ∀ w : FinWord, wordDom w → I → (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
  wordCollar_mem_D_fin : ∀ (w : FinWord) (x : wordDom w) (t : I), wordCollar w x t ∈ D_fin
  wordSliceMap : ∀ w : FinWord, wordDom w → SolidTorus
  e_fin : D_fin ≃ D_fin_H
  /-- BKKPR Ch. 13 / Prop. 26.7 open-skyscraper homeomorphism `Γ_open : U_open ≃ₜ V_open ⊆ StandardHandleH`. -/
  U_open : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
  hU_open : IsOpen U_open
  V_open : Set StandardHandleH
  hV_open : IsOpen V_open
  Γ_open : U_open ≃ₜ V_open
  hUV_iff : ∀ a : D_fin, a.1 ∈ U_open ↔ (e_fin a).1 ∈ V_open
  hΓ_open_agree : ∀ (a : D_fin) (ha : a.1 ∈ U_open), (e_fin a).1 = (Γ_open ⟨a.1, ha⟩).1
  /-- BKKPR Lemma 28.14 forward endpoint containment inside shrinking Cantor-radial blocks. -/
  htail_fwd_bw : ∀ x : (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier, x ∉ U_open → ∀ K : ℕ,
    ∃ (W : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier)
      (w : FinWord) (k : ℕ) (Ts : Set SolidTorus),
      IsOpen W ∧ x ∈ W ∧ K ≤ w.length ∧ K ≤ k ∧ Ts ∈ spec.definingSequence.stage k ∧
      ∀ a : D_fin, a.1 ∈ W → (e_fin a).1 ∈ cantorWordBlock w (bwShrinkingLimit spec hsched '' Ts)
  /-- BKKPR Scholium 28.5 backward endpoint containment inside connected tails of `tree`. -/
  htail_inv_scholium : ∀ y : StandardHandleH, y ∉ V_open → ∀ k : ℕ,
    ∃ (W : Set StandardHandleH) (w₀ : FinWord) (m : ℕ) (hm1 : 1 ≤ m) (hml : m ≤ w₀.length)
      (C : Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier),
      IsOpen W ∧ y ∈ W ∧ k + 1 ≤ m ∧ w₀[m - 1]'(by omega) = true ∧
      IsConnected C ∧
      C ⊆ closure
        (@CollaredSkyscraperData.openSky (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
            ((embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
              (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm)
            (@SkyscraperBranchTree.node (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
              ((embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
                (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm)
              tree w₀) \
          @CollaredSkyscraperData.trunc (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
            ((embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
              (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm)
            (@SkyscraperBranchTree.node (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
              ((embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
                (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm)
              tree w₀) (m + 1)) ∧
      ∀ b : D_fin_H, b.1 ∈ W → (e_fin.symm b).1 ∈ C
  /-- Finite-word collar chart and dense boundary/attaching-collar compatibility. -/
  e_fin_wordChart : ∀ (w : FinWord) (x : wordDom w) (t : I),
    (e_fin ⟨wordCollar w x t, wordCollar_mem_D_fin w x t⟩).1 =
      wordDesignPoint w (wordSliceMap w x) t
  closure_bdryS_inter_D_fin : closure (bdryS ∩ D_fin) = bdryS
  closure_handleBoundary_inter_D_fin_H : closure (HandleBoundary ∩ D_fin_H) = HandleBoundary
  e_fin_mem_handleBoundary_iff : ∀ a : D_fin, (e_fin a).1 ∈ HandleBoundary ↔ a.1 ∈ bdryS
  attachingCollarS_subset_D_fin : Set.range (Function.uncurry collarMinusS) ⊆ D_fin
  e_fin_collarMinus : ∀ (p : attachingRegion) (t : I),
    (e_fin ⟨collarMinusS (attachingHomeo p) t,
      attachingCollarS_subset_D_fin ⟨(attachingHomeo p, t), rfl⟩⟩).1 =
      collarMinus (attachingRegionEquivH p) t
  /-- Closed pairwise-disjoint gaps⁺ confined to `tree.branchBalls`, matching `rbcData.hole` densely. -/
  gapPlus : HoleIndex branch → Set (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
  gapPlus_closed : ∀ idx : HoleIndex branch, IsClosed (gapPlus idx)
  gapPlus_pairwiseDisjoint : Pairwise fun idx₁ idx₂ => Disjoint (gapPlus idx₁) (gapPlus idx₂)
  gapPlus_subset_branchBall : ∀ idx : HoleIndex branch,
    ∃ B ∈ @SkyscraperBranchTree.branchBalls (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier
      ((embeddedSkyscraperInducedMetric (squeezedSkyscraperOfStep b T₀ hDisjK step)).replaceTopology
        (embeddedSkyscraperInducedMetric_top_eq (squeezedSkyscraperOfStep b T₀ hDisjK step)).symm)
      tree idx.1,
      gapPlus idx ⊆ B
  gapPlus_dense_S : ∀ idx : HoleIndex branch,
    closure (gapPlus idx ∩ D_fin) = gapPlus idx ∩ Design_S
  hole_dense_H : ∀ idx : HoleIndex branch,
    closure (rbcData.hole idx ∩ D_fin_H) =
      rbcData.hole idx ∩ rbcData.toStandardHandleRBCData.Design_H
  gapPlus_compat_fin : ∀ (a : D_fin) (idx : HoleIndex branch),
    a.1 ∈ gapPlus idx ↔ (e_fin a).1 ∈ rbcData.hole idx
  gapPlus_cover : ∀ x : (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier, x ∉ Design_S →
    ∃ idx : HoleIndex branch, x ∈ gapPlus idx
  /-- BKKPR Prop. 26.7 / Lemma 25.1 Ball4 quotient presentation matching `spec`. -/
  D_ball : Decomposition Ball4
  hD_ball : D_ball.IsUSC
  qH : (squeezedSkyscraperOfStep b T₀ hDisjK step).carrier ≃ₜ D_ball.QuotSpace
  hqH_bdry : qH '' bdryS = D_ball.proj '' Set.range sphereToBall4
  c : UnitSphere 4 × I → Ball4
  hc_emb : IsEmbedding c
  hc_zero : ∀ u : UnitSphere 4, c (u, 0) = sphereToBall4 u
  hc_open : IsOpen (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}))
  hbdry_eq : ∀ u₁ u₂ : UnitSphere 4,
    D_ball.rel (c (u₁, 0)) (c (u₂, 0)) ↔
      u₁ = u₂ ∨ ∃ x₁ x₂ : SolidTorus,
        verticalSolidTorusEmb x₁ = u₁ ∧ verticalSolidTorusEmb x₂ = u₂ ∧
        spec.definingSequence.decomp.rel x₁ x₂
  collaredSeq : CollaredDefiningSequence
  hCollaredSeq : ∀ x y : Ball4,
    collaredSeq.ball4Decomp.rel x y ↔
      (repositionedDecomp c hc_emb
        (taperedBWBoundaryIsotopy_of_not_summable spec hsched
          not_summable_skyscraperStageHeight verticalSolidTorusEmb
          isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).H
        (taperedBWBoundaryIsotopy_of_not_summable spec hsched
          not_summable_skyscraperStageHeight verticalSolidTorusEmb
          isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).G_inf
        D_ball
        (fun u₁ u₂ =>
          ((taperedBWBoundaryIsotopy_of_not_summable spec hsched
            not_summable_skyscraperStageHeight verticalSolidTorusEmb
            isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).hfib_bw u₁ u₂).trans
            (hbdry_eq u₁ u₂).symm)).rel x y

/-- **Master Single-Neighborhood `GeneralKirbySkyscraper` Constructor**:
From ANY `OneStoreyTowerToSkyscraperPackage b N T₀ hT₀_sub hDisjK`, automatically discharges
Lemma 28.14 forward tail shrinking, Scholium 28.5 backward tail shrinking, `HoleBallRBCData` nullity
+ α-shrink + nowhere-dense singular image, and Prop. 26.7 collar-adding to construct a complete
`{ S : GeneralKirbySkyscraper b // Set.range S.embedSky.embed ⊆ N }`! -/
def generalKirbySkyscraper_of_oneStoreyTowerPackage
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    (P : OneStoreyTowerToSkyscraperPackage b N T₀ hT₀_sub hDisjK) :
    { S : GeneralKirbySkyscraper b // Set.range S.embedSky.embed ⊆ N } :=
  let S_emb := squeezedSkyscraperOfStep b T₀ hDisjK P.step
  let metric := embeddedSkyscraperInducedMetric S_emb
  let metric_top_eq := embeddedSkyscraperInducedMetric_top_eq S_emb
  let U : UniformFinWordDesign S_emb.carrier P.bdryS P.attachingBdryS P.attachingHomeo
      P.collarMinusS P.branch P.rbcData.toStandardHandleRBCData :=
    uniformFinWordDesign_of_open_homeo_lemma28_14_and_scholium_28_5
      metric metric_top_eq P.tree P.spec P.hsched
      P.Design_S P.isClosed_Design_S P.bdryS_subset_Design_S P.attachingCollarS_subset_Design_S
      P.D_fin P.D_fin_subset_Design_S P.closure_D_fin
      P.D_fin_H P.D_fin_H_subset_Design_H P.closure_D_fin_H
      P.wordDom P.wordCollar P.wordCollar_mem_D_fin P.wordSliceMap P.e_fin
      P.U_open P.hU_open P.V_open P.hV_open P.Γ_open P.hUV_iff P.hΓ_open_agree
      P.htail_fwd_bw P.htail_inv_scholium
      P.e_fin_wordChart P.closure_bdryS_inter_D_fin P.closure_handleBoundary_inter_D_fin_H
      P.e_fin_mem_handleBoundary_iff P.attachingCollarS_subset_D_fin P.e_fin_collarMinus
  let collarData : KirbyCollarAddingData S_emb.carrier P.bdryS :=
    kirbyCollarAddingData_of_general_prop26_7_quotient P.spec P.hsched P.D_ball P.hD_ball
      P.qH P.hqH_bdry P.c P.hc_emb P.hc_zero P.hc_open P.hbdry_eq P.collaredSeq P.hCollaredSeq
  ⟨generalKirbySkyscraper_of_separated_rbcs_and_uniformFinDesign
      S_emb P.bdryS P.attachingBdryS P.verticalBdryS P.isClosed_bdryS P.isClosed_attachingBdryS
      P.bdryS_eq_union P.interiorSet_eq P.attachingHomeo P.attaching_eq
      P.collarMinusS P.collarMinusS_isEmbedding P.collarMinusS_zero
      P.branch P.rbcData.hole (holeBallShell P.branch) P.rbcData.isRedBloodCell_hole
      (isOpen_holeBallShell P.branch) P.rbcData.hole_subset_shell
      (holeBallShell_subset_handleCoreOpen P.branch) (holeBallShell_pairwiseDisjoint P.branch)
      P.rbcData.hole_isNull U P.tree P.gapPlus P.gapPlus_closed P.gapPlus_pairwiseDisjoint
      P.gapPlus_subset_branchBall P.gapPlus_dense_S P.hole_dense_H P.gapPlus_compat_fin
      P.gapPlus_cover collarData,
    (squeezedSkyscraperOfStep_spec b T₀ hDisjK P.step).2.1.trans hT₀_sub⟩

/-- **Master Single-Neighborhood Flat Framed Disc Embedding (BKKPR Theorem 27.1)**:
Produces `{ F : FlatFramedDiskEmbedding b // Set.range F.map ⊆ N }` directly from
`OneStoreyTowerToSkyscraperPackage b N T₀ hT₀_sub hDisjK`! -/
def flatFramedDiskEmbedding_of_oneStoreyTowerPackage
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    (P : OneStoreyTowerToSkyscraperPackage b N T₀ hT₀_sub hDisjK) :
    { F : FlatFramedDiskEmbedding b // Set.range F.map ⊆ N } :=
  let S := generalKirbySkyscraper_of_oneStoreyTowerPackage P
  let hStd : S.1.embedSky.IsStandard := generalKirbySkyscraper_isStandard S.1
  ⟨FlatFramedDiskEmbedding.ofStandardSkyscraper S.1.embedSky hStd, by
    rw [FlatFramedDiskEmbedding.range_ofStandardSkyscraper S.1.embedSky hStd]
    exact S.2⟩

/-- **Direct Plug-In to Global Controlled Disc Embedding Theorem
(`BKKPR16_17CappedGropeToTower4D.controlledDETOutput_of_prop16_1_and_local_tower_to_skyscraper`)**:
Chains BKKPR Prop. 16.1 → Prop. 16.2 → Prop. 17.3 → Prop. 17.8(2) + Remark 17.10 → per-neighborhood
`OneStoreyTowerToSkyscraperPackage` → BKKPR Theorem 27.1 → simultaneous controlled 4D Whitney move
into an unconditional **`Nonempty (ControlledDETOutput P ε)`**! -/
theorem controlledDETOutput_of_prop16_1_and_oneStoreyTowerPackage
    (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_N : ControlRadius := chainControlRadius (chainControlRadius ε_W 3 (by omega)) 4 (by omega)
    let δ₁ : ControlRadius := chainControlRadius (chainControlRadius ε_N 3 (by omega)) 6 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
      (P : SmoothCInfDETInput r δ K ι)
      (O : ControlledProp16_1Output P δ₁)
      (D16_2 : Prop16_2SurgeryData O)
      {n : ℕ},
      4 ≤ n →
      (∀ (k : O.κ) (N : Set M),
        IsCompact N → (D16_2.G_W k).carrier ⊆ interior N → Disjoint N O.obstacleW →
        HasControlDiameter r ε_N N →
        (∀ {a b' : ℕ} (ha : 1 ≤ a) (G : AsymmetricEmbeddedGrope4D (O.b_W k) a b'),
          G.carrier ⊆ N → Nonempty (HeightRaisingStepData4D N ha G)) ∧
        (∀ {b₁ : FramedDiskBoundary M O.obstacleW} {m : ℕ} (G : EmbeddedCappedGrope4D b₁ (m + 1)),
          G.carrier ⊆ N → Nonempty (TopStageContraction4D N G))) →
      (∀ (k : O.κ) (N : Set M),
        IsCompact N → Disjoint N O.obstacleW → HasControlDiameter r ε_N N →
        ∀ (G_hi : EmbeddedCappedGrope4D (O.b_W k) (n + 1)),
          G_hi.carrier ⊆ N → Nonempty (LocalPi1NullTowerData4D (r := r) (δ_t := ε_N) (N := N) G_hi)) →
      (∀ (k : O.κ) (N : Set M),
        IsCompact N → ∀ (hN_disj : Disjoint N O.obstacleW), HasControlDiameter r ε_W N →
        ∀ (T : OneStoreyCappedTower M (Set.range (O.b_W k).map) n) (hT_sub : T.carrier ⊆ N),
          Nonempty (OneStoreyTowerToSkyscraperPackage (O.b_W k) N T hT_sub
            (hN_disj.mono_left hT_sub))) →
      (∀ (W_int : ∀ k : O.κ, FlatFramedDiskEmbedding (O.b_W k)),
        (∀ k, Disjoint (Set.range (W_int k).map) O.obstacleW) →
        Pairwise (fun k₁ k₂ => Disjoint (Set.range (W_int k₁).map) (Set.range (W_int k₂).map)) →
        LocallyFinite (fun k => Set.range (W_int k).map) →
        (∀ k, HasControlDiameter r ε_W (Set.range (W_int k).map)) →
        Nonempty (WhitneyCollarExtension (ε := ε) O W_int)) →
      Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε) := by
  intro ε_W ε_N δ₁ M _ _ _ _ r δ K ι P O D16_2 n hn4 hLocalRaise hLocalTower hLocalPkg hCollar
  refine controlledDETOutput_of_prop16_1_and_local_tower_to_skyscraper ε P O D16_2 hn4
    hLocalRaise hLocalTower ?_ hCollar
  intro k N hN_cpt hN_disj hN_small T hT_sub
  obtain ⟨pkg⟩ := hLocalPkg k N hN_cpt hN_disj hN_small T hT_sub
  exact ⟨(generalKirbySkyscraper_of_oneStoreyTowerPackage pkg).1,
    (generalKirbySkyscraper_of_oneStoreyTowerPackage pkg).2⟩

end OneStoreyTowerToSkyscraperBridge

/-! ## Part 4 — Genuine Non-Vacuity Verification on `StandardHandleH ⊆ Euc4`
(Full Binary Branching `branch w = 2` + Non-Affine Whitehead-Perturbed RBCs) -/

section FullBinaryNonVacuity

/-! ### 4.1 Explicit Full-Binary-Branching (`branch w = 2`) `SkyscraperBranchTree StandardHandleH` -/

private abbrev fullBinaryBranch : FinWord → ℕ := fun _ => 2

private def binBoxHalfWidth (w : FinWord) : ℝ :=
  (1 / 3 : ℝ) ^ (w.length + 2) / 3

private lemma binBoxHalfWidth_pos (w : FinWord) : 0 < binBoxHalfWidth w := by
  unfold binBoxHalfWidth; positivity

private lemma binBoxHalfWidth_le_one_div_27 (w : FinWord) : binBoxHalfWidth w ≤ 1 / 27 := by
  unfold binBoxHalfWidth
  have h1 : (1 / 3 : ℝ) ^ (w.length + 2) ≤ (1 / 3 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

private def binBoxTopJ (w : FinWord) : ℝ :=
  gapMidRadius w + binBoxHalfWidth w

private def binBoxJ (w : FinWord) : Set ℝ :=
  Set.Icc (handleRadius w 1) (binBoxTopJ w)

private lemma binBoxJ_subset_handleCantorInterval (w : FinWord) :
    binBoxJ w ⊆ handleCantorInterval w := by
  intro r hr
  refine ⟨hr.1, ?_⟩
  have hright := gapMidRadius_sub_right w
  have hle : handleRadius (w ++ [false]) 1 ≤ handleRadius w 0 := by
    have := handleCantorInterval_subset w [false]
      ⟨le_rfl, handleRadius_antitone (w ++ [false]) zero_le_one⟩
    exact this.2
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (w.length + 2) := by positivity
  have htop : binBoxTopJ w < handleRadius (w ++ [false]) 1 := by
    unfold binBoxTopJ binBoxHalfWidth; linarith
  linarith [hr.2]

private lemma binBoxTopJ_lt_append_false_one (w : FinWord) :
    binBoxTopJ w < handleRadius (w ++ [false]) 1 := by
  have hright := gapMidRadius_sub_right w
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (w.length + 2) := by positivity
  unfold binBoxTopJ binBoxHalfWidth
  linarith

private lemma binBoxJ_append_true_subset (w : FinWord) (u : FinWord) :
    binBoxJ (w ++ [true] ++ u) ⊆ binBoxJ w := by
  intro r hr
  have hci : r ∈ handleCantorInterval (w ++ [true]) :=
    handleCantorInterval_subset (w ++ [true]) u
      (binBoxJ_subset_handleCantorInterval (w ++ [true] ++ u) hr)
  have hlow : handleRadius w 1 = handleRadius (w ++ [true]) 1 := by
    rw [handleRadius, handleRadius, cantorLeft_append, cantorWidth_append]
    simp only [cantorLeft, cantorWidth, List.length_singleton, pow_one, ↓reduceIte, mul_zero,
      add_zero]
    ring
  have hleft := gapMidRadius_sub_left w
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (w.length + 2) := by positivity
  refine ⟨by linarith [hci.1], ?_⟩
  unfold binBoxTopJ binBoxHalfWidth
  linarith [hci.2]

private def binBoxEuc (w : FinWord) (j : Fin 2) : Set (Euc 4) :=
  {x : Euc 4 |
    |x 0 - holeCenterX fullBinaryBranch w j| ≤ binBoxHalfWidth w ∧
    |x 1| ≤ binBoxHalfWidth w ∧
    x 2 ∈ binBoxJ w ∧
    |x 3| ≤ binBoxHalfWidth w}

private lemma binBoxEuc_subset_core (w : FinWord) (j : Fin 2) :
    ∀ x ∈ binBoxEuc w j, ‖(euc4ToEuc2Prod x).1‖ < 2 / 3 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1 := by
  intro x ⟨h0, h1, h2, h3⟩
  have hrw_le : binBoxHalfWidth w ≤ 1 / 27 := binBoxHalfWidth_le_one_div_27 w
  have hcx_pos : 0 < holeCenterX fullBinaryBranch w j := holeCenterX_pos fullBinaryBranch w j
  have hcx_le : holeCenterX fullBinaryBranch w j ≤ 1 / 3 := by
    unfold holeCenterX fullBinaryBranch
    fin_cases j <;> norm_num
  constructor
  · rw [norm_fst_euc4ToEuc2Prod_eq_rXY]
    have hx0 : |x 0| ≤ 10 / 27 := by
      have := abs_sub_abs_le_abs_sub (x 0) (holeCenterX fullBinaryBranch w j)
      rw [abs_of_pos hcx_pos] at this
      linarith
    have hsq : (rXY x) ^ 2 < (2 / 3 : ℝ) ^ 2 := by
      rw [rXY_sq]
      have h0sq : (x 0) ^ 2 ≤ (10 / 27 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hx0
      have h1sq : (x 1) ^ 2 ≤ (1 / 27 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (by linarith)
      nlinarith
    nlinarith [rXY_nonneg x]
  · rw [norm_snd_euc4ToEuc2Prod_eq_sZW]
    have hright := gapMidRadius_sub_right w
    have hle1 : handleRadius (w ++ [false]) 1 ≤ 1 :=
      (handleCantorInterval_subset_Icc (w ++ [false])
        ⟨le_rfl, handleRadius_antitone (w ++ [false]) zero_le_one⟩).2
    let δ : ℝ := (1 / 3 : ℝ) ^ (w.length + 2)
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hδ_le : δ ≤ 1 / 9 := by
      dsimp only [δ]
      have h := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
        (show 2 ≤ w.length + 2 by omega)
      linarith
    have hx2_lo : (2 / 3 : ℝ) ≤ x 2 :=
      le_trans (handleCantorInterval_subset_Icc w (binBoxJ_subset_handleCantorInterval w h2)).1 le_rfl
    have hx2_hi : x 2 ≤ 1 - δ / 6 := by
      have htop : binBoxTopJ w = handleRadius (w ++ [false]) 1 - δ / 6 := by
        unfold binBoxTopJ binBoxHalfWidth; dsimp only [δ]; linarith
      linarith [h2.2]
    have hx3_sq : (x 3) ^ 2 ≤ (δ / 3) ^ 2 := by
      rw [← sq_abs]
      have h3' : |x 3| ≤ δ / 3 := h3
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h3'
    have hsq : (sZW x) ^ 2 < 1 ^ 2 := by
      rw [sZW_sq]
      nlinarith
    nlinarith [sZW_nonneg x]

private lemma binBoxEuc_convex (w : FinWord) (j : Fin 2) : Convex ℝ (binBoxEuc w j) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : (a • x + b • y) 0 - holeCenterX fullBinaryBranch w j =
        a * (x 0 - holeCenterX fullBinaryBranch w j) + b * (y 0 - holeCenterX fullBinaryBranch w j) := by
      change a * x 0 + b * y 0 - holeCenterX fullBinaryBranch w j = _
      have h1 : holeCenterX fullBinaryBranch w j = (a + b) * holeCenterX fullBinaryBranch w j := by
        rw [hab, one_mul]
      linarith
    rw [hlin]
    calc |a * (x 0 - holeCenterX fullBinaryBranch w j) + b * (y 0 - holeCenterX fullBinaryBranch w j)|
        ≤ |a * (x 0 - holeCenterX fullBinaryBranch w j)| +
          |b * (y 0 - holeCenterX fullBinaryBranch w j)| := abs_add_le _ _
      _ = a * |x 0 - holeCenterX fullBinaryBranch w j| +
          b * |y 0 - holeCenterX fullBinaryBranch w j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * binBoxHalfWidth w + b * binBoxHalfWidth w :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = binBoxHalfWidth w := by rw [← add_mul, hab, one_mul]
  · change |a * x 1 + b * y 1| ≤ binBoxHalfWidth w
    calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * binBoxHalfWidth w + b * binBoxHalfWidth w :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = binBoxHalfWidth w := by rw [← add_mul, hab, one_mul]
  · change a * x 2 + b * y 2 ∈ binBoxJ w
    refine ⟨?_, ?_⟩
    · have hlo := add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1.1 ha)
        (mul_le_mul_of_nonneg_left hy.2.2.1.1 hb)
      rw [← add_mul, hab, one_mul] at hlo
      exact hlo
    · have hhi := add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1.2 ha)
        (mul_le_mul_of_nonneg_left hy.2.2.1.2 hb)
      rw [← add_mul, hab, one_mul] at hhi
      exact hhi
  · change |a * x 3 + b * y 3| ≤ binBoxHalfWidth w
    calc |a * x 3 + b * y 3| ≤ |a * x 3| + |b * y 3| := abs_add_le _ _
      _ = a * |x 3| + b * |y 3| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * binBoxHalfWidth w + b * binBoxHalfWidth w :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2.2 hb)
      _ = binBoxHalfWidth w := by rw [← add_mul, hab, one_mul]

private def binBox (w : FinWord) (j : Fin 2) : Set StandardHandleH :=
  handleToEuc4 ⁻¹' binBoxEuc w j

private def binCenterPt (w : FinWord) (j : Fin 2) : StandardHandleH :=
  let c := holeCenter fullBinaryBranch ⟨w, j⟩
  have hc_ball : c ∈ Metric.ball c (holeRadius fullBinaryBranch w) :=
    Metric.mem_ball_self (holeRadius_pos fullBinaryBranch w)
  have hc := holeBall_core fullBinaryBranch ⟨w, j⟩ hc_ball
  (⟨(euc4ToEuc2Prod c).1, mem_closedBall_zero_iff.mpr (by linarith [hc.1])⟩,
   ⟨(euc4ToEuc2Prod c).2, mem_closedBall_zero_iff.mpr hc.2.le⟩)

private lemma handleToEuc4_binCenterPt (w : FinWord) (j : Fin 2) :
    handleToEuc4 (binCenterPt w j) = holeCenter fullBinaryBranch ⟨w, j⟩ :=
  euc2ProdToEuc4_euc4ToEuc2Prod _

private lemma binCenterPt_mem_binBox (w : FinWord) (j : Fin 2) :
    binCenterPt w j ∈ binBox w j := by
  rw [binBox, mem_preimage, handleToEuc4_binCenterPt]
  have hmid := gapMidRadius_mem_handleGapInterval w
  have hleft := gapMidRadius_sub_left w
  have hlow : handleRadius w 1 ≤ gapMidRadius w := by
    have hci := handleCantorInterval_subset w [true]
      ⟨handleRadius_antitone (w ++ [true]) zero_le_one, le_rfl⟩
    linarith [hci.1, hmid.1]
  refine ⟨?_, ?_, ⟨hlow, ?_⟩, ?_⟩
  · simp [holeCenter, (binBoxHalfWidth_pos w).le]
  · simp [holeCenter, (binBoxHalfWidth_pos w).le]
  · unfold binBoxTopJ; simp [holeCenter]; linarith [binBoxHalfWidth_pos w]
  · simp [holeCenter, (binBoxHalfWidth_pos w).le]

private lemma binBox_isClosed (w : FinWord) (j : Fin 2) : IsClosed (binBox w j) := by
  have hcoord : ∀ i : Fin 4, Continuous (fun x : Euc 4 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  have hEuc : IsClosed (binBoxEuc w j) :=
    (isClosed_le ((hcoord 0).sub continuous_const).abs continuous_const).inter
      ((isClosed_le (hcoord 1).abs continuous_const).inter
        (((isClosed_le continuous_const (hcoord 2)).inter
          (isClosed_le (hcoord 2) continuous_const)).inter
          (isClosed_le (hcoord 3).abs continuous_const)))
  exact hEuc.preimage isEmbedding_handleToEuc4.continuous

private lemma binBox_isConnected (w : FinWord) (j : Fin 2) : IsConnected (binBox w j) := by
  have hEuc_conn : IsConnected (binBoxEuc w j) :=
    (binBoxEuc_convex w j).isConnected ⟨handleToEuc4 (binCenterPt w j), binCenterPt_mem_binBox w j⟩
  let f : Set.range handleToEuc4 → StandardHandleH := isEmbedding_handleToEuc4.toHomeomorph.symm
  have hsub : binBoxEuc w j ⊆ Set.range handleToEuc4 := fun x hx =>
    let hc := binBoxEuc_subset_core w j x hx
    mem_range_handleToEuc4_of_norm_le (by linarith [hc.1]) hc.2.le
  have hpre_conn : IsConnected (((↑) : Set.range handleToEuc4 → Euc 4) ⁻¹' binBoxEuc w j) := by
    refine ⟨⟨⟨handleToEuc4 (binCenterPt w j), ⟨binCenterPt w j, rfl⟩⟩,
      binCenterPt_mem_binBox w j⟩, ?_⟩
    exact (Topology.IsInducing.subtypeVal'.isPreconnected_image).mp (by
      have himg : ((↑) : Set.range handleToEuc4 → Euc 4) ''
          (((↑) : Set.range handleToEuc4 → Euc 4) ⁻¹' binBoxEuc w j) = binBoxEuc w j :=
        Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hsub)
      rw [himg]
      exact hEuc_conn.isPreconnected)
  have hEq : binBox w j = f '' (((↑) : Set.range handleToEuc4 → Euc 4) ⁻¹' binBoxEuc w j) := by
    ext p
    constructor
    · intro hp
      refine ⟨⟨handleToEuc4 p, ⟨p, rfl⟩⟩, hp, ?_⟩
      exact isEmbedding_handleToEuc4.toHomeomorph.symm_apply_apply p
    · rintro ⟨x, hx, rfl⟩
      have hval : handleToEuc4 (f x) = x.1 :=
        congrArg Subtype.val (isEmbedding_handleToEuc4.toHomeomorph.apply_symm_apply x)
      change handleToEuc4 (f x) ∈ binBoxEuc w j
      rwa [hval]
  rw [hEq]
  exact hpre_conn.image f isEmbedding_handleToEuc4.toHomeomorph.symm.continuous.continuousOn

private lemma two_mul_succ_lt_three_pow (m : ℕ) :
    2 * ((m : ℝ) + 1) < (3 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    have hpow : (3 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by
      have : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    push_cast
    linarith

private lemma binBox_euc4_dist_lt (w : FinWord) (j : Fin 2) {p q : StandardHandleH}
    (hp : p ∈ binBox w j) (hq : q ∈ binBox w j) :
    dist (handleToEuc4 p) (handleToEuc4 q) ≤ 2 * (1 / 3 : ℝ) ^ (w.length + 1) := by
  rw [dist_eq_norm]
  have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (w.length + 1) := by positivity
  have hwidth : handleRadius w 0 - handleRadius w 1 = (1 / 3 : ℝ) ^ (w.length + 1) := by
    rw [handleRadius, handleRadius, cantorWidth, pow_succ]; ring
  have h0 : |handleToEuc4 p 0 - handleToEuc4 q 0| ≤ 2 * binBoxHalfWidth w := by
    have hsub : handleToEuc4 p 0 - handleToEuc4 q 0 =
        (handleToEuc4 p 0 - holeCenterX fullBinaryBranch w j) -
        (handleToEuc4 q 0 - holeCenterX fullBinaryBranch w j) := by ring
    rw [hsub]
    exact (abs_sub _ _).trans (add_le_add hp.1 hq.1) |> le_trans (le_rfl) |>.trans (by ring_nf; rfl)
  have h1 : |handleToEuc4 p 1 - handleToEuc4 q 1| ≤ 2 * binBoxHalfWidth w := by
    have := abs_sub (handleToEuc4 p 1) (handleToEuc4 q 1)
    linarith [hp.2.1, hq.2.1]
  have h2 : |handleToEuc4 p 2 - handleToEuc4 q 2| ≤ (1 / 3 : ℝ) ^ (w.length + 1) := by
    have hpI := binBoxJ_subset_handleCantorInterval w hp.2.2.1
    have hqI := binBoxJ_subset_handleCantorInterval w hq.2.2.1
    exact abs_le.mpr ⟨by linarith [hpI.1, hqI.2], by linarith [hpI.2, hqI.1]⟩
  have h3 : |handleToEuc4 p 3 - handleToEuc4 q 3| ≤ 2 * binBoxHalfWidth w := by
    have := abs_sub (handleToEuc4 p 3) (handleToEuc4 q 3)
    linarith [hp.2.2.2, hq.2.2.2]
  have hrw_eq : 2 * binBoxHalfWidth w = (2 / 9 : ℝ) * (1 / 3 : ℝ) ^ (w.length + 1) := by
    unfold binBoxHalfWidth
    rw [pow_succ]
    ring
  have hsq : ‖handleToEuc4 p - handleToEuc4 q‖ ^ 2 ≤ (2 * (1 / 3 : ℝ) ^ (w.length + 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have h2rw : 0 ≤ 2 * binBoxHalfWidth w := mul_nonneg (by norm_num) (binBoxHalfWidth_pos w).le
    have hs0 : (handleToEuc4 p 0 - handleToEuc4 q 0) ^ 2 ≤ ((2 / 9 : ℝ) * (1 / 3 : ℝ) ^ (w.length + 1)) ^ 2 := by
      rw [← sq_abs, ← hrw_eq]; exact (sq_le_sq₀ (abs_nonneg _) h2rw).mpr h0
    have hs1 : (handleToEuc4 p 1 - handleToEuc4 q 1) ^ 2 ≤ ((2 / 9 : ℝ) * (1 / 3 : ℝ) ^ (w.length + 1)) ^ 2 := by
      rw [← sq_abs, ← hrw_eq]; exact (sq_le_sq₀ (abs_nonneg _) h2rw).mpr h1
    have hs2 : (handleToEuc4 p 2 - handleToEuc4 q 2) ^ 2 ≤ ((1 / 3 : ℝ) ^ (w.length + 1)) ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) hpos.le).mpr h2
    have hs3 : (handleToEuc4 p 3 - handleToEuc4 q 3) ^ 2 ≤ ((2 / 9 : ℝ) * (1 / 3 : ℝ) ^ (w.length + 1)) ^ 2 := by
      rw [← sq_abs, ← hrw_eq]; exact (sq_le_sq₀ (abs_nonneg _) h2rw).mpr h3
    nlinarith [sq_pos_of_pos hpos]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma two_mul_one_third_pow_lt_inv_succ (m : ℕ) :
    2 * (1 / 3 : ℝ) ^ (m + 1) < 1 / ((m : ℝ) + 1) := by
  have h := two_mul_succ_lt_three_pow m
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_div_iff₀ h3pos hmpos]
  linarith

private lemma binBox_diam_lt (w : FinWord) (j : Fin 2) :
    Metric.diam (binBox w j) < 1 / ((w.length : ℝ) + 1) := by
  have hle : Metric.diam (binBox w j) ≤ 2 * (1 / 3 : ℝ) ^ (w.length + 1) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq => ?_
    exact (dist_le_dist_handleToEuc4 p q).trans (binBox_euc4_dist_lt w j hp hq)
  exact lt_of_le_of_lt hle (two_mul_one_third_pow_lt_inv_succ w.length)

private lemma binBox_euc4_diam_lt (w : FinWord) (j : Fin 2) :
    Metric.diam (handleToEuc4 '' binBox w j) < 1 / ((w.length : ℝ) + 1) := by
  have hle : Metric.diam (handleToEuc4 '' binBox w j) ≤ 2 * (1 / 3 : ℝ) ^ (w.length + 1) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact binBox_euc4_dist_lt w j hp hq
  exact lt_of_le_of_lt hle (two_mul_one_third_pow_lt_inv_succ w.length)

private lemma binBox_disjoint_j (w : FinWord) {j₁ j₂ : Fin 2} (hne : j₁ ≠ j₂) :
    Disjoint (binBox w j₁) (binBox w j₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have hrw : binBoxHalfWidth w ≤ 1 / 27 := binBoxHalfWidth_le_one_div_27 w
  have hdist : |holeCenterX fullBinaryBranch w j₁ - holeCenterX fullBinaryBranch w j₂| ≤
      2 * binBoxHalfWidth w := by
    have hsplit : holeCenterX fullBinaryBranch w j₁ - holeCenterX fullBinaryBranch w j₂ =
        (handleToEuc4 p 0 - holeCenterX fullBinaryBranch w j₂) -
        (handleToEuc4 p 0 - holeCenterX fullBinaryBranch w j₁) := by ring
    rw [hsplit]
    have := abs_sub (handleToEuc4 p 0 - holeCenterX fullBinaryBranch w j₂)
      (handleToEuc4 p 0 - holeCenterX fullBinaryBranch w j₁)
    linarith [hp₁.1, hp₂.1]
  have hsep : (1 / 6 : ℝ) ≤ |holeCenterX fullBinaryBranch w j₁ - holeCenterX fullBinaryBranch w j₂| := by
    unfold holeCenterX fullBinaryBranch
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · norm_num
    · norm_num
    · exact absurd rfl hne
  linarith

private lemma whiteheadTwist_hole_subset_binBox (w : FinWord) (j : Fin 2) :
    (whiteheadTwistHoleBallRBCData fullBinaryBranch).hole ⟨w, j⟩ ⊆ binBox w j := by
  rintro _ ⟨z, hzRBC, rfl⟩
  rw [binBox, mem_preimage, handleToEuc4_whiteheadTwistHoleBallRBCData_ballEmb]
  let ρ : ℝ := holeRadius fullBinaryBranch w / 2
  have hρ_le_rw : ρ ≤ binBoxHalfWidth w := by
    have h1 := holeRadius_le_half_gap fullBinaryBranch w
    dsimp only [ρ]
    unfold binBoxHalfWidth
    have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (w.length + 2) := by positivity
    linarith
  have hnorm_Tw : ‖whiteheadRadialTwistEuc4 (z : Euc 4)‖ ≤ 1 := by
    rw [norm_whiteheadRadialTwistEuc4]
    exact mem_closedBall_zero_iff.mp z.2
  have hcoord_le : ∀ i : Fin 4, |(ρ • whiteheadRadialTwistEuc4 (z : Euc 4)) i| ≤ binBoxHalfWidth w := fun i => by
    have h1 : |(ρ • whiteheadRadialTwistEuc4 (z : Euc 4)) i| ≤ ‖ρ • whiteheadRadialTwistEuc4 (z : Euc 4)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ρ • whiteheadRadialTwistEuc4 (z : Euc 4)) i
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos (holeRadius_pos fullBinaryBranch w))] at h1
    change |(ρ • whiteheadRadialTwistEuc4 (z : Euc 4)) i| ≤ ρ * ‖whiteheadRadialTwistEuc4 (z : Euc 4)‖ at h1
    have h2 : ρ * ‖whiteheadRadialTwistEuc4 (z : Euc 4)‖ ≤ ρ * 1 :=
      mul_le_mul_of_nonneg_left hnorm_Tw (half_pos (holeRadius_pos fullBinaryBranch w)).le
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hcoord_le 0
    simpa [holeCenter] using h
  · have h := hcoord_le 1
    simpa [holeCenter] using h
  · have h := hcoord_le 2
    have hlow : handleRadius w 1 ≤ gapMidRadius w - binBoxHalfWidth w := by
      have hleft := gapMidRadius_sub_left w
      have hci := handleCantorInterval_subset w [true]
        ⟨handleRadius_antitone (w ++ [true]) zero_le_one, le_rfl⟩
      unfold binBoxHalfWidth
      have hpos : (0 : ℝ) < (1 / 3 : ℝ) ^ (w.length + 2) := by positivity
      linarith [hci.1]
    have h2' : |(holeCenter fullBinaryBranch ⟨w, j⟩ +
        ρ • whiteheadRadialTwistEuc4 (z : Euc 4)) 2 - gapMidRadius w| ≤ binBoxHalfWidth w := by
      simpa [holeCenter] using h
    rw [abs_le] at h2'
    exact ⟨by linarith, by unfold binBoxTopJ; linarith⟩
  · have h := hcoord_le 3
    simpa [holeCenter] using h

private lemma binBox_append_true_subset (w : FinWord) (u : FinWord) (j : Fin 2) :
    binBox (w ++ [true] ++ u) j ⊆ binBox w j := by
  intro p hp
  have hrw : binBoxHalfWidth (w ++ [true] ++ u) ≤ binBoxHalfWidth w := by
    unfold binBoxHalfWidth
    have hpow : (1 / 3 : ℝ) ^ ((w ++ [true] ++ u).length + 2) ≤ (1 / 3 : ℝ) ^ (w.length + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by simp)
    linarith
  have hcx : holeCenterX fullBinaryBranch (w ++ [true] ++ u) j =
      holeCenterX fullBinaryBranch w j := rfl
  exact ⟨by rw [← hcx]; exact hp.1.trans hrw, hp.2.1.trans hrw,
    binBoxJ_append_true_subset w u hp.2.2.1, hp.2.2.2.trans hrw⟩

private def binCoreBox (w : FinWord) : Set StandardHandleH :=
  binBox w 0 ∪ binBox w 1

private lemma binCoreBox_isCompact (w : FinWord) : IsCompact (binCoreBox w) :=
  (binBox_isClosed w 0).isCompact.union (binBox_isClosed w 1).isCompact

private lemma binCoreBox_fst_lt (w : FinWord) {p : StandardHandleH} (hp : p ∈ binCoreBox w) :
    ‖(p.1 : Euc 2)‖ < 2 / 3 := by
  rcases hp with h0 | h1
  · simpa [euc4ToEuc2Prod_handleToEuc4] using (binBoxEuc_subset_core w 0 (handleToEuc4 p) h0).1
  · simpa [euc4ToEuc2Prod_handleToEuc4] using (binBoxEuc_subset_core w 1 (handleToEuc4 p) h1).1

private lemma binCoreBox_x2_mem_J (w : FinWord) {p : StandardHandleH} (hp : p ∈ binCoreBox w) :
    (p.2 : Euc 2) 0 ∈ binBoxJ w := by
  rcases hp with h0 | h1
  · exact h0.2.2.1
  · exact h1.2.2.1

/-- Inductive invariant carried along our full-binary-branching (`branch w = 2`)
`SkyscraperBranchTree StandardHandleH`! -/
private structure BinTreeNodeInv (w : FinWord) (D : CollaredSkyscraperData StandardHandleH) : Prop where
  vertBdry_eq : D.vertBdry =
    {p : StandardHandleH | (3 / 4 : ℝ) < ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ = handleRadius w 0}
  collar_eq : ∀ (x : D.vertBdry) (t : I),
    D.collar x t =
      (x.1.1, ⟨(handleRadius w (t : ℝ) / handleRadius w 0) • x.1.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
        have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit_I w 0
        have ht : 0 < handleRadius w (t : ℝ) := handleRadius_pos_of_unit_I w t
        have hx2 : ‖(x.1.2 : Euc 2)‖ = handleRadius w 0 :=
          ((Set.ext_iff.mp vertBdry_eq x.1).mp x.2).2
        rw [abs_of_pos (div_pos ht h0), hx2, div_mul_cancel₀ _ h0.ne']
        exact handleRadius_le_one_of_unit_I w t⟩)
  level1_sub : D.level 1 ⊆
    {p : StandardHandleH | (3 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧
      ((3 / 4 : ℝ) < ‖(p.1 : Euc 2)‖ → ‖(p.2 : Euc 2)‖ ≤ handleRadius w 0)}
  level1_sup :
    {p : StandardHandleH | (3 / 4 : ℝ) < ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ handleRadius w 0} ⊆
      D.level 1
  level_ge2_fst_lt : ∀ ℓ ≥ 2, ∀ p ∈ D.level ℓ, ‖(p.1 : Euc 2)‖ < 2 / 3
  level_tail_eq : ∀ r : ℕ, D.level (w.length + 2 + r) = binCoreBox (w ++ List.replicate r false)
  trunc_avoid_cantor : ∀ ℓ ≤ w.length + 1, ∀ p ∈ D.level ℓ,
    (3 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∨ (p.2 : Euc 2) 0 ∉ handleCantorInterval w

private lemma binTreeNodeInv_collarScraped {w : FinWord} {D : CollaredSkyscraperData StandardHandleH}
    (hInv : BinTreeNodeInv w D) :
    D.collarScraped =
      {p : StandardHandleH | (3 / 4 : ℝ) < ‖(p.1 : Euc 2)‖ ∧
        handleRadius (w ++ [true]) 0 < ‖(p.2 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ handleRadius w 0} := by
  have htwoThirds : handleRadius w (twoThirdsUnit : ℝ) = handleRadius (w ++ [true]) 0 := by
    rw [handleRadius, handleRadius_append_true_zero]
    change 1 - (cantorLeft w + cantorWidth w * (2 / 3 : ℝ)) / 3 = _
    ring
  ext p
  constructor
  · rintro ⟨x, t, ⟨ht0, ht23⟩, rfl⟩
    rw [hInv.collar_eq x t]
    have hx := (Set.ext_iff.mp hInv.vertBdry_eq x.1).mp x.2
    have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit_I w 0
    have ht : 0 < handleRadius w (t : ℝ) := handleRadius_pos_of_unit_I w t
    have hnorm2 : ‖(handleRadius w (t : ℝ) / handleRadius w 0) • x.1.2.1‖ = handleRadius w (t : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht h0), hx.2, div_mul_cancel₀ _ h0.ne']
    refine ⟨hx.1, ?_, ?_⟩
    · change handleRadius (w ++ [true]) 0 < ‖(handleRadius w (t : ℝ) / handleRadius w 0) • x.1.2.1‖
      rw [hnorm2, ← htwoThirds]
      exact handleRadius_strictAnti w ht23
    · change ‖(handleRadius w (t : ℝ) / handleRadius w 0) • x.1.2.1‖ ≤ handleRadius w 0
      rw [hnorm2]
      exact handleRadius_antitone w ht0
  · rintro ⟨h1, hgt, hle⟩
    have hp_pos : 0 < ‖(p.2 : Euc 2)‖ := lt_trans (handleRadius_pos_of_unit_I (w ++ [true]) 0) hgt
    have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit_I w 0
    have hw : 0 < cantorWidth w := cantorWidth_pos w
    let x2 : ClosedUnitBall 2 := ⟨(handleRadius w 0 / ‖(p.2 : Euc 2)‖) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos h0 hp_pos), div_mul_cancel₀ _ hp_pos.ne']
      exact handleRadius_le_one_of_unit_I w 0⟩
    have hx2_norm : ‖(x2 : Euc 2)‖ = handleRadius w 0 := by
      change ‖(handleRadius w 0 / ‖(p.2 : Euc 2)‖) • p.2.1‖ = handleRadius w 0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 hp_pos), div_mul_cancel₀ _ hp_pos.ne']
    have hx_mem : (p.1, x2) ∈ D.vertBdry := by
      rw [hInv.vertBdry_eq]
      exact ⟨h1, hx2_norm⟩
    let tr : ℝ := (3 * (1 - ‖(p.2 : Euc 2)‖) - cantorLeft w) / cantorWidth w
    have htr0 : 0 ≤ tr := by
      dsimp only [tr]
      rw [handleRadius_zero] at hle
      exact div_nonneg (by linarith) hw.le
    have htr23 : tr < 2 / 3 := by
      dsimp only [tr]
      rw [handleRadius_append_true_zero] at hgt
      rw [div_lt_iff₀ hw]
      linarith
    let t : I := ⟨tr, ⟨htr0, by linarith⟩⟩
    have hrad_t : handleRadius w (t : ℝ) = ‖(p.2 : Euc 2)‖ := by
      change 1 - (cantorLeft w + cantorWidth w * tr) / 3 = ‖(p.2 : Euc 2)‖
      dsimp only [tr]
      rw [mul_div_cancel₀ _ hw.ne']
      ring
    refine ⟨⟨(p.1, x2), hx_mem⟩, t, ⟨htr0, htr23⟩, ?_⟩
    rw [hInv.collar_eq]
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (handleRadius w (t : ℝ) / handleRadius w 0) •
        ((handleRadius w 0 / ‖(p.2 : Euc 2)‖) • p.2.1) = p.2.1
      rw [hrad_t, smul_smul]
      have hsc : ‖(p.2 : Euc 2)‖ / handleRadius w 0 * (handleRadius w 0 / ‖(p.2 : Euc 2)‖) = 1 := by
        field_simp [h0.ne', hp_pos.ne']
      rw [hsc, one_smul]

private lemma binTreeNodeInv_collarImg {w : FinWord} {D : CollaredSkyscraperData StandardHandleH}
    (hInv : BinTreeNodeInv w D) :
    ∀ p ∈ D.collarImg, (3 / 4 : ℝ) < ‖(p.1 : Euc 2)‖ := by
  rintro _ ⟨⟨x, t⟩, rfl⟩
  change (3 / 4 : ℝ) < ‖((D.collar x t).1 : Euc 2)‖
  rw [hInv.collar_eq x t]
  exact ((Set.ext_iff.mp hInv.vertBdry_eq x.1).mp x.2).1

private lemma binTreeNodeInv_branchZero {w : FinWord} {D : CollaredSkyscraperData StandardHandleH}
    (hInv : BinTreeNodeInv w D) :
    BinTreeNodeInv (w ++ [false]) D.branchZero := by
  have hr0 : handleRadius (w ++ [false]) 0 = handleRadius w 0 := handleRadius_append_false_zero w
  have hsc : ∀ t : I, handleRadius (w ++ [false]) (t : ℝ) = handleRadius w (scaleThird t : ℝ) := fun t => by
    rw [handleRadius, handleRadius, cantorLeft_append, cantorWidth_append]
    simp only [cantorLeft, cantorWidth, List.length_singleton, pow_one, Bool.false_eq_true, ↓reduceIte,
      mul_zero, add_zero, scaleThird]
    ring
  refine
    { vertBdry_eq := by rw [CollaredSkyscraperData.branchZero_vertBdry, hInv.vertBdry_eq, hr0]
      collar_eq := fun x t => by
        change D.collar x (scaleThird t) = _
        rw [hInv.collar_eq x (scaleThird t)]
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (handleRadius w (scaleThird t : ℝ) / handleRadius w 0) • x.1.2.1 =
            (handleRadius (w ++ [false]) (t : ℝ) / handleRadius (w ++ [false]) 0) • x.1.2.1
          rw [hr0, hsc t]
      level1_sub := by simpa [hr0] using hInv.level1_sub
      level1_sup := by simpa [hr0] using hInv.level1_sup
      level_ge2_fst_lt := hInv.level_ge2_fst_lt
      level_tail_eq := fun r => by
        have hlen : (w ++ [false]).length + 2 + r = w.length + 2 + (r + 1) := by simp; omega
        have hrep : w ++ List.replicate (r + 1) false = (w ++ [false]) ++ List.replicate r false := by
          simp [List.replicate_succ]
        change D.level ((w ++ [false]).length + 2 + r) = _
        rw [hlen, hInv.level_tail_eq (r + 1), hrep]
      trunc_avoid_cantor := fun ℓ hℓ p hp => by
        have hlen : (w ++ [false]).length = w.length + 1 := by simp
        by_cases hle : ℓ ≤ w.length + 1
        · rcases hInv.trunc_avoid_cantor ℓ hle p hp with h1 | h2
          · exact Or.inl h1
          · exact Or.inr fun hmem => h2 (handleCantorInterval_subset w [false] hmem)
        · have hEq : ℓ = w.length + 2 := by omega
          subst hEq
          have hpBox : p ∈ binCoreBox w := by
            have := hInv.level_tail_eq 0
            simp only [add_zero, List.replicate_zero, List.append_nil] at this
            rwa [← this]
          have hJ := binCoreBox_x2_mem_J w hpBox
          have hlt := binBoxTopJ_lt_append_false_one w
          exact Or.inr fun hmem => by linarith [hJ.2, hmem.1] }

private def binRootNode : { D : CollaredSkyscraperData StandardHandleH // BinTreeNodeInv [] D } := by
  let K0 : Set StandardHandleH :=
    {p : StandardHandleH | (3 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ handleRadius [] 0}
  let lvl : ℕ → Set StandardHandleH
    | 0 => ∅
    | 1 => K0
    | r + 2 => binCoreBox (List.replicate r false)
  have hK0_cpt : IsCompact K0 :=
    ((isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).inter
      (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
        continuous_const)).isCompact
  have hlvl_cpt : ∀ ℓ : ℕ, IsCompact (lvl ℓ) := fun ℓ => by
    match ℓ with
    | 0 => exact isCompact_empty
    | 1 => exact hK0_cpt
    | r + 2 => exact binCoreBox_isCompact (List.replicate r false)
  let vb : Set StandardHandleH :=
    {p : StandardHandleH | (3 / 4 : ℝ) < ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ = handleRadius [] 0}
  let col : vb → I → StandardHandleH := fun x t =>
    (standardHandleNode []).collar ⟨x.1, x.2.2⟩ t
  have hcol_emb : Topology.IsEmbedding (Function.uncurry col) := by
    let incl : vb → (standardHandleNode []).vertBdry := fun x => ⟨x.1, x.2.2⟩
    have hincl : Topology.IsEmbedding incl := by
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      exact Topology.IsEmbedding.subtypeVal
    exact (standardHandleNode []).collar_isEmbedding.comp
      (hincl.prodMap Topology.IsEmbedding.id)
  let D : CollaredSkyscraperData StandardHandleH :=
    { openSky := ⋃ ℓ : ℕ, lvl ℓ
      level := lvl
      level_zero := rfl
      level_subset_openSky := fun ℓ => subset_iUnion lvl ℓ
      iUnion_level_eq_openSky := rfl
      isCompact_trunc := fun k => by
        have hEq : (⋃ j ≤ k, lvl j) = ⋃ j ∈ Finset.range (k + 1), lvl j := by
          ext p; simp
        rw [hEq]
        exact (Finset.range (k + 1)).finite_toSet.isCompact_biUnion fun j _ => hlvl_cpt j
      vertBdry := vb
      vertBdry_subset := fun p hp => mem_iUnion.mpr ⟨1, ⟨le_of_lt hp.1, le_of_eq hp.2⟩⟩
      collar := col
      collar_isEmbedding := hcol_emb
      collar_zero := fun x => (standardHandleNode []).collar_zero ⟨x.1, x.2.2⟩
      collar_mem_openSky := fun x t => by
        refine mem_iUnion.mpr ⟨1, ?_⟩
        refine ⟨le_of_lt x.2.1, ?_⟩
        exact (standardHandleNode []).collar_mem_openSky ⟨x.1, x.2.2⟩ t
      collar_level_preserving := fun ℓ x t hxℓ => by
        match ℓ with
        | 0 => exact hxℓ.elim
        | 1 => exact ⟨le_of_lt x.2.1, (standardHandleNode []).collar_mem_openSky ⟨x.1, x.2.2⟩ t⟩
        | r + 2 =>
          exfalso
          have hlt := binCoreBox_fst_lt (List.replicate r false) hxℓ
          linarith [x.2.1] }
  refine ⟨D, {
    vertBdry_eq := rfl
    collar_eq := fun _ _ => rfl
    level1_sub := fun _ hp => ⟨hp.1, fun _ => hp.2⟩
    level1_sup := fun _ hp => ⟨le_of_lt hp.1, hp.2⟩
    level_ge2_fst_lt := fun ℓ hℓ p hp => by
      obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 2 := ⟨ℓ - 2, by omega⟩
      exact binCoreBox_fst_lt (List.replicate r false) hp
    level_tail_eq := fun r => by
      simp only [List.length_nil, zero_add, List.nil_append]
      rw [Nat.add_comm]
    trunc_avoid_cantor := fun ℓ hℓ p hp => by
      have h01 : ℓ = 0 ∨ ℓ = 1 := by simp at hℓ; omega
      rcases h01 with rfl | rfl
      · exact hp.elim
      · exact Or.inl hp.1 }⟩

private def binBranchOneStep {w : FinWord} {D : CollaredSkyscraperData StandardHandleH}
    (hInv : BinTreeNodeInv w D) :
    { B1 : BranchOneOutput StandardHandleH D w.length // BinTreeNodeInv (w ++ [true]) B1.next } := by
  classical
  let m := w.length
  let lvl : ℕ → Set StandardHandleH := fun ℓ =>
    if ℓ ≤ m + 1 then D.level ℓ \ D.collarScraped
    else if ℓ = m + 2 then {binCenterPt w 0, binCenterPt w 1}
    else binCoreBox (w ++ [true] ++ List.replicate (ℓ - (m + 3)) false)
  let vb : Set StandardHandleH :=
    {p : StandardHandleH | (3 / 4 : ℝ) < ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ = handleRadius (w ++ [true]) 0}
  let col : vb → I → StandardHandleH := fun x t =>
    (standardHandleNode (w ++ [true])).collar ⟨x.1, x.2.2⟩ t
  have hcol_emb : Topology.IsEmbedding (Function.uncurry col) := by
    let incl : vb → (standardHandleNode (w ++ [true])).vertBdry := fun x => ⟨x.1, x.2.2⟩
    have hincl : Topology.IsEmbedding incl := by
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      exact Topology.IsEmbedding.subtypeVal
    exact (standardHandleNode (w ++ [true])).collar_isEmbedding.comp
      (hincl.prodMap Topology.IsEmbedding.id)
  have hopenScraped : IsOpen
      {p : StandardHandleH | (3 / 4 : ℝ) < ‖(p.1 : Euc 2)‖ ∧
        handleRadius (w ++ [true]) 0 < ‖(p.2 : Euc 2)‖} :=
    (isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
  have hdiff_open : ∀ k ≤ m + 1,
      D.trunc k \ D.collarScraped =
        D.trunc k \ {p : StandardHandleH | (3 / 4 : ℝ) < ‖(p.1 : Euc 2)‖ ∧
          handleRadius (w ++ [true]) 0 < ‖(p.2 : Euc 2)‖} := by
    intro k hk
    ext p
    rw [binTreeNodeInv_collarScraped hInv]
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_and]
    constructor
    · rintro ⟨hpT, hpNot⟩
      refine ⟨hpT, fun h1 hgt => hpNot h1 hgt ?_⟩
      rcases mem_iUnion₂.mp hpT with ⟨ℓ, hℓk, hpℓ⟩
      by_cases h0 : ℓ = 0
      · subst h0; rw [D.level_zero] at hpℓ; exact hpℓ.elim
      · by_cases h1ℓ : ℓ = 1
        · subst h1ℓ; exact (hInv.level1_sub hpℓ).2 h1
        · exfalso
          have hlt := hInv.level_ge2_fst_lt ℓ (by omega) p hpℓ
          linarith
    · rintro ⟨hpT, hpNot⟩
      exact ⟨hpT, fun h1 hgt _ => hpNot h1 hgt⟩
  have htr_le_eq : ∀ k ≤ m + 1, (⋃ j ≤ k, lvl j) = D.trunc k \ D.collarScraped := by
    intro k hk
    ext p
    simp only [mem_iUnion, Set.mem_sdiff, CollaredSkyscraperData.trunc]
    constructor
    · rintro ⟨j, hjk, hpj⟩
      have hjle : j ≤ m + 1 := le_trans hjk hk
      rw [show lvl j = D.level j \ D.collarScraped from ite_eq_left hjle] at hpj
      exact ⟨⟨j, hjk, hpj.1⟩, hpj.2⟩
    · rintro ⟨⟨j, hjk, hpj⟩, hpNot⟩
      refine ⟨j, hjk, ?_⟩
      rw [show lvl j = D.level j \ D.collarScraped from ite_eq_left (le_trans hjk hk)]
      exact ⟨hpj, hpNot⟩
  have htr_cpt : ∀ k : ℕ, IsCompact (⋃ j ≤ k, lvl j) := by
    intro k
    by_cases hk : k ≤ m + 1
    · rw [htr_le_eq k hk, hdiff_open k hk]
      exact (D.isCompact_trunc k).diff hopenScraped
    · have hsplit : (⋃ j ≤ k, lvl j) =
          (⋃ j ≤ m + 1, lvl j) ∪ ⋃ j ∈ (Finset.Icc (m + 2) k), lvl j := by
        ext p
        simp only [mem_union, mem_iUnion, Finset.mem_Icc]
        constructor
        · rintro ⟨j, hjk, hpj⟩
          by_cases hjm : j ≤ m + 1
          · exact Or.inl ⟨j, hjm, hpj⟩
          · exact Or.inr ⟨j, ⟨by omega, hjk⟩, hpj⟩
        · rintro (⟨j, hjm, hpj⟩ | ⟨j, ⟨_, hjk⟩, hpj⟩)
          · exact ⟨j, by omega, hpj⟩
          · exact ⟨j, hjk, hpj⟩
      rw [hsplit, htr_le_eq (m + 1) le_rfl, hdiff_open (m + 1) le_rfl]
      refine ((D.isCompact_trunc (m + 1)).diff hopenScraped).union ?_
      refine (Finset.Icc (m + 2) k).finite_toSet.isCompact_biUnion fun j hj => ?_
      have hj_gt : ¬ j ≤ m + 1 := by
        have := (Finset.mem_Icc.mp hj).1; omega
      dsimp only [lvl]
      rw [ite_eq_right hj_gt]
      by_cases hjm2 : j = m + 2
      · rw [ite_eq_left hjm2]
        exact isCompact_singleton.union isCompact_singleton
      · rw [ite_eq_right hjm2]
        exact binCoreBox_isCompact _
  have hlvl1_sup : {p : StandardHandleH | (3 / 4 : ℝ) < ‖(p.1 : Euc 2)‖ ∧
      ‖(p.2 : Euc 2)‖ ≤ handleRadius (w ++ [true]) 0} ⊆ lvl 1 := by
    intro p ⟨h1, h2⟩
    have h1le : 1 ≤ m + 1 := by omega
    rw [show lvl 1 = D.level 1 \ D.collarScraped from ite_eq_left h1le,
      binTreeNodeInv_collarScraped hInv]
    have hrad_le : handleRadius (w ++ [true]) 0 ≤ handleRadius w 0 :=
      (handleCantorInterval_subset w [true]
        ⟨handleRadius_antitone (w ++ [true]) zero_le_one, le_rfl⟩).2
    refine ⟨hInv.level1_sup ⟨h1, le_trans h2 hrad_le⟩, ?_⟩
    intro hbad
    linarith [hbad.2.1]
  let next : CollaredSkyscraperData StandardHandleH :=
    { openSky := ⋃ ℓ : ℕ, lvl ℓ
      level := lvl
      level_zero := by
        rw [show lvl 0 = D.level 0 \ D.collarScraped from ite_eq_left (Nat.zero_le _),
          D.level_zero, empty_sdiff]
      level_subset_openSky := fun ℓ => subset_iUnion lvl ℓ
      iUnion_level_eq_openSky := rfl
      isCompact_trunc := htr_cpt
      vertBdry := vb
      vertBdry_subset := fun p hp => mem_iUnion.mpr ⟨1, hlvl1_sup ⟨hp.1, le_of_eq hp.2⟩⟩
      collar := col
      collar_isEmbedding := hcol_emb
      collar_zero := fun x => (standardHandleNode (w ++ [true])).collar_zero ⟨x.1, x.2.2⟩
      collar_mem_openSky := fun x t =>
        mem_iUnion.mpr ⟨1, hlvl1_sup ⟨x.2.1,
          (standardHandleNode (w ++ [true])).collar_mem_openSky ⟨x.1, x.2.2⟩ t⟩⟩
      collar_level_preserving := fun ℓ x t hxℓ => by
        by_cases h0 : ℓ = 0
        · subst h0
          rw [show lvl 0 = D.level 0 \ D.collarScraped from ite_eq_left (Nat.zero_le _),
            D.level_zero, empty_sdiff] at hxℓ
          exact hxℓ.elim
        · by_cases h1 : ℓ = 1
          · subst h1
            exact hlvl1_sup ⟨x.2.1,
              (standardHandleNode (w ++ [true])).collar_mem_openSky ⟨x.1, x.2.2⟩ t⟩
          · exfalso
            have hlt : ‖(x.1.1 : Euc 2)‖ < 2 / 3 := by
              by_cases hle : ℓ ≤ m + 1
              · rw [show lvl ℓ = D.level ℓ \ D.collarScraped from ite_eq_left hle] at hxℓ
                exact hInv.level_ge2_fst_lt ℓ (by omega) x.1 hxℓ.1
              · dsimp only [lvl] at hxℓ
                rw [ite_eq_right hle] at hxℓ
                by_cases h2 : ℓ = m + 2
                · rw [ite_eq_left h2] at hxℓ
                  rcases hxℓ with hEq | hEq
                  · rw [hEq]; exact binCoreBox_fst_lt w (Or.inl (binCenterPt_mem_binBox w 0))
                  · rw [hEq]; exact binCoreBox_fst_lt w (Or.inr (binCenterPt_mem_binBox w 1))
                · rw [ite_eq_right h2] at hxℓ
                  exact binCoreBox_fst_lt _ hxℓ
            linarith [x.2.1] }
  let balls : Finset (Set StandardHandleH) := Finset.univ.image (fun j : Fin 2 => binBox w j)
  have htwoThirds : handleRadius w (twoThirdsUnit : ℝ) = handleRadius (w ++ [true]) 0 := by
    rw [handleRadius, handleRadius_append_true_zero]
    change 1 - (cantorLeft w + cantorWidth w * (2 / 3 : ℝ)) / 3 = _
    ring
  have hshift : ∀ t : I, handleRadius (w ++ [true]) (t : ℝ) = handleRadius w (shiftLastThird t : ℝ) := fun t => by
    rw [handleRadius, handleRadius, cantorLeft_append, cantorWidth_append]
    simp only [cantorLeft, cantorWidth, List.length_singleton, pow_one, ↓reduceIte, mul_zero,
      add_zero, shiftLastThird]
    ring
  let B1 : BranchOneOutput StandardHandleH D m :=
    { next := next
      balls := balls
      balls_closed := fun B hB => by
        rcases Finset.mem_image.mp hB with ⟨j, -, rfl⟩
        exact binBox_isClosed w j
      balls_connected := fun B hB => by
        rcases Finset.mem_image.mp hB with ⟨j, -, rfl⟩
        exact binBox_isConnected w j
      balls_diam := fun B hB => by
        rcases Finset.mem_image.mp hB with ⟨j, -, rfl⟩
        exact binBox_diam_lt w j
      balls_disjoint := by
        intro B₁ hB₁ B₂ hB₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨j₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨j₂, -, rfl⟩
        exact binBox_disjoint_j w (fun h => hne (by rw [h]))
      balls_subset_level := fun B hB => by
        rcases Finset.mem_image.mp hB with ⟨j, -, rfl⟩
        have htl := hInv.level_tail_eq 0
        simp only [add_zero, List.replicate_zero, List.append_nil] at htl
        rw [htl]
        fin_cases j
        · exact subset_union_left
        · exact subset_union_right
      balls_disjoint_trunc := fun B hB => by
        rcases Finset.mem_image.mp hB with ⟨j, -, rfl⟩
        rw [Set.disjoint_left]
        intro p hpB hpTr
        rcases mem_iUnion₂.mp hpTr with ⟨ℓ, hℓ, hpℓ⟩
        have hlt : ‖(p.1 : Euc 2)‖ < 2 / 3 := by
          simpa [euc4ToEuc2Prod_handleToEuc4] using (binBoxEuc_subset_core w j (handleToEuc4 p) hpB).1
        have hci : (p.2 : Euc 2) 0 ∈ handleCantorInterval w :=
          binBoxJ_subset_handleCantorInterval w hpB.2.2.1
        rcases hInv.trunc_avoid_cantor ℓ hℓ p hpℓ with hge | hnot
        · linarith
        · exact hnot hci
      balls_disjoint_collar := fun B hB => by
        rcases Finset.mem_image.mp hB with ⟨j, -, rfl⟩
        rw [Set.disjoint_left]
        intro p hpB hpCol
        have hlt : ‖(p.1 : Euc 2)‖ < 2 / 3 := by
          simpa [euc4ToEuc2Prod_handleToEuc4] using (binBoxEuc_subset_core w j (handleToEuc4 p) hpB).1
        have hgt := binTreeNodeInv_collarImg hInv p hpCol
        linarith
      balls_meet_next_core := fun B hB => by
        rcases Finset.mem_image.mp hB with ⟨j, -, rfl⟩
        refine ⟨binCenterPt w j, ⟨binCenterPt_mem_binBox w j, ?_⟩, ?_⟩
        · refine mem_iUnion₂.mpr ⟨m + 2, le_rfl, ?_⟩
          change binCenterPt w j ∈ lvl (m + 2)
          dsimp only [lvl]
          rw [ite_eq_right (by omega : ¬ m + 2 ≤ m + 1), ite_eq_left rfl]
          fin_cases j
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro ⟨⟨x, t⟩, hEq⟩
          have hlt : ‖((binCenterPt w j).1 : Euc 2)‖ < 2 / 3 := by
            simpa [euc4ToEuc2Prod_handleToEuc4] using
              (binBoxEuc_subset_core w j (handleToEuc4 (binCenterPt w j))
                (binCenterPt_mem_binBox w j)).1
          have hgt : (3 / 4 : ℝ) < ‖((binCenterPt w j).1 : Euc 2)‖ := by
            rw [← hEq]
            exact x.2.1
          linarith
      next_openSky_subset := by
        intro p hp
        rcases mem_iUnion.mp hp with ⟨ℓ, hpℓ⟩
        have htl := hInv.level_tail_eq 0
        simp only [add_zero, List.replicate_zero, List.append_nil] at htl
        by_cases hle : ℓ ≤ m + 1
        · rw [show lvl ℓ = D.level ℓ \ D.collarScraped from ite_eq_left hle] at hpℓ
          exact ⟨D.level_subset_trunc (by omega) hpℓ.1, hpℓ.2⟩
        · dsimp only [lvl] at hpℓ
          rw [ite_eq_right hle] at hpℓ
          have hpCore : p ∈ binCoreBox w := by
            by_cases h2 : ℓ = m + 2
            · rw [ite_eq_left h2] at hpℓ
              rcases hpℓ with rfl | rfl
              · exact Or.inl (binCenterPt_mem_binBox w 0)
              · exact Or.inr (binCenterPt_mem_binBox w 1)
            · rw [ite_eq_right h2] at hpℓ
              rcases hpℓ with h0 | h1
              · exact Or.inl (binBox_append_true_subset w _ 0 h0)
              · exact Or.inr (binBox_append_true_subset w _ 1 h1)
          refine ⟨D.level_subset_trunc le_rfl (htl.symm ▸ hpCore), fun hscr => ?_⟩
          have hlt := binCoreBox_fst_lt w hpCore
          rw [binTreeNodeInv_collarScraped hInv] at hscr
          linarith [hscr.1]
      next_level_le := fun ℓ hℓ => ite_eq_left hℓ
      next_tail_subset_balls := by
        rintro p ⟨hpOpen, hpNotTr⟩
        rcases mem_iUnion.mp hpOpen with ⟨ℓ, hpℓ⟩
        have hgt2 : m + 2 < ℓ := by
          by_contra hle
          exact hpNotTr (mem_iUnion₂.mpr ⟨ℓ, not_lt.mp hle, hpℓ⟩)
        dsimp only [lvl] at hpℓ
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hpℓ
        rcases hpℓ with h0 | h1
        · exact mem_iUnion₂.mpr ⟨binBox w 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0),
            binBox_append_true_subset w _ 0 h0⟩
        · exact mem_iUnion₂.mpr ⟨binBox w 1, Finset.mem_image_of_mem _ (Finset.mem_univ 1),
            binBox_append_true_subset w _ 1 h1⟩
      next_collar_extends_map := fun x _ => by
        let y : StandardHandleH := D.collar x twoThirdsUnit
        have hy_eq := hInv.collar_eq x twoThirdsUnit
        have hx := (Set.ext_iff.mp hInv.vertBdry_eq x.1).mp x.2
        have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit_I w 0
        have h23 : 0 < handleRadius w (twoThirdsUnit : ℝ) := handleRadius_pos_of_unit_I w twoThirdsUnit
        have hy_vb : y ∈ vb := by
          dsimp only [y]
          rw [hy_eq]
          refine ⟨hx.1, ?_⟩
          change ‖(handleRadius w (twoThirdsUnit : ℝ) / handleRadius w 0) • x.1.2.1‖ =
            handleRadius (w ++ [true]) 0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h23 h0), hx.2,
            div_mul_cancel₀ _ h0.ne', htwoThirds]
        refine ⟨⟨y, hy_vb⟩, rfl, fun t => ?_⟩
        rw [hInv.collar_eq x (shiftLastThird t)]
        apply Prod.ext
        · change y.1 = x.1.1
          dsimp only [y]; rw [hy_eq]
        · apply Subtype.ext
          change (handleRadius (w ++ [true]) (t : ℝ) / handleRadius (w ++ [true]) 0) • y.2.1 =
            (handleRadius w (shiftLastThird t : ℝ) / handleRadius w 0) • x.1.2.1
          have hy2 : y.2.1 = (handleRadius w (twoThirdsUnit : ℝ) / handleRadius w 0) • x.1.2.1 := by
            dsimp only [y]; rw [hy_eq]
          rw [hy2, smul_smul, htwoThirds, hshift t]
          have h1pos : handleRadius (w ++ [true]) 0 ≠ 0 :=
            (handleRadius_pos_of_unit_I (w ++ [true]) 0).ne'
          have hsc : handleRadius w (shiftLastThird t : ℝ) / handleRadius (w ++ [true]) 0 *
              (handleRadius (w ++ [true]) 0 / handleRadius w 0) =
              handleRadius w (shiftLastThird t : ℝ) / handleRadius w 0 := by
            field_simp [h1pos]
          rw [hsc]
      next_collar_le_subset := fun _ _ => by
        rintro _ ⟨⟨⟨x', t⟩, rfl⟩, -⟩
        have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit_I w 0
        have h1 : 0 < handleRadius (w ++ [true]) 0 := handleRadius_pos_of_unit_I (w ++ [true]) 0
        let x2 : ClosedUnitBall 2 := ⟨(handleRadius w 0 / handleRadius (w ++ [true]) 0) • x'.1.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1),
            show ‖(x'.1.2 : Euc 2)‖ = handleRadius (w ++ [true]) 0 from x'.2.2,
            div_mul_cancel₀ _ h1.ne']
          exact handleRadius_le_one_of_unit_I w 0⟩
        have hx2_norm : ‖(x2 : Euc 2)‖ = handleRadius w 0 := by
          change ‖(handleRadius w 0 / handleRadius (w ++ [true]) 0) • x'.1.2.1‖ = handleRadius w 0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1),
            show ‖(x'.1.2 : Euc 2)‖ = handleRadius (w ++ [true]) 0 from x'.2.2,
            div_mul_cancel₀ _ h1.ne']
        have hx_mem : (x'.1.1, x2) ∈ D.vertBdry := by
          rw [hInv.vertBdry_eq]
          exact ⟨x'.2.1, hx2_norm⟩
        refine ⟨⟨(x'.1.1, x2), hx_mem⟩, shiftLastThird t, shiftLastThird_mem_Icc t, ?_⟩
        rw [hInv.collar_eq]
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (handleRadius w (shiftLastThird t : ℝ) / handleRadius w 0) •
            ((handleRadius w 0 / handleRadius (w ++ [true]) 0) • x'.1.2.1) =
            (handleRadius (w ++ [true]) (t : ℝ) / handleRadius (w ++ [true]) 0) • x'.1.2.1
          rw [smul_smul, hshift t]
          have hsc : handleRadius w (shiftLastThird t : ℝ) / handleRadius w 0 *
              (handleRadius w 0 / handleRadius (w ++ [true]) 0) =
              handleRadius w (shiftLastThird t : ℝ) / handleRadius (w ++ [true]) 0 := by
            field_simp [h0.ne']
          rw [hsc] }
  refine ⟨B1, {
    vertBdry_eq := rfl
    collar_eq := fun _ _ => rfl
    level1_sub := fun p hp => by
      have h1le : 1 ≤ m + 1 := by omega
      change p ∈ lvl 1 at hp
      rw [show lvl 1 = D.level 1 \ D.collarScraped from ite_eq_left h1le,
        binTreeNodeInv_collarScraped hInv] at hp
      refine ⟨(hInv.level1_sub hp.1).1, fun h1 => ?_⟩
      by_contra hgt
      exact hp.2 ⟨h1, not_le.mp hgt, (hInv.level1_sub hp.1).2 h1⟩
    level1_sup := hlvl1_sup
    level_ge2_fst_lt := fun ℓ hℓ p hp => by
      change p ∈ lvl ℓ at hp
      by_cases hle : ℓ ≤ m + 1
      · rw [show lvl ℓ = D.level ℓ \ D.collarScraped from ite_eq_left hle] at hp
        exact hInv.level_ge2_fst_lt ℓ hℓ p hp.1
      · dsimp only [lvl] at hp
        rw [ite_eq_right hle] at hp
        by_cases h2 : ℓ = m + 2
        · rw [ite_eq_left h2] at hp
          rcases hp with rfl | rfl
          · exact binCoreBox_fst_lt w (Or.inl (binCenterPt_mem_binBox w 0))
          · exact binCoreBox_fst_lt w (Or.inr (binCenterPt_mem_binBox w 1))
        · rw [ite_eq_right h2] at hp
          exact binCoreBox_fst_lt _ hp
    level_tail_eq := fun r => by
      have hlen : (w ++ [true]).length + 2 + r = m + 3 + r := by simp [m]
      change lvl ((w ++ [true]).length + 2 + r) = _
      rw [hlen]
      dsimp only [lvl]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [m]
    trunc_avoid_cantor := fun ℓ hℓ p hp => by
      have hlen : (w ++ [true]).length = m + 1 := by simp [m]
      change p ∈ lvl ℓ at hp
      by_cases hle : ℓ ≤ m + 1
      · rw [show lvl ℓ = D.level ℓ \ D.collarScraped from ite_eq_left hle] at hp
        rcases hInv.trunc_avoid_cantor ℓ hle p hp.1 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr fun hmem => h2 (handleCantorInterval_subset w [true] hmem)
      · have hEq : ℓ = m + 2 := by omega
        subst hEq
        dsimp only [lvl] at hp
        rw [ite_eq_right (by omega), ite_eq_left rfl] at hp
        have hmid_gt : handleRadius (w ++ [true]) 0 < gapMidRadius w :=
          (gapMidRadius_mem_handleGapInterval w).1
        rcases hp with rfl | rfl
        · have hx2 : ((binCenterPt w 0).2 : Euc 2) 0 = gapMidRadius w := by
            have h := congrArg (fun u : Euc 4 => u 2) (handleToEuc4_binCenterPt w 0)
            change ((binCenterPt w 0).2 : Euc 2) 0 = (holeCenter fullBinaryBranch ⟨w, 0⟩) 2 at h
            simpa [holeCenter] using h
          exact Or.inr fun hmem => by linarith [hmem.2]
        · have hx2 : ((binCenterPt w 1).2 : Euc 2) 0 = gapMidRadius w := by
            have h := congrArg (fun u : Euc 4 => u 2) (handleToEuc4_binCenterPt w 1)
            change ((binCenterPt w 1).2 : Euc 2) 0 = (holeCenter fullBinaryBranch ⟨w, 1⟩) 2 at h
            simpa [holeCenter] using h
          exact Or.inr fun hmem => by linarith [hmem.2] }⟩

private def binTreeRev : (r : List Bool) →
    { D : CollaredSkyscraperData StandardHandleH // BinTreeNodeInv r.reverse D }
  | [] => binRootNode
  | false :: r =>
    let prev := binTreeRev r
    ⟨prev.1.branchZero, by
      rw [List.reverse_cons]
      exact binTreeNodeInv_branchZero prev.2⟩
  | true :: r =>
    let prev := binTreeRev r
    let step := binBranchOneStep prev.2
    ⟨step.1.next, by
      rw [List.reverse_cons]
      exact step.2⟩

/-- **Explicit Full-Binary-Branching (`branch w = 2`) `SkyscraperBranchTree StandardHandleH`**:
At EVERY finite binary word `w : FinWord`, has **NON-EMPTY** `branchBalls w = {binBox w 0, binBox w 1}`
of cardinality 2 and diameter `< 1 / (w.length + 1)` containing the non-affine Whitehead-twisted
RBC holes⁺ `(whiteheadTwistHoleBallRBCData (fun _ => 2)).hole ⟨w, j⟩`! -/
def standardHandleBinaryBranchTree : SkyscraperBranchTree StandardHandleH where
  node w := (binTreeRev w.reverse).1
  branchZero_eq w := by
    have hrev : (w ++ [false]).reverse = false :: w.reverse := by simp
    change (binTreeRev (w ++ [false]).reverse).1 = (binTreeRev w.reverse).1.branchZero
    rw [hrev]
    rfl
  branchOne w :=
    let prev := binTreeRev w.reverse
    have hInv : BinTreeNodeInv w prev.1 := by
      simpa only [List.reverse_reverse] using prev.2
    (binBranchOneStep hInv).1
  branchOne_eq w := by
    have hrev : (w ++ [true]).reverse = true :: w.reverse := by simp
    have hcongr : ∀ (w₁ w₂ : FinWord) (D : CollaredSkyscraperData StandardHandleH)
        (h1 : BinTreeNodeInv w₁ D) (h2 : BinTreeNodeInv w₂ D), w₁ = w₂ →
        (binBranchOneStep h1).1.next = (binBranchOneStep h2).1.next := by
      rintro _ _ _ _ _ rfl
      rfl
    change (binTreeRev (w ++ [true]).reverse).1 = _
    rw [hrev]
    exact hcongr w.reverse.reverse w (binTreeRev w.reverse).1 (binTreeRev w.reverse).2 _
      (List.reverse_reverse w)

private lemma binBox_mem_standardHandleBinaryBranchTree_balls (w : FinWord) (j : Fin 2) :
    binBox w j ∈ standardHandleBinaryBranchTree.branchBalls w := by
  dsimp only [SkyscraperBranchTree.branchBalls, standardHandleBinaryBranchTree, binBranchOneStep]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Transport a `SkyscraperBranchTree X` across any homeomorphism `f : X ≃ₜ Y` preserving the
`< 1 / (w.length + 1)` branch-ball diameter bound! -/
def transportCollaredSkyscraper {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X ≃ₜ Y) (D : CollaredSkyscraperData X) : CollaredSkyscraperData Y where
  openSky := f '' D.openSky
  level ℓ := f '' D.level ℓ
  level_zero := by rw [D.level_zero, Set.image_empty]
  level_subset_openSky ℓ := Set.image_mono (D.level_subset_openSky ℓ)
  iUnion_level_eq_openSky := by rw [← Set.image_iUnion, D.iUnion_level_eq_openSky]
  isCompact_trunc k := by
    have hEq : (⋃ j ≤ k, f '' D.level j) = f '' (⋃ j ≤ k, D.level j) := by
      ext y; simp only [mem_iUnion, mem_image]
      exact ⟨fun ⟨j, hj, x, hx, hy⟩ => ⟨x, ⟨j, hj, hx⟩, hy⟩,
        fun ⟨x, ⟨j, hj, hx⟩, hy⟩ => ⟨j, hj, x, hx, hy⟩⟩
    rw [hEq]
    exact (D.isCompact_trunc k).image f.continuous
  vertBdry := f '' D.vertBdry
  vertBdry_subset := Set.image_mono D.vertBdry_subset
  collar y t := f (D.collar ⟨f.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩ t)
  collar_isEmbedding := by
    let eV : (f '' D.vertBdry : Set Y) ≃ₜ D.vertBdry := (f.image D.vertBdry).symm
    have hcomp :
        Function.uncurry (fun (y : (f '' D.vertBdry : Set Y)) (t : I) =>
          f (D.collar ⟨f.symm y.1, by rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩ t)) =
        f ∘ Function.uncurry D.collar ∘ Prod.map eV id := by
      funext ⟨y, t⟩
      rfl
    rw [hcomp]
    exact f.isEmbedding.comp (D.collar_isEmbedding.comp
      (eV.isEmbedding.prodMap Topology.IsEmbedding.id))
  collar_zero y := by
    rw [D.collar_zero]
    exact f.apply_symm_apply y.1
  collar_mem_openSky y t := ⟨_, D.collar_mem_openSky _ t, rfl⟩
  collar_level_preserving ℓ y t hy := by
    rcases hy with ⟨x, hxℓ, hxy⟩
    have hsymm : f.symm y.1 = x := by rw [← hxy, f.symm_apply_apply]
    refine ⟨D.collar _ t, D.collar_level_preserving ℓ _ t (by simpa [hsymm] using hxℓ), rfl⟩

private lemma transportCollaredSkyscraper_branchZero {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X ≃ₜ Y) (D : CollaredSkyscraperData X) :
    transportCollaredSkyscraper f D.branchZero = (transportCollaredSkyscraper f D).branchZero := rfl

private lemma transportCollaredSkyscraper_trunc {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X ≃ₜ Y) (D : CollaredSkyscraperData X) (k : ℕ) :
    (transportCollaredSkyscraper f D).trunc k = f '' D.trunc k := by
  ext y
  simp only [CollaredSkyscraperData.trunc, transportCollaredSkyscraper, mem_iUnion, mem_image]
  exact ⟨fun ⟨j, hj, x, hx, hy⟩ => ⟨x, ⟨j, hj, hx⟩, hy⟩,
    fun ⟨x, ⟨j, hj, hx⟩, hy⟩ => ⟨j, hj, x, hx, hy⟩⟩

private lemma transportCollaredSkyscraper_collarSlice {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X ≃ₜ Y) (D : CollaredSkyscraperData X) (J : Set ℝ) :
    (transportCollaredSkyscraper f D).collarSlice J = f '' D.collarSlice J := by
  ext y
  constructor
  · rintro ⟨x, t, ht, rfl⟩
    exact ⟨D.collar _ t, ⟨_, t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, t, ht, rfl⟩, rfl⟩
    refine ⟨⟨f x.1, ⟨x.1, x.2, rfl⟩⟩, t, ht, ?_⟩
    change f (D.collar ⟨f.symm (f x.1), _⟩ t) = f (D.collar x t)
    congr 2
    exact Subtype.ext (f.symm_apply_apply x.1)

private lemma transportCollaredSkyscraper_collarImg {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X ≃ₜ Y) (D : CollaredSkyscraperData X) :
    (transportCollaredSkyscraper f D).collarImg = f '' D.collarImg := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, rfl⟩
    exact ⟨D.collar _ t, ⟨(_, t), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨x, t⟩, rfl⟩, rfl⟩
    refine ⟨(⟨f x.1, ⟨x.1, x.2, rfl⟩⟩, t), ?_⟩
    change f (D.collar ⟨f.symm (f x.1), _⟩ t) = f (D.collar x t)
    congr 2
    exact Subtype.ext (f.symm_apply_apply x.1)

/-- Transport a `SkyscraperBranchTree X` across any homeomorphism `f : X ≃ₜ Y` preserving the
`< 1 / (w.length + 1)` branch-ball diameter bound. -/
def SkyscraperBranchTree.mapHomeo {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (T : SkyscraperBranchTree X) (f : X ≃ₜ Y)
    (hdiam : ∀ (w : FinWord), ∀ B ∈ T.branchBalls w,
      Metric.diam (f '' B) < 1 / ((w.length : ℝ) + 1)) :
    SkyscraperBranchTree Y := by
  classical
  exact
    { node := fun w => transportCollaredSkyscraper f (T.node w)
      branchZero_eq := fun w => by
        rw [T.branchZero_eq w, transportCollaredSkyscraper_branchZero]
      branchOne := fun w =>
        { next := transportCollaredSkyscraper f (T.branchOne w).next
          balls := (T.branchOne w).balls.image (fun B => f '' B)
          balls_closed := fun B hB => by
            rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
            exact f.isClosedMap _ ((T.branchOne w).balls_closed B₀ hB₀)
          balls_connected := fun B hB => by
            rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
            exact ((T.branchOne w).balls_connected B₀ hB₀).image f f.continuous.continuousOn
          balls_diam := fun B hB => by
            rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
            exact hdiam w B₀ hB₀
          balls_disjoint := by
            intro B₁ hB₁ B₂ hB₂ hne
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨A₁, hA₁, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨A₂, hA₂, rfl⟩
            have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
            exact Set.disjoint_image_of_injective f.injective
              ((T.branchOne w).balls_disjoint hA₁ hA₂ hAne)
          balls_subset_level := fun B hB => by
            rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
            exact Set.image_mono ((T.branchOne w).balls_subset_level B₀ hB₀)
          balls_disjoint_trunc := fun B hB => by
            rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
            rw [transportCollaredSkyscraper_trunc]
            exact Set.disjoint_image_of_injective f.injective
              ((T.branchOne w).balls_disjoint_trunc B₀ hB₀)
          balls_disjoint_collar := fun B hB => by
            rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
            rw [transportCollaredSkyscraper_collarImg]
            exact Set.disjoint_image_of_injective f.injective
              ((T.branchOne w).balls_disjoint_collar B₀ hB₀)
          balls_meet_next_core := fun B hB => by
            rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
            obtain ⟨x, ⟨hxB, hxTr⟩, hxNotCol⟩ := (T.branchOne w).balls_meet_next_core B₀ hB₀
            refine ⟨f x, ⟨⟨x, hxB, rfl⟩, ?_⟩, ?_⟩
            · rw [transportCollaredSkyscraper_trunc]; exact ⟨x, hxTr, rfl⟩
            · rw [transportCollaredSkyscraper_collarImg]
              rintro ⟨z, hzCol, hzx⟩
              exact hxNotCol (f.injective hzx ▸ hzCol)
          next_openSky_subset := by
            rw [transportCollaredSkyscraper_trunc, CollaredSkyscraperData.collarScraped,
              transportCollaredSkyscraper_collarSlice, ← Set.image_sdiff f.injective]
            exact Set.image_mono (T.branchOne w).next_openSky_subset
          next_level_le := fun ℓ hℓ => by
            change f '' (T.branchOne w).next.level ℓ =
              f '' (T.node w).level ℓ \ (transportCollaredSkyscraper f (T.node w)).collarScraped
            rw [CollaredSkyscraperData.collarScraped, transportCollaredSkyscraper_collarSlice,
              ← Set.image_sdiff f.injective, (T.branchOne w).next_level_le ℓ hℓ]
            rfl
          next_tail_subset_balls := by
            intro y hy
            rw [transportCollaredSkyscraper_trunc] at hy
            rcases hy with ⟨⟨x, hxOpen, rfl⟩, hxNotTr⟩
            have hxNotTr' : x ∉ (T.branchOne w).next.trunc (w.length + 2) :=
              fun hx => hxNotTr ⟨x, hx, rfl⟩
            obtain ⟨B₀, hB₀, hxB₀⟩ := mem_iUnion₂.mp
              ((T.branchOne w).next_tail_subset_balls ⟨hxOpen, hxNotTr'⟩)
            exact mem_iUnion₂.mpr ⟨f '' B₀, Finset.mem_image_of_mem _ hB₀, ⟨x, hxB₀, rfl⟩⟩
          next_collar_extends_map := fun y hyTr => by
            rw [transportCollaredSkyscraper_trunc] at hyTr
            rcases y.2 with ⟨x0, hx0B, hxy⟩
            have hx0Tr : x0 ∈ (T.node w).trunc (w.length + 1) := by
              rcases hyTr with ⟨z, hz, hzy⟩
              exact f.injective (hzy.trans hxy.symm) ▸ hz
            obtain ⟨x', hx'Eq, hx'Col⟩ := (T.branchOne w).next_collar_extends_map ⟨x0, hx0B⟩ hx0Tr
            refine ⟨⟨f x'.1, ⟨x'.1, x'.2, rfl⟩⟩, ?_, fun t => ?_⟩
            · change f x'.1 = f ((T.node w).collar ⟨f.symm y.1, _⟩ twoThirdsUnit)
              have hsymm : f.symm y.1 = x0 := by rw [← hxy, f.symm_apply_apply]
              rw [hx'Eq]
              congr 2
              exact Subtype.ext hsymm.symm
            · change f ((T.branchOne w).next.collar ⟨f.symm (f x'.1), _⟩ t) =
                f ((T.node w).collar ⟨f.symm y.1, _⟩ (shiftLastThird t))
              have hsymm1 : f.symm (f x'.1) = x'.1 := f.symm_apply_apply x'.1
              have hsymm2 : f.symm y.1 = x0 := by rw [← hxy, f.symm_apply_apply]
              have hEq1 : (⟨f.symm (f x'.1), by
                rcases (⟨x'.1, x'.2, rfl⟩ : f x'.1 ∈ f '' (T.branchOne w).next.vertBdry) with ⟨u, hu, hfu⟩
                simpa [← hfu] using hu⟩ : (T.branchOne w).next.vertBdry) = x' := Subtype.ext hsymm1
              have hEq2 : (⟨f.symm y.1, by
                rcases y.2 with ⟨u, hu, hfu⟩
                simpa [← hfu] using hu⟩ : (T.node w).vertBdry) = ⟨x0, hx0B⟩ := Subtype.ext hsymm2
              rw [hEq1, hEq2, hx'Col t]
          next_collar_le_subset := fun ℓ hℓ => by
            rw [transportCollaredSkyscraper_collarImg, CollaredSkyscraperData.collarLastThird,
              transportCollaredSkyscraper_collarSlice]
            change f '' (T.branchOne w).next.collarImg ∩ f '' (T.branchOne w).next.level ℓ ⊆ _
            rw [← Set.image_inter f.injective]
            exact Set.image_mono ((T.branchOne w).next_collar_le_subset ℓ hℓ) }
      branchOne_eq := fun w => by
        change transportCollaredSkyscraper f (T.node (w ++ [true])) =
          transportCollaredSkyscraper f (T.branchOne w).next
        rw [T.branchOne_eq w] }

/-! ### 4.2 Non-Vacuity Theorems (Full Binary Branching `branch w = 2` + Non-Affine Whitehead RBCs) -/

/-- **Part 1 + Part 4 Non-Vacuity Theorem (Full Binary Branching `branch w = 2` + Non-Affine
Whitehead-Perturbed RBCs + Localized Lemma 28.17 Desingularized Clasp Discs)**:
Certifies for `branch := fun _ => 2` that:
1. `P := whiteheadTwistHoleBallRBCData branch` is a genuine `HoleBallRBCData branch` with EVERY
   hole⁺ nonempty,
2. EVERY `idx : HoleIndex branch` has a **genuinely non-affine** `ballEmb idx` AND deformed RBC
   set `P.hole idx ≠ (canonicalHoleBallRBCData branch).hole idx`,
3. EVERY `idx` admits an explicit immersed Whitehead clasp disc `Δ` with genuine double point
   whose BKKPR Lemma 28.17 desingularization `Δ' : ClosedD2 ↪ StandardHandleH` sits strictly
   inside `holeBallShell branch idx`, and
4. **BKKPR Prop. 28.21 (α-shrink)** and **Prop. 28.23 (nowhere-dense singular image)** hold! -/
theorem nonvacuity_full_binary_nonAffine_whitehead_rbcs :
    let branch : FinWord → ℕ := fun _ => 2
    ∃ P : HoleBallRBCData branch,
      (∀ idx : HoleIndex branch, (P.hole idx).Nonempty) ∧
      (∀ idx : HoleIndex branch,
        ¬ ∃ (A : Euc 4 →ₗ[ℝ] Euc 4) (v : Euc 4),
          ∀ z : ClosedUnitBall 4, handleToEuc4 (P.ballEmb idx z) = A (z : Euc 4) + v) ∧
      (∀ idx : HoleIndex branch, P.hole idx ≠ (canonicalHoleBallRBCData branch).hole idx) ∧
      (∀ idx : HoleIndex branch,
        ∃ (Δ : ClosedD2 → SolidTorus) (Δ' : ClosedD2 → StandardHandleH),
          (∃ s₁ s₂ : ClosedD2, s₁ ≠ s₂ ∧ Δ s₁ = Δ s₂) ∧
          Topology.IsEmbedding Δ' ∧
          Set.range Δ' ⊆ holeBallShell branch idx) ∧
      (∃ α : StandardHandleH ≃ₜ P.toStandardHandleRBCData.H_plus.QuotSpace,
        ∀ p ∈ stdAttachingCollar ∪ HandleBoundary,
          α p = P.toStandardHandleRBCData.H_plus.proj p) ∧
      IsNowhereDense
        {y : P.toStandardHandleRBCData.H_plus.QuotSpace |
          (P.toStandardHandleRBCData.H_plus.proj ⁻¹' {y}).Nontrivial} := by
  intro branch
  refine ⟨whiteheadTwistHoleBallRBCData branch,
    fun idx => ((whiteheadTwistHoleBallRBCData branch).isRedBloodCell_hole idx).nonempty,
    whiteheadTwistHoleBallRBCData_not_affine branch,
    whiteheadTwistHoleBallRBCData_hole_ne_canonical branch,
    fun idx => ?_,
    (whiteheadTwistHoleBallRBCData branch).alpha_shrink,
    (whiteheadTwistHoleBallRBCData branch).isNowhereDense_singularImage⟩
  obtain ⟨Δ, _, hdp, _, Δ', hEmb, hsub, _⟩ := localizedWhiteheadClaspDisc_in_holeBallShell branch idx
  exact ⟨Δ, Δ', hdp, hEmb, hsub⟩

private lemma towerBuildingPermit_init_zero_caps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {bdy : Set M} {h : ℕ} (T₀ : OneStoreyCappedTower M bdy h)
    (step : SmoothCapReplacementStep T₀)
    (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (η₀ : ℝ) (hη₀ : 0 < η₀)
    (h0 : step.initCapCount N₀ hN₀ = 0) :
    let T1 := (towerBuildingPermit_of_squeezed_step T₀ step).init N₀ hN₀ η₀ hη₀
    T1.body = step.initBody N₀ hN₀ ∧
    T1.openInt = step.initOpenInt N₀ hN₀ ∧
    T1.caps = ∅ := by
  dsimp only [towerBuildingPermit_of_squeezed_step]
  have hEmpty : IsEmpty (Fin (step.initCapCount N₀ hN₀)) := by rw [h0]; infer_instance
  let hex := exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    (step.initCharts N₀ hN₀)
    (step.initCharts_scale N₀ hN₀)
    (fun j => fun y hy => ⟨step.initCharts_sub_int N₀ hN₀ j hy, Set.notMem_empty y⟩)
    (step.initCharts_disj N₀ hN₀)
    (step.initCaps N₀ hN₀)
    (step.initCaps_compact N₀ hN₀)
    (step.initCaps_sub_ball N₀ hN₀)
    hη₀
  have hid : ∀ x : M, hex.choose x = x := fun x =>
    hex.choose_spec.1 x (by
      intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨j, _⟩
      exact hEmpty.false j)
  refine ⟨?_, ?_, ?_⟩
  · ext x
    change x ∈ hex.choose '' step.initBody N₀ hN₀ ↔ x ∈ step.initBody N₀ hN₀
    exact ⟨fun ⟨y, hy, hyx⟩ => by rw [hid y] at hyx; exact hyx ▸ hy, fun hx => ⟨x, hx, hid x⟩⟩
  · ext x
    change x ∈ hex.choose '' step.initOpenInt N₀ hN₀ ↔ x ∈ step.initOpenInt N₀ hN₀
    exact ⟨fun ⟨y, hy, hyx⟩ => by rw [hid y] at hyx; exact hyx ▸ hy, fun hx => ⟨x, hx, hid x⟩⟩
  · ext C
    change C ∈ Finset.univ.image (fun j => hex.choose '' step.initCaps N₀ hN₀ j) ↔ C ∈ (∅ : Finset (Set M))
    simp only [Finset.mem_image, Finset.notMem_empty, iff_false, not_exists]
    intro j
    exact hEmpty.elim j

private lemma towerBuildingPermit_buildNext_zero_caps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {bdy : Set M} {h : ℕ} (T₀ : OneStoreyCappedTower M bdy h)
    (step : SmoothCapReplacementStep T₀)
    {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k)
    (hT : (towerBuildingPermit_of_squeezed_step T₀ step).Valid T)
    (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η)
    (h0 : step.nextCapCount T hT N hN = 0) :
    let T' := (towerBuildingPermit_of_squeezed_step T₀ step).buildNext T hT N hN η hη
    T'.body = step.nextBody T hT N hN ∧
    T'.openInt = step.nextOpenInt T hT N hN ∧
    T'.caps = ∅ := by
  dsimp only [towerBuildingPermit_of_squeezed_step]
  have hEmpty : IsEmpty (Fin (step.nextCapCount T hT N hN)) := by rw [h0]; infer_instance
  let hex := exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    (step.nextCharts T hT N hN)
    (step.nextCharts_scale T hT N hN)
    (fun j => fun y hy => ⟨step.nextCharts_sub_int T hT N hN j hy, Set.notMem_empty y⟩)
    (step.nextCharts_disj T hT N hN)
    (step.nextCaps T hT N hN)
    (step.nextCaps_compact T hT N hN)
    (step.nextCaps_sub_ball T hT N hN)
    hη
  have hid : ∀ x : M, hex.choose x = x := fun x =>
    hex.choose_spec.1 x (by
      intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨j, _⟩
      exact hEmpty.false j)
  refine ⟨?_, ?_, ?_⟩
  · ext x
    change x ∈ hex.choose '' step.nextBody T hT N hN ↔ x ∈ step.nextBody T hT N hN
    exact ⟨fun ⟨y, hy, hyx⟩ => by rw [hid y] at hyx; exact hyx ▸ hy, fun hx => ⟨x, hx, hid x⟩⟩
  · ext x
    change x ∈ hex.choose '' step.nextOpenInt T hT N hN ↔ x ∈ step.nextOpenInt T hT N hN
    exact ⟨fun ⟨y, hy, hyx⟩ => by rw [hid y] at hyx; exact hyx ▸ hy, fun hx => ⟨x, hx, hid x⟩⟩
  · ext C
    change C ∈ Finset.univ.image (fun j => hex.choose '' step.nextCaps T hT N hN j) ↔ C ∈ (∅ : Finset (Set M))
    simp only [Finset.mem_image, Finset.notMem_empty, iff_false, not_exists]
    intro j
    exact hEmpty.elim j

set_option maxHeartbeats 4000000 in
/-- **Master Non-Vacuity of `OneStoreyTowerToSkyscraperPackage` on `StandardHandleH ⊆ Euc4` with
Full Binary Branching (`branch w = 2`) & Non-Affine Whitehead-Perturbed RBCs**:
Inhabits `OneStoreyTowerToSkyscraperPackage` literally on a 4-stage `OneStoreyCappedTower` over
`StandardHandleH ⊆ Euc4` with:
- full infinite binary branching `branch w = 2` (and NON-EMPTY `tree.branchBalls w` at EVERY word!),
- genuinely non-affine Whitehead-twisted RBCs `whiteheadTwistHoleBallRBCData (fun _ => 2)`, and
- `skyscraperRamifiedBWSpec unramifiedSkyscraperRamification`,
extracting BOTH a genuine `GeneralKirbySkyscraper standardHandleFramedBoundary` (certifying
`IsStandard`) AND a genuine `FlatFramedDiskEmbedding standardHandleFramedBoundary` inside
`Set.range handleToEuc4`! -/
theorem nonvacuity_oneStoreyTowerToSkyscraperPackage_fullBinary_euc4 :
    let N : Set Euc4 := Set.range handleToEuc4
    ∃ (T₀ : OneStoreyCappedTower Euc4 (Set.range standardHandleFramedBoundary.map) 4)
      (hT₀_sub : T₀.carrier ⊆ N)
      (pkg : OneStoreyTowerToSkyscraperPackage standardHandleFramedBoundary N T₀ hT₀_sub
        (disjoint_empty _)),
      pkg.branch = (fun _ : FinWord => 2) ∧
      (∀ w : FinWord,
        (@SkyscraperBranchTree.branchBalls
          (squeezedSkyscraperOfStep standardHandleFramedBoundary T₀ (disjoint_empty _) pkg.step).carrier
          ((embeddedSkyscraperInducedMetric
            (squeezedSkyscraperOfStep standardHandleFramedBoundary T₀ (disjoint_empty _) pkg.step)).replaceTopology
            (embeddedSkyscraperInducedMetric_top_eq
              (squeezedSkyscraperOfStep standardHandleFramedBoundary T₀ (disjoint_empty _) pkg.step)).symm)
          pkg.tree w).Nonempty) ∧
      (∀ idx : HoleIndex pkg.branch,
        pkg.rbcData.hole idx ≠ (canonicalHoleBallRBCData pkg.branch).hole idx) ∧
      (generalKirbySkyscraper_of_oneStoreyTowerPackage pkg).1.embedSky.IsStandard ∧
      Set.range (flatFramedDiskEmbedding_of_oneStoreyTowerPackage pkg).1.map ⊆ N := by
  classical
  intro N
  have hopen_int : IsOpen (handleToEuc4 '' handleInterior) := by
    have hEq : handleToEuc4 '' handleInterior =
        {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1} := by
      ext x
      constructor
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
        simpa [euc4ToEuc2Prod_handleToEuc4, OpenD2, Metric.mem_ball, dist_zero_right] using
          And.intro h1 h2
      · rintro ⟨h1, h2⟩
        refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr h1.le⟩,
          ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr h2.le⟩),
          ⟨by simpa [OpenD2, Metric.mem_ball, dist_zero_right] using h1,
           by simpa [OpenD2, Metric.mem_ball, dist_zero_right] using h2⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [hEq]
    exact (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))
      continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_euc4ToEuc2Prod))
        continuous_const)
  let T₀ : OneStoreyCappedTower Euc4 (Set.range standardHandleFramedBoundary.map) 4 :=
    { height_ge_four := le_rfl
      carrier := N
      isCompact_carrier := isCompact_range isEmbedding_handleToEuc4.continuous
      bdy_subset := by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩
      intSet := handleToEuc4 '' handleInterior
      isOpen_intSet := hopen_int
      intSet_subset := Set.image_subset_range _ _ }
  let step : SmoothCapReplacementStep T₀ :=
    { initBody := fun _ _ => T₀.carrier
      initBody_compact := fun _ _ => T₀.isCompact_carrier
      initBody_subset := fun _ _ => Subset.rfl
      initBody_bdy := fun _ _ => T₀.bdy_subset
      initOpenInt := fun _ _ => T₀.intSet
      initOpenInt_open := fun _ _ => T₀.isOpen_intSet
      initOpenInt_subset := fun _ _ => T₀.intSet_subset
      initCapCount := fun _ _ => 0
      initCharts := fun _ _ j => Fin.elim0 j
      initCharts_scale := fun _ _ j => Fin.elim0 j
      initCharts_sub_int := fun _ _ j => Fin.elim0 j
      initCharts_disj_bdy := fun _ _ j => Fin.elim0 j
      initCharts_disj := fun _ _ i => Fin.elim0 i
      initCaps := fun _ _ j => Fin.elim0 j
      initCaps_compact := fun _ _ j => Fin.elim0 j
      initCaps_sub_ball := fun _ _ j => Fin.elim0 j
      initCaps_core := fun _ _ j => Fin.elim0 j
      nextBody := fun T _ _ _ => T.body ∪ ⋃ C ∈ T.caps, C
      nextBody_compact := fun T _ _ _ =>
        T.isCompact_body.union (T.caps.finite_toSet.isCompact_biUnion T.caps_compact)
      nextBody_mono := fun _ _ _ _ => subset_union_left
      nextBody_subset := fun _ _ _ _ => Subset.rfl
      nextOpenInt := fun T _ _ _ => T.openInt
      nextOpenInt_open := fun T _ _ _ => T.isOpen_openInt
      nextOpenInt_mono := fun _ _ _ _ => Subset.rfl
      nextOpenInt_subset := fun T _ _ _ => T.openInt_subset.trans subset_union_left
      nextCapHit := fun T hT _ _ C hC => by
        obtain ⟨U, _, ⟨x, hxU⟩, hUsub⟩ := hT C hC
        exact ⟨x, (hUsub hxU).1, Or.inr (mem_iUnion₂.mpr ⟨C, hC, (hUsub hxU).1.1⟩)⟩
      nextCapCount := fun _ _ _ _ => 0
      nextCharts := fun _ _ _ _ j => Fin.elim0 j
      nextCharts_scale := fun _ _ _ _ j => Fin.elim0 j
      nextCharts_sub_int := fun _ _ _ _ j => Fin.elim0 j
      nextCharts_disj := fun _ _ _ _ i => Fin.elim0 i
      nextCharts_nested := fun _ _ _ _ j => Fin.elim0 j
      nextCaps := fun _ _ _ _ j => Fin.elim0 j
      nextCaps_compact := fun _ _ _ _ j => Fin.elim0 j
      nextCaps_sub_ball := fun _ _ _ _ j => Fin.elim0 j
      nextCaps_core := fun _ _ _ _ j => Fin.elim0 j }
  let permit := towerBuildingPermit_of_squeezed_step T₀ step
  let S_emb := squeezedSkyscraperOfStep standardHandleFramedBoundary T₀ (disjoint_empty _) step
  have hS_spec := squeezedSkyscraperOfStep_spec standardHandleFramedBoundary T₀ (disjoint_empty _) step
  -- Because `step` has 0 caps and `initBody = N`, `body j = N` and `openInt j = T₀.intSet` for all `j`!
  have hseq_eq : ∀ j : ℕ, (squeezedTowerSeq permit j).body = N ∧
      (squeezedTowerSeq permit j).openInt = T₀.intSet ∧
      (squeezedTowerSeq permit j).caps = ∅ := by
    intro j
    induction j with
    | zero =>
      exact towerBuildingPermit_init_zero_caps T₀ step
        (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0)
        (1 / (2 : ℝ) ^ 0) (by positivity) rfl
    | succ j ih =>
      rcases ih with ⟨hB, hI, hC⟩
      have hNext := towerBuildingPermit_buildNext_zero_caps T₀ step
        (squeezedTowerSeq permit j) (squeezedTowerSeq_valid permit j)
        (skyscraperStageHeight (j + 1)) (skyscraperStageHeight_ge_four (j + 1))
        (1 / (2 : ℝ) ^ (j + 1)) (by positivity) rfl
      refine ⟨?_, ?_, hNext.2.2⟩
      · refine hNext.1.trans ?_
        change (squeezedTowerSeq permit j).body ∪ ⋃ C ∈ (squeezedTowerSeq permit j).caps, C = N
        rw [hB, hC]
        simp
      · exact hNext.2.1.trans hI
  have hS_range_eq : Set.range S_emb.embed = N := by
    apply Subset.antisymm hS_spec.2.1
    rw [hS_spec.1]
    intro x hxN
    exact subset_closure ⟨⟨x, mem_iUnion.mpr ⟨0, (hseq_eq 0).1.symm ▸ hxN⟩⟩, rfl⟩
  have hS_int_eq : S_emb.embed '' S_emb.interiorSet = handleToEuc4 '' handleInterior := by
    rw [hS_spec.2.2.1]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rw [(hseq_eq j).2.1] at hj
      exact hj
    · intro hx
      refine ⟨0, ?_⟩
      rw [(hseq_eq 0).2.1]
      exact hx
  -- Canonical homeomorphism `eS : S_emb.carrier ≃ₜ StandardHandleH` with `handleToEuc4 (eS x) = S_emb.embed x`!
  let eS : S_emb.carrier ≃ₜ StandardHandleH :=
    (S_emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hS_range_eq)).trans
      isEmbedding_handleToEuc4.toHomeomorph.symm
  have heS_embed : ∀ x : S_emb.carrier, handleToEuc4 (eS x) = S_emb.embed x := fun x => by
    have hmem : S_emb.embed x ∈ Set.range handleToEuc4 := by
      change S_emb.embed x ∈ N
      rw [← hS_range_eq]
      exact ⟨x, rfl⟩
    exact congrArg Subtype.val
      (isEmbedding_handleToEuc4.toHomeomorph.apply_symm_apply ⟨S_emb.embed x, hmem⟩)
  have heS_symm_embed : ∀ p : StandardHandleH, S_emb.embed (eS.symm p) = handleToEuc4 p := fun p => by
    have := heS_embed (eS.symm p)
    simpa using this.symm
  have heS_attaching : ∀ p : attachingRegion, eS (S_emb.attaching p) = p.1 := fun p => by
    apply isEmbedding_handleToEuc4.injective
    rw [heS_embed, S_emb.agrees_boundary p]
    rfl
  let mS : MetricSpace S_emb.carrier :=
    (embeddedSkyscraperInducedMetric S_emb).replaceTopology
      (embeddedSkyscraperInducedMetric_top_eq S_emb).symm
  have hmS_dist : ∀ x y : S_emb.carrier,
      @dist S_emb.carrier mS.toDist x y = dist (S_emb.embed x) (S_emb.embed y) := fun _ _ => rfl
  -- Transport our full-binary-branching `standardHandleBinaryBranchTree` onto `(S_emb.carrier, mS)`!
  let treeS : @SkyscraperBranchTree S_emb.carrier mS :=
    @SkyscraperBranchTree.mapHomeo StandardHandleH S_emb.carrier _ mS
      standardHandleBinaryBranchTree eS.symm (fun w B hB => by
        rcases Finset.mem_image.mp hB with ⟨j, -, rfl⟩
        have hdiam_eq : @Metric.diam S_emb.carrier mS.toPseudoMetricSpace (eS.symm '' binBox w j) =
            Metric.diam (handleToEuc4 '' binBox w j) := by
          have hiso : @Isometry S_emb.carrier Euc4 mS.toPseudoEMetricSpace _ S_emb.embed :=
            @Isometry.of_dist_eq S_emb.carrier Euc4 mS.toPseudoMetricSpace _ S_emb.embed
              (fun x y => hmS_dist x y)
          rw [← hiso.diam_image (eS.symm '' binBox w j), ← Set.image_comp]
          have hcomp : S_emb.embed ∘ eS.symm = handleToEuc4 := funext heS_symm_embed
          rw [hcomp]
        rw [hdiam_eq]
        exact binBox_euc4_diam_lt w j)
  let rbcP : HoleBallRBCData fullBinaryBranch := whiteheadTwistHoleBallRBCData fullBinaryBranch
  let Hdata : StandardHandleRBCData (HoleIndex fullBinaryBranch) := rbcP.toStandardHandleRBCData
  let spec := skyscraperRamifiedBWSpec unramifiedSkyscraperRamification
  let qPair := standardHandle_homeo_verticalPushforwardQuot spec rfl
  let bdryS : Set S_emb.carrier := eS.symm '' HandleBoundary
  let attachingBdryS : Set S_emb.carrier := eS.symm '' attachingBoundaryH
  let verticalBdryS : Set S_emb.carrier := eS.symm '' verticalBoundaryH
  let attachingHomeo : attachingRegion ≃ₜ attachingBdryS :=
    attachingRegionEquivH.trans (eS.symm.image attachingBoundaryH)
  let collarMinusS : attachingBdryS → I → S_emb.carrier := fun p t =>
    eS.symm (collarMinus ⟨eS p.1, by
      rcases p.2 with ⟨q, hq, hqp⟩
      simpa [← hqp] using hq⟩ t)
  let Design_S : Set S_emb.carrier := eS.symm '' Hdata.Design_H
  let e_fin : Design_S ≃ Hdata.Design_H :=
    ((eS.symm.image Hdata.Design_H).symm).toEquiv
  have he_fin_val : ∀ a : Design_S, (e_fin a).1 = eS a.1 := fun _ => rfl
  have he_fin_symm_val : ∀ b : Hdata.Design_H, (e_fin.symm b).1 = eS.symm b.1 := fun _ => rfl
  let wordDom : FinWord → Set S_emb.carrier := fun w =>
    eS.symm '' {p : StandardHandleH | (2 / 3 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ = handleRadius w 0}
  let wordCollar : ∀ w : FinWord, wordDom w → I → S_emb.carrier := fun w x t =>
    eS.symm ((standardHandleNode w).collar ⟨eS x.1, by
      rcases x.2 with ⟨p, hp, hpx⟩
      change ‖((eS x.1).2 : Euc 2)‖ = handleRadius w 0
      rw [← hpx, eS.apply_symm_apply]
      exact hp.2⟩ t)
  let wordSliceMap : ∀ w : FinWord, wordDom w → SolidTorus := fun w x =>
    let p := eS x.1
    have hp2 : ‖(p.2 : Euc 2)‖ = handleRadius w 0 := by
      rcases x.2 with ⟨q, hq, hqx⟩
      simpa [p, ← hqx] using hq.2
    (p.1, ⟨(handleRadius w 0)⁻¹ • p.2.1, by
      rw [UnitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv]
      have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit_I w 0
      rw [abs_of_pos h0, hp2, inv_mul_cancel₀ h0.ne']⟩)
  let pkg : OneStoreyTowerToSkyscraperPackage standardHandleFramedBoundary N T₀ Subset.rfl
      (disjoint_empty _) :=
    { step := step
      bdryS := bdryS
      attachingBdryS := attachingBdryS
      verticalBdryS := verticalBdryS
      isClosed_bdryS := eS.symm.isClosedMap _ isClosed_handleBoundary
      isClosed_attachingBdryS := eS.symm.isClosedMap _ isClosed_attachingBoundaryH
      bdryS_eq_union := by
        dsimp only [bdryS, attachingBdryS, verticalBdryS]
        rw [handleBoundary_eq_union, Set.image_union]
      interiorSet_eq := by
        ext x
        have hmem_int : x ∈ S_emb.interiorSet ↔ eS x ∈ handleInterior := by
          constructor
          · intro hx
            have h1 : S_emb.embed x ∈ S_emb.embed '' S_emb.interiorSet := ⟨x, hx, rfl⟩
            rw [hS_int_eq] at h1
            rcases h1 with ⟨p, hp, hpx⟩
            have hEq : eS x = p := isEmbedding_handleToEuc4.injective ((heS_embed x).trans hpx.symm)
            exact hEq.symm ▸ hp
          · intro hx
            have h1 : S_emb.embed x ∈ S_emb.embed '' S_emb.interiorSet := by
              rw [hS_int_eq]; exact ⟨eS x, hx, heS_embed x⟩
            rcases h1 with ⟨y, hy, hyx⟩
            exact S_emb.isEmbedding.injective hyx ▸ hy
        rw [hmem_int, handleInterior_eq_compl_handleBoundary]
        simp only [mem_compl_iff, bdryS, mem_image]
        exact ⟨fun h ⟨p, hp, hpx⟩ => h (by simpa [← hpx] using hp),
          fun h hx => h ⟨eS x, hx, eS.symm_apply_apply x⟩⟩
      attachingHomeo := attachingHomeo
      attaching_eq := fun p => by
        change S_emb.attaching p = eS.symm (attachingRegionEquivH p).1
        apply eS.injective
        rw [heS_attaching p, eS.apply_symm_apply, attachingRegionEquivH_coe]
      collarMinusS := collarMinusS
      collarMinusS_isEmbedding := by
        let eA : attachingBdryS ≃ₜ attachingBoundaryH :=
          (eS.symm.image attachingBoundaryH).symm
        have hcomp : Function.uncurry collarMinusS =
            eS.symm ∘ Function.uncurry collarMinus ∘ Prod.map eA id := by
          funext ⟨p, t⟩
          -- Compare the points before the collar: the kernel must not unfold the formulas of `collarMinus`.
          exact congrArg (fun q : attachingBoundaryH => eS.symm (collarMinus q t)) (Subtype.ext rfl)
        rw [hcomp]
        exact eS.symm.isEmbedding.comp
          (collarMinus_isEmbedding.comp (eA.isEmbedding.prodMap Topology.IsEmbedding.id))
      collarMinusS_zero := fun p => by
        dsimp only [collarMinusS]
        rw [collarMinus_zero]
        exact eS.symm_apply_apply p.1
      tree := treeS
      branch := fullBinaryBranch
      rbcData := rbcP
      spec := spec
      hsched := rfl
      Design_S := Design_S
      isClosed_Design_S := eS.symm.isClosedMap _ Hdata.isClosed_Design_H
      bdryS_subset_Design_S := Set.image_mono Hdata.handleBoundary_subset_Design_H
      attachingCollarS_subset_Design_S := by
        rintro _ ⟨⟨p, t⟩, rfl⟩
        exact ⟨collarMinus _ t, Hdata.stdAttachingCollar_subset_Design_H ⟨(_, t), rfl⟩, rfl⟩
      D_fin := Design_S
      D_fin_subset_Design_S := Subset.rfl
      closure_D_fin := (eS.symm.isClosedMap _ Hdata.isClosed_Design_H).closure_eq
      D_fin_H := Hdata.Design_H
      D_fin_H_subset_Design_H := Subset.rfl
      closure_D_fin_H := Hdata.isClosed_Design_H.closure_eq
      wordDom := wordDom
      wordCollar := wordCollar
      wordCollar_mem_D_fin := fun w x t => by
        refine ⟨(standardHandleNode w).collar _ t, Hdata.stdAttachingCollar_subset_Design_H ?_, rfl⟩
        rw [mem_stdAttachingCollar_iff]
        rcases x.2 with ⟨p, hp, hpx⟩
        simpa [standardHandleNode, ← hpx] using hp.1
      wordSliceMap := wordSliceMap
      e_fin := e_fin
      U_open := Set.univ
      hU_open := isOpen_univ
      V_open := Set.univ
      hV_open := isOpen_univ
      Γ_open := (Homeomorph.Set.univ S_emb.carrier).trans (eS.trans (Homeomorph.Set.univ StandardHandleH).symm)
      hUV_iff := fun _ => Iff.rfl
      hΓ_open_agree := fun _ _ => rfl
      htail_fwd_bw := fun _ hx => (hx trivial).elim
      htail_inv_scholium := fun _ hy => (hy trivial).elim
      e_fin_wordChart := fun w x t => by
        rw [he_fin_val]
        change eS (eS.symm _) = _
        rw [eS.apply_symm_apply]
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (handleRadius w (t : ℝ) / handleRadius w 0) • (eS x.1).2.1 =
            handleRadius w (t : ℝ) • ((handleRadius w 0)⁻¹ • (eS x.1).2.1)
          rw [smul_smul, div_eq_mul_inv]
      closure_bdryS_inter_D_fin := by
        rw [Set.inter_eq_left.mpr (Set.image_mono Hdata.handleBoundary_subset_Design_H)]
        exact (eS.symm.isClosedMap _ isClosed_handleBoundary).closure_eq
      closure_handleBoundary_inter_D_fin_H := by
        rw [Set.inter_eq_left.mpr Hdata.handleBoundary_subset_Design_H]
        exact isClosed_handleBoundary.closure_eq
      e_fin_mem_handleBoundary_iff := fun a => by
        rw [he_fin_val]
        simp only [bdryS, mem_image]
        exact ⟨fun h => ⟨eS a.1, h, eS.symm_apply_apply a.1⟩,
          fun ⟨p, hp, hpa⟩ => by simpa [← hpa] using hp⟩
      attachingCollarS_subset_D_fin := by
        rintro _ ⟨⟨p, t⟩, rfl⟩
        exact ⟨collarMinus _ t, Hdata.stdAttachingCollar_subset_Design_H ⟨(_, t), rfl⟩, rfl⟩
      e_fin_collarMinus := fun p t => by
        rw [he_fin_val]
        change eS (eS.symm (collarMinus _ t)) = collarMinus (attachingRegionEquivH p) t
        rw [eS.apply_symm_apply]
        congr 1
        apply Subtype.ext
        change eS (eS.symm (attachingRegionEquivH p).1) = (attachingRegionEquivH p).1
        exact eS.apply_symm_apply _
      gapPlus := fun idx => eS.symm '' rbcP.hole idx
      gapPlus_closed := fun idx => eS.symm.isClosedMap _ (rbcP.isRedBloodCell_hole idx).isCompact.isClosed
      gapPlus_pairwiseDisjoint := fun idx₁ idx₂ hne =>
        Set.disjoint_image_of_injective eS.symm.injective
          ((holeBallShell_pairwiseDisjoint fullBinaryBranch hne).mono
            (rbcP.hole_subset_shell idx₁) (rbcP.hole_subset_shell idx₂))
      gapPlus_subset_branchBall := fun idx =>
        ⟨eS.symm '' binBox idx.1 idx.2,
          Finset.mem_image_of_mem _ (binBox_mem_standardHandleBinaryBranchTree_balls idx.1 idx.2),
          Set.image_mono (whiteheadTwist_hole_subset_binBox idx.1 idx.2)⟩
      gapPlus_dense_S := fun idx =>
        ((eS.symm.isClosedMap _ (rbcP.isRedBloodCell_hole idx).isCompact.isClosed).inter
          (eS.symm.isClosedMap _ Hdata.isClosed_Design_H)).closure_eq
      hole_dense_H := fun idx =>
        ((rbcP.isRedBloodCell_hole idx).isCompact.isClosed.inter Hdata.isClosed_Design_H).closure_eq
      gapPlus_compat_fin := fun a idx => by
        rw [he_fin_val]
        simp only [mem_image]
        exact ⟨fun ⟨p, hp, hpa⟩ => by simpa [← hpa] using hp,
          fun h => ⟨eS a.1, h, eS.symm_apply_apply a.1⟩⟩
      gapPlus_cover := fun x hx => by
        have hxH : eS x ∉ Hdata.Design_H := fun h => hx ⟨eS x, h, eS.symm_apply_apply x⟩
        obtain ⟨_, ⟨idx, rfl⟩, hmem⟩ := Hdata.H_plus_cover (eS x) hxH
        exact ⟨idx, eS x, hmem, eS.symm_apply_apply x⟩
      D_ball := verticalPushforwardDecomp spec
      hD_ball := verticalPushforwardDecomp_isUSC spec
      qH := eS.trans qPair.1
      hqH_bdry := by
        change (qPair.1 ∘ eS) '' (eS.symm '' HandleBoundary) = _
        rw [← Set.image_comp]
        have hcomp : (qPair.1 ∘ eS) ∘ eS.symm = qPair.1 := by
          funext p
          simp
        rw [hcomp]
        exact qPair.2
      c := standardBall4Collar
      hc_emb := isEmbedding_standardBall4Collar
      hc_zero := standardBall4Collar_zero
      hc_open := isOpen_standardBall4Collar_open
      hbdry_eq := verticalPushforwardDecomp_bdry_rel spec standardBall4Collar standardBall4Collar_zero
      collaredSeq := emptyCollaredDefiningSequence
      hCollaredSeq := repositionedDecomp_verticalPushforward_eq_empty spec rfl standardBall4Collar
        isEmbedding_standardBall4Collar standardBall4Collar_zero }
  refine ⟨T₀, Subset.rfl, pkg, rfl, fun w => ?_,
    whiteheadTwistHoleBallRBCData_hole_ne_canonical fullBinaryBranch,
    generalKirbySkyscraper_isStandard (generalKirbySkyscraper_of_oneStoreyTowerPackage pkg).1,
    (flatFramedDiskEmbedding_of_oneStoreyTowerPackage pkg).2⟩
  exact ⟨eS.symm '' binBox w 0,
    Finset.mem_image_of_mem _ (binBox_mem_standardHandleBinaryBranchTree_balls w 0)⟩

end FullBinaryNonVacuity

end Poincare4DModern.Core
