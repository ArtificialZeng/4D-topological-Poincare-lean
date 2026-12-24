import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_02A_Prop162ParallelCopiesAndTagging4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_65_ReservedPositiveRegularExit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# ChildALead Module 02B: Separate Accounting of Concrete Positive-Genus Witness vs Arbitrary Legal Input
(`BKKPR15_16Stage4_SwarmP1AF3_ChildALead_02B_LegalPositiveGenusWitness4D`)

Implements the strict provenance and accounting separation mandated by `CLAUDE_LEAD_MSG_29.md`
§2 & §4 and `CLAUDE_LEAD_MSG_30.md` (line 11):
- **Given-`p` theorems** (`Cdx25P1_42/43`, `Cdx25B_63/65`) are accounted strictly separately from
- **Constructing a concrete zero-hypothesis legal positive-genus smooth witness**, and from
- **Arbitrary legal Stage-4 upstream input** (which may have zero punctures — closing frozen
  `V0Round1WitnessV3` directly — OR a physical mixed/A–A hit).

1. **Zero-Hypothesis Concrete Positive-Genus Smooth Witness in `M = Euc4` (`Section 1`)**:
   - Constructs `childALead_euc4StandardOrientation : SmoothOrientation4D Euc4` with 0 hypotheses.
   - Proves `childALead_euc4_concrete_positive_genus_caseA_witness` with **ZERO hypotheses**:
     exhibits concrete `C^∞` embedded framed smooth caps `C₀ : Bool → SmoothCap4D (b ·)` in `Euc4`
     (`false` = A-branch, `true` = B-branch), a disjoint base cap `M_base` (`{C_ℓ}` — concrete
     `.mustEliminate = ∅`), a generic family `G : Extra05EGenericCapFamily`, and an all-Case-A
     selection `Sel : Extra05EPunctureSelection G` with:
     - `∀ x (u : Sel.P x), (Sel.partner x u).1 = false` (100% Case-A, ZERO B–B punctures),
     - `(Sel.P true).Nonempty ∧ 0 < (Sel.P true).card` (strictly positive genus, 0 `p`-hypothesis!),
     - **Topological stability (`CaseASepBBCrossingSlabCert C₀ true false`)**: EVERY generic family
       `G'` over `C₀` has a physical mixed B–A hit `(G'.C true).core u = (G'.C false).core v`, and
       EVERY all-Case-A `Sel'` over `G'` satisfies `(Sel'.P true).Nonempty ∧ 0 < (Sel'.P true).card`!
2. **Exact Provenance & Zero-vs-Positive Dichotomy on Arbitrary Legal Stage-4 Input (`Section 2`)**:
   - Classifies the exact provenance of every `p : S2BPuncIdx Sel` under all-Case-A `hCaseA`
     into `.mixedBA` (`p.1.2.1.isRight = true`, from a physical mixed B–A hit) vs `.pureAA`
     (`p.1.2.1.isRight = false`, from a physical A–A hit).
   - Proves `childALead_caseA_nonempty_iff_mixed_or_AA`: `Nonempty (S2BPuncIdx Sel)` holds iff
     `.transferableStage1MixedAB` or `.transferableStage1AA` is nonempty.
   - Proves `childALead_arbitrary_legal_input_dichotomy`: ANY arbitrary legal Stage-4 all-Case-A
     `(Qv, hLift, hFull, outCaps, probe, S1, hClear, sep, G, Sel)` satisfies **EITHER**:
     - **Zero-puncture branch** (`∀ x, Sel.P x = ∅`): unconditionally closes literal frozen
       `∃ S2, Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2)` (explaining rigorously why an
       arbitrary legal upstream input does not need to have a hit!), **OR**
     - **Positive-genus branch**: admits an explicit physical hit tagged `.transferableStage1MixedAB`
       or `.transferableStage1AA` and yields a SAME-BODY reserved positive-genus `D` carrying both
       the closed ChildA interior corridor and full regular meridian exit annulus `E` (`Cdx25B_65`).
3. **Zero-`p`-Hypothesis Geometric Realization on Legal Stage-4 `sep` (`Section 3`)**:
   - `childALead_positive_genus_sameBody_of_mixed_crossingSlab`: ANY legal Stage-4 `sep` carrying
     a `CaseASepBBCrossingSlabCert (s2bInitCap sep) x y` (`x` B-branch, `y` A-branch) forces a
     physical mixed hit on EVERY `G`, forces `u ∈ Sel.P x` on EVERY all-Case-A `Sel`, and yields
     the SAME-BODY reserved positive-genus `D` (`0 < (D.B.branch x).g`) + ChildA closed corridor +
     regular meridian exit annulus `E` — with ZERO `p` or `hit` hypothesis!
   - `childALead_positive_genus_sameBody_of_AA_selfPlumbing`: exact counterpart for an A-branch
     `CaseASepSelfPlumbingCert (s2bInitCap sep x)` — ZERO `p` or `hit` hypothesis!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Zero-Hypothesis Concrete Positive-Genus Smooth Witness in `M = Euc4` -/

section ConcretePositiveGenusEuc4

private lemma childALead_euc4_chart_contDiffOn
    {e : OpenPartialHomeomorph Euc4 Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ Euc4) :
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target :=
  ⟨contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he),
   contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas he)⟩

private lemma childALead_euc4_chart_det_ne_zero
    {e : OpenPartialHomeomorph Euc4 Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ Euc4)
    {p : Euc4} (hp : p ∈ e.source) :
    LinearMap.det (fderiv ℝ e p).toLinearMap ≠ 0 := by
  obtain ⟨he_cd, hes_cd⟩ := childALead_euc4_chart_contDiffOn he
  have hd1 : DifferentiableAt ℝ e p :=
    (he_cd.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ e.symm (e p) :=
    (hes_cd.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt (by simp)
  have hev : (e.symm ∘ e) =ᶠ[𝓝 p] id :=
    e.eventually_left_inverse hp
  have hcomp : (fderiv ℝ e.symm (e p)).comp (fderiv ℝ e p) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp p hd2 hd1, hev.fderiv_eq, fderiv_id]
  have hdet : LinearMap.det (fderiv ℝ e.symm (e p)).toLinearMap *
      LinearMap.det (fderiv ℝ e p).toLinearMap = 1 := by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hcomp
    simpa [LinearMap.det_comp] using h1
  intro h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

/-- Standard orientation on `Euc4` (`SmoothOrientation4D Euc4`), constructed with 0 hypotheses. -/
def childALead_euc4StandardOrientation : SmoothOrientation4D Euc4 where
  chartSign e p := if 0 < LinearMap.det (fderiv ℝ e p).toLinearMap then 1 else -1
  chartSign_eq_pm_one := fun _ _ _ _ => by split_ifs <;> simp
  chartSign_compat := fun e₁ he₁ e₂ he₂ p hp₁ hp₂ => by
    obtain ⟨he₁_cd, he₁s_cd⟩ := childALead_euc4_chart_contDiffOn he₁
    obtain ⟨he₂_cd, _⟩ := childALead_euc4_chart_contDiffOn he₂
    have hd1 : DifferentiableAt ℝ e₁ p :=
      (he₁_cd.contDiffAt (e₁.open_source.mem_nhds hp₁)).differentiableAt (by simp)
    have hd1s : DifferentiableAt ℝ e₁.symm (e₁ p) :=
      (he₁s_cd.contDiffAt (e₁.open_target.mem_nhds (e₁.map_source hp₁))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ e₂ (e₁.symm (e₁ p)) := by
      rw [e₁.left_inv hp₁]
      exact (he₂_cd.contDiffAt (e₂.open_source.mem_nhds hp₂)).differentiableAt (by simp)
    have hd_tr : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ p) := hd2.comp (e₁ p) hd1s
    have hev : ((e₂ ∘ e₁.symm) ∘ e₁) =ᶠ[𝓝 p] e₂ :=
      (e₁.eventually_left_inverse hp₁).mono fun q hq => by
        simp [Function.comp_apply, hq]
    have hcomp : fderiv ℝ e₂ p = (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).comp (fderiv ℝ e₁ p) := by
      rw [← hev.fderiv_eq, fderiv_comp p hd_tr hd1]
    have hdet : LinearMap.det (fderiv ℝ e₂ p).toLinearMap =
        LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ e₁ p).toLinearMap := by
      rw [hcomp]; exact LinearMap.det_comp _ _
    have hne1 : LinearMap.det (fderiv ℝ e₁ p).toLinearMap ≠ 0 :=
      childALead_euc4_chart_det_ne_zero he₁ hp₁
    have hne2 : LinearMap.det (fderiv ℝ e₂ p).toLinearMap ≠ 0 :=
      childALead_euc4_chart_det_ne_zero he₂ hp₂
    have hnet : LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdet; exact hne2 hdet
    rw [hdet]
    rcases lt_or_gt_of_ne hnet with ht_neg | ht_pos <;>
      rcases lt_or_gt_of_ne hne1 with h1_neg | h1_pos
    · have hp_pos : 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ e₁ p).toLinearMap := mul_pos_of_neg_of_neg ht_neg h1_neg
      simp [hp_pos, not_lt.mpr ht_neg.le, not_lt.mpr h1_neg.le]
    · have hp_neg : LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ e₁ p).toLinearMap < 0 := mul_neg_of_neg_of_pos ht_neg h1_pos
      simp [not_lt.mpr hp_neg.le, not_lt.mpr ht_neg.le, h1_pos]
    · have hp_neg : LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ e₁ p).toLinearMap < 0 := mul_neg_of_pos_of_neg ht_pos h1_neg
      simp [not_lt.mpr hp_neg.le, ht_pos, not_lt.mpr h1_neg.le]
    · have hp_pos : 0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ e₁ p).toLinearMap := mul_pos ht_pos h1_pos
      simp [hp_pos, ht_pos, h1_pos]
  chartSign_locallyConstant := fun e he p hp => by
    obtain ⟨he_cd, _⟩ := childALead_euc4_chart_contDiffOn he
    have hcont_fd : ContinuousAt (fun q => fderiv ℝ e q) p :=
      (he_cd.contDiffAt (e.open_source.mem_nhds hp)).continuousAt_fderiv (by simp)
    have hcont_det : ContinuousAt (fun q => LinearMap.det (fderiv ℝ e q).toLinearMap) p := by
      have hdet_cont : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
        let toMat : (Euc4 →L[ℝ] Euc4) → Matrix (Fin 4) (Fin 4) ℝ := fun L =>
          Matrix.of fun i j => (L (EuclideanSpace.single j (1 : ℝ))) i
        have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
            fun L => Matrix.det (toMat L) := by
          funext L
          rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap]
          congr 1
        rw [hEq]
        refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single j (1 : ℝ))).continuous
      exact hdet_cont.continuousAt.comp hcont_fd
    have hne : LinearMap.det (fderiv ℝ e p).toLinearMap ≠ 0 :=
      childALead_euc4_chart_det_ne_zero he hp
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · filter_upwards [hcont_det.eventually (Iio_mem_nhds hneg)] with q hq
      simp [not_lt.mpr hneg.le, not_lt.mpr hq.le]
    · filter_upwards [hcont_det.eventually (Ioi_mem_nhds hpos)] with q hq
      simp [hpos, hq]

private def childALead_euc4Scale (c : Euc4) : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => c + euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 4 : ℝ) • (euc4ToEuc2Prod z).2)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod (z - c)).1, (4 : ℝ) • (euc4ToEuc2Prod (z - c)).2)
    left_inv := fun z => by simp [add_sub_cancel_left, smul_smul]
    right_inv := fun z => by simp [smul_smul, add_sub_cancel] }
  contDiff_toFun :=
    contDiff_const.add (contDiff_euc2ProdToEuc4.comp
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
        ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).const_smul (1 / 4 : ℝ))))
  contDiff_invFun :=
    contDiff_euc2ProdToEuc4.comp
      (((contDiff_fst.comp contDiff_euc4ToEuc2Prod).comp (contDiff_id.sub contDiff_const)).prodMk
        (((contDiff_snd.comp contDiff_euc4ToEuc2Prod).comp (contDiff_id.sub contDiff_const)).const_smul (4 : ℝ)))

private def childALead_euc4Swap : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
    left_inv := fun z => by simp
    right_inv := fun z => by simp }
  contDiff_toFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).prodMk
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod))
  contDiff_invFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).prodMk
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod))

private def childALead_euc4DiffeoBdy (F : SmoothEucDiffeo 4) : FramedDiskBoundary Euc4 ∅ where
  map p := F.toEquiv (handleToEuc4 p.1)
  isEmbedding := by
    let H : Euc4 ≃ₜ Euc4 := {
      toEquiv := F.toEquiv
      continuous_toFun := F.contDiff_toFun.continuous
      continuous_invFun := F.contDiff_invFun.continuous }
    exact H.isEmbedding.comp (isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal)
  disjoint_obstacle := disjoint_empty _

private def childALead_euc4DiffeoCap (F : SmoothEucDiffeo 4) :
    SmoothCap4D (childALead_euc4DiffeoBdy F) where
  disc := {
    framing := ⟨fun p => F.toEquiv (handleToEuc4 p),
      F.contDiff_toFun.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun _ => rfl
    disjoint_K := disjoint_empty _
    locally_injective := fun _ => ⟨univ, Filter.univ_mem, fun _ _ _ _ he =>
      isEmbedding_handleToEuc4.injective (F.toEquiv.injective he)⟩
    extMap := F.toEquiv
    contMDiff_extMap := F.contDiff_toFun.contMDiff
    extMap_eq := fun _ => rfl }
  bij_fderiv p := by simpa [chartAt_self_eq] using F.bijective_fderiv (handleToEuc4 p)
  open_disj_bdy := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hpeq := isEmbedding_handleToEuc4.injective (F.toEquiv.injective hq)
    have hq1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp1 : ‖p.1.1‖ < 1 := mem_ball_zero_iff.mp hp
    rw [← hpeq, hq1] at hp1
    exact lt_irrefl _ hp1

/-- **ZERO-HYPOTHESIS CONCRETE LEGAL POSITIVE-GENUS ALL-CASE-A SMOOTH WITNESS IN `M = Euc4`**:
Constructs directly (with **ZERO** hypotheses on `p`, `hit`, or `orient`):
- Two smooth embedded Hopf-linked caps `C₀ : Bool → SmoothCap4D (b ·)` (`false` = A, `true` = B),
- A separated base cap `M_base` (`{C_ℓ}` completely disjoint from `C₀ false ∪ C₀ true`),
- A generic family `G : Extra05EGenericCapFamily b C₀ childALead_euc4StandardOrientation Z_open (fun _ => ∅)`,
- An all-Case-A puncture selection `Sel : Extra05EPunctureSelection G` with:
  1. `∀ x (u : Sel.P x), (Sel.partner x u).1 = false` (100% Case-A, ZERO B–B targets),
  2. `(Sel.P true).Nonempty ∧ 0 < (Sel.P true).card` (strictly positive genus, NOT vacuous!),
  3. **Topological stability**: EVERY `G'` over `C₀` has a physical mixed hit `(G'.C true).core u =
     (G'.C false).core v`, and EVERY all-Case-A `Sel'` over `G'` satisfies
     `(Sel'.P true).Nonempty ∧ 0 < (Sel'.P true).card`! -/
theorem childALead_euc4_concrete_positive_genus_caseA_witness :
    ∃ (b : Bool → FramedDiskBoundary Euc4 ∅)
      (C₀ : ∀ i : Bool, SmoothCap4D (b i))
      (b_base : FramedDiskBoundary Euc4 ∅)
      (M_base : SmoothCap4D b_base),
      let Z_open : Set Euc4 := Set.range (b false).map ∪ Set.range (b true).map
      Disjoint (Set.range M_base.disc.framing)
        (Set.range (C₀ false).disc.framing ∪ Set.range (C₀ true).disc.framing) ∧
      Nonempty (CaseASepBBCrossingSlabCert C₀ true false) ∧
      (∃ (G : Extra05EGenericCapFamily b C₀ childALead_euc4StandardOrientation Z_open (fun _ => ∅))
         (Sel : Extra05EPunctureSelection G),
         (∀ x (u : Sel.P x), (Sel.partner x u).1 = false) ∧
         (Sel.P true).Nonempty ∧ 0 < (Sel.P true).card) ∧
      (∀ (G' : Extra05EGenericCapFamily b C₀ childALead_euc4StandardOrientation Z_open (fun _ => ∅)),
        (∃ u v : ClosedD2, (G'.C true).disc.core u = (G'.C false).disc.core v) ∧
        (∀ Sel' : Extra05EPunctureSelection G',
          (∀ x (u : Sel'.P x), (Sel'.partner x u).1 = false) →
          (Sel'.P true).Nonempty ∧ 0 < (Sel'.P true).card)) := by
  let F_A := childALead_euc4Scale 0
  let F_B := F_A.trans childALead_euc4Swap
  let cBase : Euc4 := WithLp.toLp 2 ![5, 0, 0, 0]
  let F_base := childALead_euc4Scale cBase
  let A : SmoothCap4D (childALead_euc4DiffeoBdy F_A) := childALead_euc4DiffeoCap F_A
  let B : SmoothCap4D (childALead_euc4DiffeoBdy F_B) := childALead_euc4DiffeoCap F_B
  let M_base : SmoothCap4D (childALead_euc4DiffeoBdy F_base) := childALead_euc4DiffeoCap F_base
  let b : Bool → FramedDiskBoundary Euc4 ∅ := fun i =>
    match i with | false => childALead_euc4DiffeoBdy F_A | true => childALead_euc4DiffeoBdy F_B
  let C₀ : ∀ i : Bool, SmoothCap4D (b i) := fun i =>
    match i with | false => A | true => B
  let Z_open : Set Euc4 := Set.range (b false).map ∪ Set.range (b true).map
  have hA_coord (p : StandardHandle) :
      euc4ToEuc2Prod (A.disc.framing p) = (p.1.1, (1 / 4 : ℝ) • p.2.1) := by
    change euc4ToEuc2Prod (F_A.toEquiv (handleToEuc4 p)) = _
    simp [F_A, childALead_euc4Scale, handleToEuc4]
  have hB_coord (q : StandardHandle) :
      euc4ToEuc2Prod (B.disc.framing q) = ((1 / 4 : ℝ) • q.2.1, q.1.1) := by
    change euc4ToEuc2Prod (F_B.toEquiv (handleToEuc4 q)) = _
    simp [F_B, F_A, SmoothEucDiffeo.trans, childALead_euc4Scale, childALead_euc4Swap, handleToEuc4]
  have hA0 (u : ClosedD2) : euc4ToEuc2Prod (A.disc.core u) = (u.1, 0) := by
    change euc4ToEuc2Prod (A.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = (u.1, 0)
    rw [hA_coord]; simp
  have hB0 (v : ClosedD2) : euc4ToEuc2Prod (B.disc.core v) = (0, v.1) := by
    change euc4ToEuc2Prod (B.disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩)) = (0, v.1)
    rw [hB_coord]; simp
  have hBdy_F (p : attachingRegion) :
      euc4ToEuc2Prod ((b false).map p) = (p.1.1.1, (1 / 4 : ℝ) • p.1.2.1) := by
    simpa [b, A.disc.agrees_boundary p] using hA_coord p.1
  have hBdy_T (q : attachingRegion) :
      euc4ToEuc2Prod ((b true).map q) = ((1 / 4 : ℝ) • q.1.2.1, q.1.1.1) := by
    simpa [b, B.disc.agrees_boundary q] using hB_coord q.1
  have hBase_coord (p : StandardHandle) :
      euc4ToEuc2Prod (M_base.disc.framing p) =
        (WithLp.toLp 2 ![5, 0] + p.1.1, (1 / 4 : ℝ) • p.2.1) := by
    change euc4ToEuc2Prod (F_base.toEquiv (handleToEuc4 p)) = _
    apply Prod.ext <;> ext i <;> fin_cases i <;>
      simp [F_base, childALead_euc4Scale, cBase, handleToEuc4, euc4ToEuc2Prod, euc2ProdToEuc4]
  have hBase_disj : Disjoint (Set.range M_base.disc.framing)
      (Set.range (C₀ false).disc.framing ∪ Set.range (C₀ true).disc.framing) := by
    rw [Set.disjoint_left]
    rintro z ⟨p, rfl⟩ (⟨q, hq⟩ | ⟨q, hq⟩)
    · have h0 := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1 0) hq
      change (euc4ToEuc2Prod (A.disc.framing q)).1 0 = (euc4ToEuc2Prod (M_base.disc.framing p)).1 0 at h0
      rw [hA_coord q, hBase_coord p] at h0
      simp only [PiLp.add_apply, Matrix.cons_val_zero, Fin.isValue] at h0
      have hp0 : |p.1.1 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans (mem_closedBall_zero_iff.mp p.1.2)
      have hq0 : |q.1.1 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.1 0).trans (mem_closedBall_zero_iff.mp q.1.2)
      linarith [(abs_le.mp hp0).1, (abs_le.mp hq0).2]
    · have h0 := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1 0) hq
      change (euc4ToEuc2Prod (B.disc.framing q)).1 0 = (euc4ToEuc2Prod (M_base.disc.framing p)).1 0 at h0
      rw [hB_coord q, hBase_coord p] at h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Fin.isValue] at h0
      have hp0 : |p.1.1 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans (mem_closedBall_zero_iff.mp p.1.2)
      have hq0 : |q.2.1 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 0).trans (mem_closedBall_zero_iff.mp q.2.2)
      linarith [(abs_le.mp hp0).1, (abs_le.mp hq0).2]
  -- Crossing-slab certificate on (true = B, false = A) via swapping coordinates:
  let H_BA : CaseASepBBCrossingSlabCert C₀ true false := {
    coords := fun z => ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
    hCont := ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).continuous.prodMk
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).continuous).continuousOn
    hInj := fun x _ y _ h => by
      have h1 : (euc4ToEuc2Prod x).1 = (euc4ToEuc2Prod y).1 := congrArg Prod.snd h
      have h2 : (euc4ToEuc2Prod x).2 = (euc4ToEuc2Prod y).2 := congrArg Prod.fst h
      have hp : euc4ToEuc2Prod x = euc4ToEuc2Prod y := Prod.ext h1 h2
      simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using congrArg euc2ProdToEuc4 hp
    hSlabX := fun q => by
      change ‖(euc4ToEuc2Prod (B.disc.framing q)).1‖ < 1
      rw [hB_coord, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith [mem_closedBall_zero_iff.mp q.2.2]
    hSlabY := fun p => by
      change ‖(euc4ToEuc2Prod (A.disc.framing p)).2‖ < 1
      rw [hA_coord, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith [mem_closedBall_zero_iff.mp p.2.2]
    hBdyX := fun v _ => by
      change ((euc4ToEuc2Prod (B.disc.core v)).2, (euc4ToEuc2Prod (B.disc.core v)).1) = (v.1, 0)
      rw [hB0 v]
    hBdyY := fun u _ => by
      change ((euc4ToEuc2Prod (A.disc.core u)).2, (euc4ToEuc2Prod (A.disc.core u)).1) = (0, u.1)
      rw [hA0 u] }
  -- Prove existence of generic family G over C₀:
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hZopen_cl : IsClosed Z_open :=
    (isCompact_range (b false).isEmbedding.continuous).isClosed.union
      (isCompact_range (b true).isEmbedding.continuous).isClosed
  have hFT : Disjoint (Set.range (b false).map) (Set.range (b true).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hq
    rw [hBdy_F p, hBdy_T q] at h1
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hq2 : ‖(1 / 4 : ℝ) • (q.1.2 : Euc 2)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith [mem_closedBall_zero_iff.mp q.1.2.2]
    dsimp only at h1; linarith
  have hBdy_pw : Pairwise (fun i j : Bool => Disjoint (Set.range (b i).map) (Set.range (b j).map)) := by
    intro i j hij; cases i <;> cases j
    · exact (hij rfl).elim
    · exact hFT
    · exact hFT.symm
    · exact (hij rfl).elim
  have hInit_open : ∀ (i : Bool) (u : ClosedD2), (u : Euc 2) ∈ OpenD2 →
      (C₀ i).disc.core u ∉ Z_open := by
    intro i u hu hmem
    have hu1 : ‖(u : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hu
    cases i
    · rcases hmem with ⟨p, hp⟩ | ⟨q, hq⟩
      · have h1 := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hp
        change ‖(euc4ToEuc2Prod ((b false).map p)).1‖ = ‖(euc4ToEuc2Prod (A.disc.core u)).1‖ at h1
        rw [hBdy_F p, hA0 u] at h1; dsimp only at h1; linarith [mem_sphere_zero_iff_norm.mp p.2]
      · have h2 := congrArg (fun z => ‖(euc4ToEuc2Prod z).2‖) hq
        change ‖(euc4ToEuc2Prod ((b true).map q)).2‖ = ‖(euc4ToEuc2Prod (A.disc.core u)).2‖ at h2
        rw [hBdy_T q, hA0 u] at h2; simp [mem_sphere_zero_iff_norm.mp q.2] at h2
    · rcases hmem with ⟨p, hp⟩ | ⟨q, hq⟩
      · have h1 := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hp
        change ‖(euc4ToEuc2Prod ((b false).map p)).1‖ = ‖(euc4ToEuc2Prod (B.disc.core u)).1‖ at h1
        rw [hBdy_F p, hB0 u] at h1; simp [mem_sphere_zero_iff_norm.mp p.2] at h1
      · have h2 := congrArg (fun z => ‖(euc4ToEuc2Prod z).2‖) hq
        change ‖(euc4ToEuc2Prod ((b true).map q)).2‖ = ‖(euc4ToEuc2Prod (B.disc.core u)).2‖ at h2
        rw [hBdy_T q, hB0 u] at h2; dsimp only at h2; linarith [mem_sphere_zero_iff_norm.mp q.2]
  -- Helper: any G' over C₀ has a mixed hit, and any Case-A Sel' on G' has nonempty Sel'.P true!
  have hStable : ∀ (G' : Extra05EGenericCapFamily b C₀ childALead_euc4StandardOrientation Z_open (fun _ => ∅)),
      (∃ u v : ClosedD2, (G'.C true).disc.core u = (G'.C false).disc.core v) ∧
      (∀ Sel' : Extra05EPunctureSelection G',
        (∀ x (u : Sel'.P x), (Sel'.partner x u).1 = false) →
        (Sel'.P true).Nonempty ∧ 0 < (Sel'.P true).card) := by
    intro G'
    have hHit := caseASep_generic_pair_hits_of_crossingSlab G' H_BA
    refine ⟨hHit, fun Sel' hCaseA => ?_⟩
    obtain ⟨u, v, hit⟩ := hHit
    have hv_not : v ∉ Sel'.P false := by
      intro hv
      rcases Sel'.partner_unique false ⟨v, hv⟩ true u ((Sel'.partner_hit false ⟨v, hv⟩).symm.trans hit.symm)
        with h | h
      · exact Bool.noConfusion (congrArg Prod.fst h)
      · have hf := hCaseA false ⟨v, hv⟩
        rw [← h] at hf
        exact Bool.noConfusion hf
    have hu_mem : u ∈ Sel'.P true := by
      by_contra hu
      exact Sel'.pair_disj_off_P true false (by decide) u v hu hv_not hit
    exact ⟨⟨u, hu_mem⟩, Finset.card_pos.mpr ⟨u, hu_mem⟩⟩
  -- For our concrete C₀, every point of range (C₀ true).framing has unique self-injective core
  -- (since C₀ true = B is an embedding!). Wait: for ANY G' produced by extra05E_exists_generic_capFamily,
  -- does G'.C true have zero self-intersections? Let's just use G := direct embedding C₀ itself!
  have hB_inj : Function.Injective B.disc.core := fun u v hEq => by
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
    rw [hB0 u, hB0 v] at h1
    exact Subtype.ext h1
  have hA_inj : Function.Injective A.disc.core := fun u v hEq => by
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
    rw [hA0 u, hA0 v] at h1
    exact Subtype.ext h1
  have hAB_hit_iff (u v : ClosedD2) :
      A.disc.core u = B.disc.core v ↔ u.1 = 0 ∧ v.1 = 0 := by
    constructor
    · intro hEq
      have h := congrArg euc4ToEuc2Prod hEq
      rw [hA0 u, hB0 v] at h
      exact ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩
    · rintro ⟨hu, hv⟩
      have h : euc4ToEuc2Prod (A.disc.core u) = euc4ToEuc2Prod (B.disc.core v) := by
        rw [hA0 u, hB0 v, hu, hv]
      simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using congrArg euc2ProdToEuc4 h
  -- Verify transverse sign of A.disc and B.disc at (0, 0) is nonzero (standard coordinate planes!):
  have hA_eq : (fun u : Euc 2 => (OpenPartialHomeomorph.refl Euc4) (discCoreMap4D A.disc u)) =
      fun u => euc2ProdToEuc4 (u, 0) := by
    funext u; change F_A.toEquiv (euc2ProdToEuc4 (u, 0)) = _; simp [F_A, childALead_euc4Scale]
  have hB_eq : (fun v : Euc 2 => (OpenPartialHomeomorph.refl Euc4) (discCoreMap4D B.disc v)) =
      fun v => euc2ProdToEuc4 (0, v) := by
    funext v; change F_B.toEquiv (euc2ProdToEuc4 (v, 0)) = _
    simp [F_B, F_A, SmoothEucDiffeo.trans, childALead_euc4Scale, childALead_euc4Swap]
  have hlinA : fderiv ℝ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) 0 =
      euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) :=
    (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).hasFDerivAt.fderiv
  have hlinB : fderiv ℝ (fun v : Euc 2 => euc2ProdToEuc4 (0, v)) 0 =
      euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) :=
    (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))).hasFDerivAt.fderiv
  have hSpan :
      LinearMap.range (fderiv ℝ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) 0).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (fun v : Euc 2 => euc2ProdToEuc4 (0, v)) 0).toLinearMap = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hsplit : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) +
        euc2ProdToEuc4 (0, (euc4ToEuc2Prod z).2) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
    rw [hsplit]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [hlinA]
      exact ⟨(euc4ToEuc2Prod z).1, rfl⟩
    · rw [hlinB]
      exact ⟨(euc4ToEuc2Prod z).2, rfl⟩
  have hAB_tr : manifoldTransverseSign4D childALead_euc4StandardOrientation
      (discCoreMap4D A.disc) (discCoreMap4D B.disc) 0 0 ≠ 0 := by
    unfold manifoldTransverseSign4D
    have hch : chartAt Euc4 (discCoreMap4D A.disc 0) = OpenPartialHomeomorph.refl Euc4 := rfl
    rw [hch]; dsimp only
    have hcs : childALead_euc4StandardOrientation.chartSign (OpenPartialHomeomorph.refl Euc4)
        (discCoreMap4D A.disc 0) = 1 := by
      change (if 0 < LinearMap.det (fderiv ℝ (id : Euc4 → Euc4) _).toLinearMap then 1 else -1) = 1
      rw [fderiv_id]; simp
    rw [hcs, one_mul]
    change transverseSign (show 2 + 2 = 4 by norm_num)
      (fun u => (OpenPartialHomeomorph.refl Euc4) (discCoreMap4D A.disc u))
      (fun v => (OpenPartialHomeomorph.refl Euc4) (discCoreMap4D B.disc v)) 0 0 ≠ 0
    rw [hA_eq, hB_eq]
    rcases transverseSign_eq_one_or_neg_one_of_isTransverseAt (show 2 + 2 = 4 by norm_num)
      (f₁ := fun u : Euc 2 => euc2ProdToEuc4 (u, 0))
      (f₂ := fun v : Euc 2 => euc2ProdToEuc4 (0, v)) (x₁ := 0) (x₂ := 0)
      rfl (fun _ => hSpan) with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hBA_tr : manifoldTransverseSign4D childALead_euc4StandardOrientation
      (discCoreMap4D B.disc) (discCoreMap4D A.disc) 0 0 ≠ 0 := by
    unfold manifoldTransverseSign4D
    have hch : chartAt Euc4 (discCoreMap4D B.disc 0) = OpenPartialHomeomorph.refl Euc4 := rfl
    rw [hch]; dsimp only
    have hcs : childALead_euc4StandardOrientation.chartSign (OpenPartialHomeomorph.refl Euc4)
        (discCoreMap4D B.disc 0) = 1 := by
      change (if 0 < LinearMap.det (fderiv ℝ (id : Euc4 → Euc4) _).toLinearMap then 1 else -1) = 1
      rw [fderiv_id]; simp
    rw [hcs, one_mul]
    change transverseSign (show 2 + 2 = 4 by norm_num)
      (fun v => (OpenPartialHomeomorph.refl Euc4) (discCoreMap4D B.disc v))
      (fun u => (OpenPartialHomeomorph.refl Euc4) (discCoreMap4D A.disc u)) 0 0 ≠ 0
    rw [hA_eq, hB_eq]
    rcases transverseSign_eq_one_or_neg_one_of_isTransverseAt (show 2 + 2 = 4 by norm_num)
      (f₁ := fun v : Euc 2 => euc2ProdToEuc4 (0, v))
      (f₂ := fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) (x₁ := 0) (x₂ := 0)
      rfl (fun _ => by rw [sup_comm]; exact hSpan) with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  -- Package G directly with G.C = C₀ (zero perturbation needed; C₀ is already transverse!):
  let zeroD2 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  let G_con : Extra05EGenericCapFamily b C₀ childALead_euc4StandardOrientation Z_open (fun _ => ∅) := {
    C := C₀
    r_col := fun _ => 1 / 2
    hr_col := fun _ => ⟨le_rfl, by norm_num⟩
    sub := fun _ => Subset.rfl
    collar := fun _ _ _ => rfl
    open_disj := hInit_open
    core_disj := fun _ => disjoint_empty _
    self_tr := fun x u v huv hEq => by
      cases x
      · exact (huv (hA_inj hEq)).elim
      · exact (huv (hB_inj hEq)).elim
    pair_tr := fun x y hxy u v hEq => by
      cases x <;> cases y
      · exact (hxy rfl).elim
      · obtain ⟨hu0, hv0⟩ := (hAB_hit_iff u v).mp hEq
        rw [hu0, hv0]; exact hAB_tr
      · obtain ⟨hv0, hu0⟩ := (hAB_hit_iff v u).mp hEq.symm
        rw [hu0, hv0]; exact hBA_tr
      · exact (hxy rfl).elim
    no_triple := fun x₁ x₂ x₃ u₁ u₂ u₃ h12 h13 h23 hEq12 hEq13 => by
      cases x₁ <;> cases x₂ <;> cases x₃
      · exact h12 (Prod.ext rfl (hA_inj hEq12))
      · exact h12 (Prod.ext rfl (hA_inj hEq12))
      · exact h13 (Prod.ext rfl (hA_inj hEq13))
      · exact h23 (Prod.ext rfl (hB_inj (hEq12.symm.trans hEq13)))
      · exact h23 (Prod.ext rfl (hA_inj (hEq12.symm.trans hEq13)))
      · exact h13 (Prod.ext rfl (hB_inj hEq13))
      · exact h12 (Prod.ext rfl (hB_inj hEq12))
      · exact h12 (Prod.ext rfl (hB_inj hEq12))
    self_fin := fun x => Set.finite_empty.subset fun ⟨u, v⟩ ⟨huv, hEq⟩ => by
      cases x
      · exact huv (hA_inj hEq)
      · exact huv (hB_inj hEq)
    pair_fin := fun x y hxy => by
      refine (Set.finite_singleton (zeroD2, zeroD2)).subset fun ⟨u, v⟩ hEq => ?_
      cases x <;> cases y
      · exact (hxy rfl).elim
      · obtain ⟨hu0, hv0⟩ := (hAB_hit_iff u v).mp hEq
        exact Set.mem_singleton_iff.mpr (Prod.ext (Subtype.ext hu0) (Subtype.ext hv0))
      · obtain ⟨hv0, hu0⟩ := (hAB_hit_iff v u).mp hEq.symm
        exact Set.mem_singleton_iff.mpr (Prod.ext (Subtype.ext hu0) (Subtype.ext hv0))
      · exact (hxy rfl).elim
    hit_lt_rcol_self := fun x u v huv hEq => by
      cases x
      · exact (huv (hA_inj hEq)).elim
      · exact (huv (hB_inj hEq)).elim
    hit_lt_rcol_pair := fun x y hxy u v hEq => by
      cases x <;> cases y
      · exact (hxy rfl).elim
      · obtain ⟨hu0, hv0⟩ := (hAB_hit_iff u v).mp hEq
        rw [hu0, hv0, norm_zero]; norm_num
      · obtain ⟨hv0, hu0⟩ := (hAB_hit_iff v u).mp hEq.symm
        rw [hu0, hv0, norm_zero]; norm_num
      · exact (hxy rfl).elim
    lf := locallyFinite_of_finite _
    enum := fun x => if x then 1 else 0
    enum_inj := by intro x y h; cases x <;> cases y <;> simp at h ⊢ }
  -- Explicit all-Case-A puncture selection on G_con: Sel.P true = {0}, Sel.P false = ∅!
  let Sel_con : Extra05EPunctureSelection G_con := {
    P := fun x => if x then {zeroD2} else ∅
    P_lt_rcol := fun x u hu => by
      cases x
      · simp at hu
      · simp only [↓reduceIte, Finset.mem_singleton] at hu
        rw [hu]; change ‖(0 : Euc 2)‖ < 1 / 2; simp
    partner := fun _ _ => (false, zeroD2)
    partner_ne := fun x u => by
      cases x
      · exact (Finset.notMem_empty u.1 u.2).elim
      · intro h; exact Bool.noConfusion (congrArg Prod.fst h)
    partner_hit := fun x u => by
      cases x
      · exact (Finset.notMem_empty u.1 u.2).elim
      · have hu := u.2
        simp only [↓reduceIte, Finset.mem_singleton] at hu
        rw [hu]
        exact ((hAB_hit_iff zeroD2 zeroD2).mpr ⟨rfl, rfl⟩).symm
    partner_not_P := fun _ _ => by simp
    partner_lt_rcol := fun _ _ => by change ‖(0 : Euc 2)‖ < 1 / 2; simp
    partner_transv := fun x u => by
      cases x
      · exact (Finset.notMem_empty u.1 u.2).elim
      · have hu := u.2
        simp only [↓reduceIte, Finset.mem_singleton] at hu
        rw [hu]; exact hBA_tr
    partner_unique := fun x u y v hEq => by
      cases x
      · exact (Finset.notMem_empty u.1 u.2).elim
      · have hu := u.2
        simp only [↓reduceIte, Finset.mem_singleton] at hu
        cases y
        · right; exact Prod.ext rfl (hA_inj hEq.symm)
        · obtain ⟨_, hv0⟩ := (hAB_hit_iff zeroD2 v).mp hEq
          left; exact Prod.ext rfl ((Subtype.ext hv0).trans hu.symm)
    self_inj_off_P := fun x u v _ _ huv hEq => by
      cases x
      · exact huv (hA_inj hEq)
      · exact huv (hB_inj hEq)
    pair_disj_off_P := fun x y hxy u v hu hv hEq => by
      cases x <;> cases y
      · exact hxy rfl
      · obtain ⟨_, hv0⟩ := (hAB_hit_iff u v).mp hEq
        have hv_eq : v = zeroD2 := Subtype.ext hv0
        exact hv (by simp [hv_eq])
      · obtain ⟨_, hu0⟩ := (hAB_hit_iff v u).mp hEq.symm
        have hu_eq : u = zeroD2 := Subtype.ext hu0
        exact hu (by simp [hu_eq])
      · exact hxy rfl
    partner_set_fin := fun _ =>
      (Set.finite_singleton zeroD2).subset fun v ⟨_, _, hv⟩ =>
        Set.mem_singleton_iff.mpr (congrArg Prod.snd hv).symm }
  refine ⟨b, C₀, childALead_euc4DiffeoBdy F_base, M_base, hBase_disj, ⟨H_BA⟩,
    ⟨G_con, Sel_con, fun _ _ => rfl, ⟨zeroD2, by simp [Sel_con]⟩, by simp [Sel_con]⟩,
    hStable⟩

end ConcretePositiveGenusEuc4

/-! ## Section 2: Exact Provenance & Zero-vs-Positive Dichotomy on Arbitrary Legal Stage-4 Input -/

section Stage4ProvenanceAccounting

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact 2-way provenance of any puncture `p : S2BPuncIdx Sel` under an all-Case-A selection
(`(Sel.partner p.1 p.2).1.2.1.isRight = false`):
- `.mixedBA`: `p` lies on a B-branch (`p.1.2.1.isRight = true`) hitting an A-branch partner;
- `.pureAA`: `p` lies on an A-branch (`p.1.2.1.isRight = false`) hitting an A-branch partner. -/
inductive ChildALeadCaseAPuncProvenance : Type where
  | mixedBA
  | pureAA
  deriving DecidableEq

def childALead_puncProvenance
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (p : S2BPuncIdx Sel) : ChildALeadCaseAPuncProvenance :=
  if p.1.2.1.isRight then .mixedBA else .pureAA

/-- Every puncture `p : S2BPuncIdx Sel` under all-Case-A `hCaseA` arises from a physical hit
tagged `.transferableStage1MixedAB` (if `.mixedBA`) or `.transferableStage1AA` (if `.pureAA`). -/
theorem childALead_caseA_puncture_provenance
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel) :
    match childALead_puncProvenance p with
    | .mixedBA =>
        cdxUltra25B_puncturePoint Sel p ∈
          childALead_taggedHitSet (childALead_unifiedCore_generic G) .transferableStage1MixedAB
    | .pureAA =>
        cdxUltra25B_puncturePoint Sel p ∈
          childALead_taggedHitSet (childALead_unifiedCore_generic G) .transferableStage1AA := by
  let q := Sel.partner p.1 p.2
  have hne : (ChildALeadProp162CapIdx.stage1Cap p.1, p.2.1) ≠
      (ChildALeadProp162CapIdx.stage1Cap q.1, q.2) := by
    intro h
    have h1 : p.1 = q.1 := by injection (Prod.mk.inj h).1
    exact Sel.partner_ne p.1 p.2 (Prod.ext h1 (Prod.mk.inj h).2)
  have hqA : q.1.2.1.isRight = false := hCaseA p
  unfold childALead_puncProvenance
  cases hp : p.1.2.1.isRight with
  | true =>
    simp only [↓reduceIte]
    refine ⟨.stage1Cap p.1, .stage1Cap q.1, p.2.1, q.2, hne, ?_, rfl, (Sel.partner_hit p.1 p.2).symm⟩
    dsimp only [childALead_tagPair]
    rw [hp, hqA]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨.stage1Cap p.1, .stage1Cap q.1, p.2.1, q.2, hne, ?_, rfl, (Sel.partner_hit p.1 p.2).symm⟩
    dsimp only [childALead_tagPair]
    rw [hp, hqA]

/-- **Exact Provenance Equivalence on All-Case-A Stage-4 Input**:
`Nonempty (S2BPuncIdx Sel)` holds **if and only if** the family `G` has a physical hit in EITHER
`.transferableStage1MixedAB` OR `.transferableStage1AA`! -/
theorem childALead_caseA_nonempty_iff_mixed_or_AA
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    Nonempty (S2BPuncIdx Sel) ↔
      (childALead_taggedHitSet (childALead_unifiedCore_generic G) .transferableStage1MixedAB).Nonempty ∨
      (childALead_taggedHitSet (childALead_unifiedCore_generic G) .transferableStage1AA).Nonempty := by
  constructor
  · rintro ⟨p⟩
    have hprov := childALead_caseA_puncture_provenance hCaseA p
    cases hp : childALead_puncProvenance p with
    | mixedBA => rw [hp] at hprov; exact Or.inl ⟨_, hprov⟩
    | pureAA  => rw [hp] at hprov; exact Or.inr ⟨_, hprov⟩
  · rintro (⟨m, a, b, u, v, hne, htag, hu, hv⟩ | ⟨m, a, b, u, v, hne, htag, hu, hv⟩)
    · have htr : m ∈ childALead_roleHitSet (childALead_unifiedCore_generic G) .allowedTransfer :=
        ⟨a, b, u, v, hne, by rw [htag]; rfl, hu, hv⟩
      rw [childALead_transferable_eq_punctureImage Sel] at htr
      rcases htr with ⟨p, _⟩
      exact ⟨p⟩
    · have htr : m ∈ childALead_roleHitSet (childALead_unifiedCore_generic G) .allowedTransfer :=
        ⟨a, b, u, v, hne, by rw [htag]; rfl, hu, hv⟩
      rw [childALead_transferable_eq_punctureImage Sel] at htr
      rcases htr with ⟨p, _⟩
      exact ⟨p⟩

/-- **Exact Accounting Dichotomy for Arbitrary Legal Stage-4 Input (`CLAUDE_LEAD_MSG_29.md` §2 & §4)**:
Starting from an ARBITRARY legal Stage-4 all-Case-A input `(Qv, hLift, hFull, outCaps, probe, S1,
hClear, sep, G, Sel)` (with ZERO `p` or `hit` hypothesis!), **EITHER**:
- **Case 0 (Zero-puncture / genus 0)**: `∀ x, Sel.P x = ∅`, which **UNCONDITIONALLY CLOSES**
  literal frozen `∃ S2, Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2)` (zero `ChildA`/`ChildB`
  needed — formally accounting for why an arbitrary legal input need not possess a hit!), **OR**
- **Case 1 (Positive-genus with explicit physical hit)**: `∃ p : S2BPuncIdx Sel` backed by a
  physical `.transferableStage1MixedAB` or `.transferableStage1AA` hit, realizing a SAME-BODY
  reserved positive-genus `D` (`0 < (D.B.branch p.1).g`) carrying `Sub25SealOutCorBodyCert D.Body`,
  closed ChildA interior corridor disjointness, AND a full regular meridian exit annulus `E`! -/
theorem childALead_arbitrary_legal_input_dichotomy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Cdx25p1CorridorGenericFamily sep}
    {Sel : Extra05EPunctureSelection G}
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (lam a : Qv.Q.S.κ → ℝ) (hlam : ∀ m, 0 < lam m) (ha : ∀ m, a m < 1) :
    ((∀ x, Sel.P x = ∅) ∧
      ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
        Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2)) ∨
    (∃ p : S2BPuncIdx Sel,
      ((childALead_taggedHitSet (childALead_unifiedCore_generic G) .transferableStage1MixedAB).Nonempty ∨
       (childALead_taggedHitSet (childALead_unifiedCore_generic G) .transferableStage1AA).Nonempty) ∧
      ∃ (δ lo hi : Qv.Q.S.κ → ℝ),
        (∀ m, 0 < δ m ∧ δ m ≤ 1 / 8 ∧ max (a m) (3 / 4 : ℝ) ≤ lo m ∧ lo m < hi m ∧ hi m < 1) ∧
        ∃ (G' : Cdx25p1CorridorGenericFamily sep)
          (hr : ∀ x, G.r_col x ≤ G'.r_col x)
          (hc : ∀ x, (G'.C x).disc.core = (G.C x).disc.core)
          (hm : ∀ x, discCoreMap4D (G'.C x).disc = discCoreMap4D (G.C x).disc),
          let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
          ∃ (D : CdxUltra25SelectedWideBodyData Sel')
            (i : Fin (D.Body.branch p.1).genus),
            cdx25p1_selectedPunc D p.1 i = (show S2BPuncIdx Sel' from p) ∧
            0 < (D.B.branch p.1).g ∧
            Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
            Disjoint (⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m))
              (⋃ x, (D.Body.branch x).bodyEnv) ∧
            ∃ (d : ℝ) (E : Cdx25B2RegularAnnulus M),
              0 < d ∧ d ≤ 1 / 16 ∧
              (∀ q : attachingRegion,
                E.F (handleToEuc4 q.1) =
                  cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D p.1 i)
                    (D.GN.glued (cdx25p1_selectedPunc D p.1 i)).sgnV1
                      (cdxUltra25_wideExitRawFramed d (1, q))) ∧
              (∀ q : attachingRegion,
                E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  ((D.Body.branch p.1).bB i).map q) ∧
              Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B p.1) ∧
              Disjoint (E.F '' cdx25B_annulus)
                (stage3WhitneyObstacle P Qv.Q.S.F' ∪
                  ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
              HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus)) := by
  by_cases hEmpty : ∀ x, Sel.P x = ∅
  · left
    exact ⟨hEmpty, cdxUltra25_round1_of_no_punctures hFull probe hClear.1.1 Sel hEmpty hClear.1.2.1⟩
  · right
    push Not at hEmpty
    rcases hEmpty with ⟨x, hx⟩
    obtain ⟨u, hu⟩ := hx
    let p : S2BPuncIdx Sel := ⟨x, ⟨u, hu⟩⟩
    exact ⟨p, (childALead_caseA_nonempty_iff_mixed_or_AA hCaseA).mp ⟨p⟩,
      cdx25B_reserved_positive_regular_exit hFull probe hClear hCaseA p lam a hlam ha⟩

end Stage4ProvenanceAccounting

/-! ## Section 3: Zero-`p`-Hypothesis Geometric Certificates → Same-Body Positive-Genus Realization -/

section GeometricHitToSameBodyEntries

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Zero-`p`-Hypothesis Mixed Crossing-Slab → Same-Body Positive-Genus Realization**:
Given ANY legal Stage-4 `(Qv, hLift, hFull, outCaps, probe, S1, hClear, sep)` whose B-branch `x`
and A-branch `y` carry a `CaseASepBBCrossingSlabCert (s2bInitCap sep) x y` (with **ZERO** `p` or
`hit` assumption!):
1. EVERY corridor generic family `G` over `sep` MUST have a physical mixed hit `(G.C x).core u =
   (G.C y).core v`,
2. EVERY all-Case-A `Sel` over `G` MUST puncture `x` at `u` (`hu : u ∈ Sel.P x`,
   `Sel.partner x ⟨u, hu⟩ = (y, v)`, `v ∉ Sel.P y`),
3. Directly yields the SAME-BODY reserved positive-genus `D` (`0 < (D.B.branch x).g`) carrying
   `Sub25SealOutCorBodyCert D.Body`, closed ChildA interior corridor disjointness, AND the full
   regular meridian exit annulus `E : Cdx25B2RegularAnnulus M` (`Cdx25B_65`)! -/
theorem childALead_positive_genus_sameBody_of_mixed_crossingSlab
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = false)
    (H : CaseASepBBCrossingSlabCert (s2bInitCap sep) x y)
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (lam a : Qv.Q.S.κ → ℝ) (hlam : ∀ m, 0 < lam m) (ha : ∀ m, a m < 1) :
    ∃ (u v : ClosedD2) (hu : u ∈ Sel.P x),
      (G.C x).disc.core u = (G.C y).disc.core v ∧
      Sel.partner x ⟨u, hu⟩ = (y, v) ∧ v ∉ Sel.P y ∧
      ∃ (δ lo hi : Qv.Q.S.κ → ℝ),
        (∀ m, 0 < δ m ∧ δ m ≤ 1 / 8 ∧ max (a m) (3 / 4 : ℝ) ≤ lo m ∧ lo m < hi m ∧ hi m < 1) ∧
        ∃ (G' : Cdx25p1CorridorGenericFamily sep)
          (hr : ∀ z, G.r_col z ≤ G'.r_col z)
          (hc : ∀ z, (G'.C z).disc.core = (G.C z).disc.core)
          (hm : ∀ z, discCoreMap4D (G'.C z).disc = discCoreMap4D (G.C z).disc),
          let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
          ∃ (D : CdxUltra25SelectedWideBodyData Sel')
            (i : Fin (D.Body.branch x).genus),
            cdx25p1_selectedPunc D x i = (show S2BPuncIdx Sel' from ⟨x, ⟨u, hu⟩⟩) ∧
            0 < (D.B.branch x).g ∧
            Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
            Disjoint (⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m))
              (⋃ z, (D.Body.branch z).bodyEnv) ∧
            ∃ (d : ℝ) (E : Cdx25B2RegularAnnulus M),
              0 < d ∧ d ≤ 1 / 16 ∧
              (∀ q : attachingRegion,
                E.F (handleToEuc4 q.1) =
                  cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D x i)
                    (D.GN.glued (cdx25p1_selectedPunc D x i)).sgnV1
                      (cdxUltra25_wideExitRawFramed d (1, q))) ∧
              (∀ q : attachingRegion,
                E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  ((D.Body.branch x).bB i).map q) ∧
              Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B x) ∧
              Disjoint (E.F '' cdx25B_annulus)
                (stage3WhitneyObstacle P Qv.Q.S.F' ∪
                  ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
              HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus) := by
  obtain ⟨u, v, hit⟩ := caseASep_generic_pair_hits_of_crossingSlab G H
  obtain ⟨hu, hpart, hv_not⟩ := gpt29_forced_mixed_puncture hCaseA hx hy hit
  exact ⟨u, v, hu, hit, hpart, hv_not,
    cdx25B_reserved_positive_regular_exit hFull probe hClear hCaseA ⟨x, ⟨u, hu⟩⟩ lam a hlam ha⟩

/-- **Zero-`p`-Hypothesis A-Branch Self-Plumbing → Same-Body Positive-Genus Realization**:
Exact counterpart for a single A-branch `x` (`x.2.1.isRight = false`) carrying a
`CaseASepSelfPlumbingCert (s2bInitCap sep x)` — forces a physical A–A self-hit on EVERY `G`,
forces a puncture on `x` in EVERY `Sel`, and yields the SAME-BODY reserved positive-genus `D`
(`0 < (D.B.branch x).g`) + ChildA closed corridor + regular meridian exit annulus `E`! -/
theorem childALead_positive_genus_sameBody_of_AA_selfPlumbing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = false)
    (H : CaseASepSelfPlumbingCert (s2bInitCap sep x))
    (G : Cdx25p1CorridorGenericFamily sep)
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (lam a : Qv.Q.S.κ → ℝ) (hlam : ∀ m, 0 < lam m) (ha : ∀ m, a m < 1) :
    ∃ (u : ClosedD2) (hu : u ∈ Sel.P x),
      ∃ (δ lo hi : Qv.Q.S.κ → ℝ),
        (∀ m, 0 < δ m ∧ δ m ≤ 1 / 8 ∧ max (a m) (3 / 4 : ℝ) ≤ lo m ∧ lo m < hi m ∧ hi m < 1) ∧
        ∃ (G' : Cdx25p1CorridorGenericFamily sep)
          (hr : ∀ z, G.r_col z ≤ G'.r_col z)
          (hc : ∀ z, (G'.C z).disc.core = (G.C z).disc.core)
          (hm : ∀ z, discCoreMap4D (G'.C z).disc = discCoreMap4D (G.C z).disc),
          let Sel' := cdx25p1_transport_selection_coreEq Sel hr hc hm
          ∃ (D : CdxUltra25SelectedWideBodyData Sel')
            (i : Fin (D.Body.branch x).genus),
            cdx25p1_selectedPunc D x i = (show S2BPuncIdx Sel' from ⟨x, ⟨u, hu⟩⟩) ∧
            0 < (D.B.branch x).g ∧
            Nonempty (Sub25SealOutCorBodyCert D.Body) ∧
            Disjoint (⋃ m, cdx25p1_BInteriorCorridor sep m (lam m) (δ m) (lo m) (hi m))
              (⋃ z, (D.Body.branch z).bodyEnv) ∧
            ∃ (d : ℝ) (E : Cdx25B2RegularAnnulus M),
              0 < d ∧ d ≤ 1 / 16 ∧
              (∀ q : attachingRegion,
                E.F (handleToEuc4 q.1) =
                  cdxUltra25_widePlanTEnd D.W.old (cdx25p1_selectedPunc D x i)
                    (D.GN.glued (cdx25p1_selectedPunc D x i)).sgnV1
                      (cdxUltra25_wideExitRawFramed d (1, q))) ∧
              (∀ q : attachingRegion,
                E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  ((D.Body.branch x).bB i).map q) ∧
              Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B x) ∧
              Disjoint (E.F '' cdx25B_annulus)
                (stage3WhitneyObstacle P Qv.Q.S.F' ∪
                  ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
              HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus) := by
  have hBdy_sub : Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x).map ⊆
      s2bZopen Qv S1 := by
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · exact ((S1.T k).stage.toThickened.basisA_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
    · simp at hx
  obtain ⟨u, v, huv, hEq⟩ := caseASep_generic_self_hits_of_selfPlumbing G hBdy_sub H
  have hOne : u ∈ Sel.P x ∨ v ∈ Sel.P x := by
    by_contra! hOff
    exact Sel.self_inj_off_P x u v hOff.1 hOff.2 huv hEq
  rcases hOne with hu | hv
  · exact ⟨u, hu,
      cdx25B_reserved_positive_regular_exit hFull probe hClear hCaseA ⟨x, ⟨u, hu⟩⟩ lam a hlam ha⟩
  · exact ⟨v, hv,
      cdx25B_reserved_positive_regular_exit hFull probe hClear hCaseA ⟨x, ⟨v, hv⟩⟩ lam a hlam ha⟩

end GeometricHitToSameBodyEntries

#print axioms childALead_euc4StandardOrientation
#print axioms childALead_euc4_concrete_positive_genus_caseA_witness
#print axioms childALead_caseA_puncture_provenance
#print axioms childALead_caseA_nonempty_iff_mixed_or_AA
#print axioms childALead_arbitrary_legal_input_dichotomy
#print axioms childALead_positive_genus_sameBody_of_mixed_crossingSlab
#print axioms childALead_positive_genus_sameBody_of_AA_selfPlumbing

end Poincare4DModern.Core
