import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02D2A_OutwardCapAPrepare4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 02D2: Universal Outward A-Cap Repair
(`BKKPR15_16Stage4_SwarmTorusV5Close_02D2_UniversalOutwardCapA4D`)

Proves Case 2 (`0 < a` → log-straightening + 3-zone smooth immersed U-turn splice) and the
unconditional master theorem **`v5c_exists_outward_capA_universal`**: for ANY `k : Qv.Q.S.κ` and
ANY closed `Z_fix ⊆ M` disjoint from `(Qv.Q.transverseSurface k).body.thickening ∪ Set.range
(Qv.Q.torusPuncture k).framing`, constructs `V5COutwardCapAData Qv hLift k Z_fix`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section UniversalOutwardCapA

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Abstract 3-zone smooth immersed cap splice over free `φ, f_merid, f_uturn, H_str`
so the kernel never unfolds `ofSmoothChart4D`, `swarmMeridianAExt`, or `v5cUTurnExt4D`! -/
private lemma v5c_case2_build_extMid
    {b : FramedDiskBoundary M K} (C_A : SmoothCap4D b) (φ : OpenChart4D_A4 M)
    {f_merid f_uturn H_str : Euc4 → Euc4} {W' W_A : Set Euc4}
    {δ₁ δ₂' η_u R_u2 R_w2 lam0 : ℝ}
    (hδ1_4 : δ₁ < 1 / 4) (hδ2'0 : 0 < δ₂') (hδ2'_lt_δ1 : δ₂' < δ₁)
    (hηu0 : 0 < η_u) (hηu_lt : η_u < δ₁ / 2)
    (hRu2 : 1 < R_u2) (hRw2 : 1 < R_w2)
    (hlam0 : 0 < lam0) (hlam1 : lam0 ≤ 1 / 64)
    (hW'_open : IsOpen W')
    (hMer_cd : ContDiff ℝ ∞ f_merid)
    (hUt_cd : ContDiffOn ℝ ∞ f_uturn {z : Euc4 | 0 < ‖euc4FstCLM z‖})
    (hHstr_cd : ContDiffOn ℝ ∞ H_str (W' ∩ {z : Euc4 | 1 / 2 < ‖euc4FstCLM z‖}))
    (hBox1 : ∀ z : Euc4, 1 - δ₁ - η_u ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ R_w2 →
      z ∈ W' ∧ H_str z ∈ W_A)
    (hBox2 : ∀ z : Euc4, 1 - δ₂' ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ R_u2 → ‖euc4SndCLM z‖ ≤ R_w2 →
      f_uturn z ∈ φ.dom)
    (hWA_dom : ∀ z ∈ W_A, f_merid z ∈ φ.dom ∧ Function.Bijective (fderiv ℝ f_merid z))
    (hHstr_bij : ∀ z : Euc4, 1 - δ₁ ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
      Function.Bijective (fderiv ℝ H_str z))
    (hUt_bij : ∀ z : Euc4, 1 - δ₂' ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
      Function.Bijective (fderiv ℝ f_uturn z))
    (hAg12 : ∀ z : Euc4, 1 - δ₁ - η_u ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 - δ₁ → ‖euc4SndCLM z‖ ≤ R_w2 →
      φ.map (f_merid (H_str z)) = C_A.disc.extMap z)
    (hAg23 : ∀ z : Euc4, 1 - δ₂' ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 - 15 * δ₂' / 16 →
      f_uturn z = f_merid (H_str (v5cFlipLam lam0 z))) :
    ∃ extMid : Euc4 → M,
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extMid ∧
      (∀ p : StandardHandle,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (extMid (handleToEuc4 p)) ∘ extMid) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 1 - δ₁ →
        extMid (handleToEuc4 p) = C_A.disc.extMap (v5cFlipLam lam0 (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, 1 - δ₁ ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ ≤ 1 - 31 * δ₂' / 32 →
        extMid (handleToEuc4 p) = φ.map (f_merid (H_str (v5cFlipLam lam0 (handleToEuc4 p))))) ∧
      (∀ p : StandardHandle, 1 - 31 * δ₂' / 32 ≤ ‖(p.1 : Euc 2)‖ →
        extMid (handleToEuc4 p) = φ.map (f_uturn (handleToEuc4 p))) := by
  let R_u1 : ℝ := (1 + R_u2) / 2
  let R_w1 : ℝ := (1 + R_w2) / 2
  have hRu1_gt1 : 1 < R_u1 := by dsimp only [R_u1]; linarith
  have hRu1_lt : R_u1 < R_u2 := by dsimp only [R_u1]; linarith
  have hRw1_gt1 : 1 < R_w1 := by dsimp only [R_w1]; linarith
  have hRw1_lt : R_w1 < R_w2 := by dsimp only [R_w1]; linarith
  let clampW : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (euc4FstCLM z, SwarmV5Geom.v5geomClamp2D R_w1 R_w2 (euc4SndCLM z))
  have hclampW_cd : ContDiff ℝ ∞ clampW :=
    contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk
      ((SwarmV5Geom.contDiff_v5geomClamp2D (by linarith)).comp euc4SndCLM.contDiff))
  have hclampW_id : ∀ z : Euc4, ‖euc4SndCLM z‖ ≤ R_w1 → clampW z = z := fun z hz => by
    dsimp only [clampW]
    rw [SwarmV5Geom.v5geomClamp2D_eq_self (by linarith) hRw1_lt hz]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hclampW_fst : ∀ z : Euc4, euc4FstCLM (clampW z) = euc4FstCLM z := fun z => euc4FstCLM_euc2ProdToEuc4 _
  have hclampW_snd : ∀ z : Euc4, ‖euc4SndCLM (clampW z)‖ ≤ R_w2 := fun z => by
    dsimp only [clampW]; rw [euc4SndCLM_euc2ProdToEuc4]
    exact SwarmV5Geom.norm_v5geomClamp2D_le (by linarith) hRw1_lt _
  let rCut1 : ℝ := 1 - δ₁ - η_u / 2
  let rCut2 : ℝ := 1 - 31 * δ₂' / 32
  let ext1 : Euc4 → M := fun z => C_A.disc.extMap (v5cFlipLam lam0 (clampW z))
  let ext2 : Euc4 → M := φ.map ∘ (fun z => f_merid (H_str (v5cFlipLam lam0 (clampW z))))
  let ext3 : Euc4 → M := φ.map ∘ (fun z => f_uturn (v5cClampU R_u1 R_u2 (clampW z)))
  let extMid : Euc4 → M := fun z =>
    if ‖euc4FstCLM z‖ ≤ rCut1 then ext1 z
    else if ‖euc4FstCLM z‖ ≤ rCut2 then ext2 z
    else ext3 z
  have hOv12 : ∀ z : Euc4, 1 - δ₁ - η_u < ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 - δ₁ →
      ext2 z = ext1 z := fun z hlo hhi => by
    let z' := v5cFlipLam lam0 (clampW z)
    have hfst' : ‖euc4FstCLM z'‖ = ‖euc4FstCLM z‖ := by dsimp only [z']; rw [v5cFlipLam_fst, hclampW_fst]
    have hsnd' : ‖euc4SndCLM z'‖ ≤ R_w2 := (v5cFlipLam_snd_norm_le hlam0.le (by linarith) _).trans (hclampW_snd z)
    exact hAg12 z' (by linarith) (by linarith) hsnd'
  have hOv23 : ∀ z : Euc4, 1 - δ₂' < ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 - 15 * δ₂' / 16 →
      ext3 z = ext2 z := fun z hlo hhi => by
    have hclU : v5cClampU R_u1 R_u2 (clampW z) = clampW z :=
      v5cClampU_eq_self hRu1_lt (by rw [hclampW_fst]; linarith) (by rw [hclampW_fst]; linarith)
    dsimp only [ext3, ext2, Function.comp_apply]
    rw [hclU, hAg23 (clampW z) (by rw [hclampW_fst]; linarith) (by rw [hclampW_fst]; linarith)]
  have hextMid_eq1 : ∀ z : Euc4, ‖euc4FstCLM z‖ < 1 - δ₁ → extMid z = ext1 z := fun z hz => by
    dsimp only [extMid]; split_ifs with h1 h2
    · rfl
    · exact hOv12 z (by dsimp only [rCut1] at h1; linarith) hz
    · exact absurd (by dsimp only [rCut2]; linarith) h2
  have hextMid_eq2 : ∀ z : Euc4, 1 - δ₁ - η_u < ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 - 15 * δ₂' / 16 →
      extMid z = ext2 z := fun z hlo hhi => by
    dsimp only [extMid]; split_ifs with h1 h2
    · exact (hOv12 z hlo (by dsimp only [rCut1] at h1; linarith)).symm
    · rfl
    · exact hOv23 z (by dsimp only [rCut2] at h2; linarith) hhi
  have hextMid_eq3 : ∀ z : Euc4, 1 - δ₂' < ‖euc4FstCLM z‖ → extMid z = ext3 z := fun z hz => by
    dsimp only [extMid]; split_ifs with h1 h2
    · dsimp only [rCut1] at h1; linarith
    · exact (hOv23 z hz (by dsimp only [rCut2] at h2; linarith)).symm
    · rfl
  have hextMid_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extMid := by
    intro z
    by_cases h1 : ‖euc4FstCLM z‖ < 1 - δ₁
    · exact ((C_A.disc.contMDiff_extMap.comp (((v5cFlipLam lam0).contDiff.comp hclampW_cd).contMDiff)) z).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds h1) hextMid_eq1)
    · by_cases h2 : ‖euc4FstCLM z‖ < 1 - 15 * δ₂' / 16
      · have hlo : 1 - δ₁ - η_u < ‖euc4FstCLM z‖ := by linarith
        have hopen : IsOpen {w : Euc4 | 1 - δ₁ - η_u < ‖euc4FstCLM w‖ ∧ ‖euc4FstCLM w‖ < 1 - 15 * δ₂' / 16} :=
          (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
            (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
        let z' := v5cFlipLam lam0 (clampW z)
        have hfst' : ‖euc4FstCLM z'‖ = ‖euc4FstCLM z‖ := by dsimp only [z']; rw [v5cFlipLam_fst, hclampW_fst]
        have hsnd' : ‖euc4SndCLM z'‖ ≤ R_w2 := (v5cFlipLam_snd_norm_le hlam0.le (by linarith) _).trans (hclampW_snd z)
        have hbox := hBox1 z' (by linarith) (by linarith) hsnd'
        have hdom_open : IsOpen (W' ∩ {w : Euc4 | 1 / 2 < ‖euc4FstCLM w‖}) :=
          hW'_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
        have hf_cd : ContDiffAt ℝ ∞ (fun w => f_merid (H_str (v5cFlipLam lam0 (clampW w)))) z :=
          hMer_cd.contDiffAt.comp z
            ((hHstr_cd.contDiffAt (hdom_open.mem_nhds ⟨hbox.1, by change 1 / 2 < ‖euc4FstCLM z'‖; linarith⟩)).comp z
              ((v5cFlipLam lam0).contDiff.comp hclampW_cd).contDiffAt)
        exact (v5c_comp_openChart4D_contMDiffAt φ hf_cd (hWA_dom _ hbox.2).1).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hopen.mem_nhds ⟨hlo, h2⟩) fun w hw => hextMid_eq2 w hw.1 hw.2)
      · have hgt : 1 - δ₂' < ‖euc4FstCLM z‖ := by linarith
        have hclW_pos : 0 < ‖euc4FstCLM (clampW z)‖ := by rw [hclampW_fst]; linarith
        have hbd := v5cClampU_bounds (by linarith) hRu1_lt hclW_pos
        have hlo_u : 1 - δ₂' ≤ ‖euc4FstCLM (v5cClampU R_u1 R_u2 (clampW z))‖ :=
          le_trans (le_min (by rw [hclampW_fst]; linarith) (by linarith)) hbd.1
        have hopen0 : IsOpen {w : Euc4 | 0 < ‖euc4FstCLM w‖} := isOpen_lt continuous_const euc4FstCLM.continuous.norm
        have hf_cd : ContDiffAt ℝ ∞ (fun w => f_uturn (v5cClampU R_u1 R_u2 (clampW w))) z :=
          (hUt_cd.contDiffAt (hopen0.mem_nhds (show 0 < ‖euc4FstCLM (v5cClampU R_u1 R_u2 (clampW z))‖ by linarith))).comp z
            (((contDiffOn_v5cClampU R_u1 R_u2).contDiffAt (hopen0.mem_nhds hclW_pos)).comp z hclampW_cd.contDiffAt)
        exact (v5c_comp_openChart4D_contMDiffAt φ hf_cd (hBox2 _ hlo_u hbd.2.1 (by rw [hbd.2.2]; exact hclampW_snd z))).congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hgt) hextMid_eq3)
  have hbij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extMid (handleToEuc4 p)) ∘ extMid) (handleToEuc4 p)) := by
    intro p
    let z := handleToEuc4 p
    have hfst : ‖euc4FstCLM z‖ = ‖(p.1 : Euc 2)‖ := by dsimp only [z]; rw [euc4FstCLM_handleToEuc4]
    have hsnd : ‖euc4SndCLM z‖ = ‖(p.2 : Euc 2)‖ := by dsimp only [z]; rw [euc4SndCLM_handleToEuc4]
    have hw_open : {w : Euc4 | ‖euc4SndCLM w‖ < R_w1} ∈ 𝓝 z :=
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const).mem_nhds
        (by change ‖euc4SndCLM z‖ < R_w1; rw [hsnd]; linarith [mem_closedBall_zero_iff.mp p.2.2])
    by_cases h1 : ‖(p.1 : Euc 2)‖ < 1 - δ₁
    · have hev : extMid =ᶠ[𝓝 z] (C_A.disc.extMap ∘ v5cFlipLam lam0) :=
        Filter.eventually_of_mem (Filter.inter_mem
          ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
            (show ‖euc4FstCLM z‖ < 1 - δ₁ by linarith))
          hw_open) fun w ⟨hw1, hw2⟩ => by
            rw [hextMid_eq1 w hw1]; dsimp only [ext1, Function.comp_apply]; rw [hclampW_id w hw2.le]
      have hch : (chartAt Euc4 (extMid z) ∘ extMid) =ᶠ[𝓝 z]
          (chartAt Euc4 (C_A.disc.extMap (v5cFlipLam lam0 z)) ∘ (C_A.disc.extMap ∘ v5cFlipLam lam0)) := by
        rw [hev.self_of_nhds]; exact hev.mono fun w hw => congrArg (chartAt Euc4 _) hw
      rw [hch.fderiv_eq]
      let pf : StandardHandle :=
        (p.1, ⟨euc4SndCLM (v5cFlipLam lam0 z), mem_closedBall_zero_iff.mpr
          ((v5cFlipLam_snd_norm_le hlam0.le (by linarith) z).trans (by rw [hsnd]; exact mem_closedBall_zero_iff.mp p.2.2))⟩)
      have hpf : handleToEuc4 pf = v5cFlipLam lam0 z := by
        change euc2ProdToEuc4 (p.1.1, euc4SndCLM (v5cFlipLam lam0 z)) = _
        have hf' : euc4FstCLM (v5cFlipLam lam0 z) = p.1.1 := by rw [v5cFlipLam_fst]; exact euc4FstCLM_handleToEuc4 p
        rw [← hf']; exact euc2ProdToEuc4_euc4ToEuc2Prod _
      have he_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (C_A.disc.extMap (v5cFlipLam lam0 z)) ∘ C_A.disc.extMap)
          (v5cFlipLam lam0 z) :=
        contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (mem_chart_source Euc4 _)).comp _ (C_A.disc.contMDiff_extMap _))
      rw [show chartAt Euc4 (C_A.disc.extMap (v5cFlipLam lam0 z)) ∘ (C_A.disc.extMap ∘ v5cFlipLam lam0) =
          (chartAt Euc4 (C_A.disc.extMap (v5cFlipLam lam0 z)) ∘ C_A.disc.extMap) ∘ v5cFlipLam lam0 from rfl,
        fderiv_comp z (he_cd.differentiableAt (by simp)) (v5cFlipLam lam0).differentiableAt,
        ContinuousLinearMap.fderiv]
      exact (hpf ▸ C_A.bij_fderiv pf).comp (v5cFlipLam_bijective hlam0.ne')
    · by_cases h2 : ‖(p.1 : Euc 2)‖ < 1 - 15 * δ₂' / 16
      · have hlo : 1 - δ₁ - η_u < ‖euc4FstCLM z‖ := by linarith
        have hev : extMid =ᶠ[𝓝 z] (φ.map ∘ (fun w => f_merid (H_str (v5cFlipLam lam0 w)))) :=
          Filter.eventually_of_mem (Filter.inter_mem
            (((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
              (isOpen_lt euc4FstCLM.continuous.norm continuous_const)).mem_nhds
                ⟨hlo, show ‖euc4FstCLM z‖ < 1 - 15 * δ₂' / 16 by linarith⟩)
            hw_open) fun w ⟨⟨hwlo, hwhi⟩, hww⟩ => by
              rw [hextMid_eq2 w hwlo hwhi]; dsimp only [ext2, Function.comp_apply]; rw [hclampW_id w hww.le]
        have hch : (chartAt Euc4 (extMid z) ∘ extMid) =ᶠ[𝓝 z]
            (chartAt Euc4 ((φ.map ∘ fun w => f_merid (H_str (v5cFlipLam lam0 w))) z) ∘
              (φ.map ∘ fun w => f_merid (H_str (v5cFlipLam lam0 w)))) := by
          rw [hev.self_of_nhds]; exact hev.mono fun w hw => congrArg (chartAt Euc4 _) hw
        rw [hch.fderiv_eq]
        let z' := v5cFlipLam lam0 z
        have hfst' : ‖euc4FstCLM z'‖ = ‖(p.1 : Euc 2)‖ := by dsimp only [z']; rw [v5cFlipLam_fst, hfst]
        have hsnd' : ‖euc4SndCLM z'‖ ≤ 1 :=
          (v5cFlipLam_snd_norm_le hlam0.le (by linarith) z).trans (by rw [hsnd]; exact mem_closedBall_zero_iff.mp p.2.2)
        have hbox := hBox1 z' (by linarith) (by linarith [mem_closedBall_zero_iff.mp p.1.2]) (by linarith)
        have hdom_open : IsOpen (W' ∩ {w : Euc4 | 1 / 2 < ‖euc4FstCLM w‖}) :=
          hW'_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
        have hH_cd' : ContDiffAt ℝ ∞ H_str z' :=
          hHstr_cd.contDiffAt (hdom_open.mem_nhds ⟨hbox.1, by change 1 / 2 < ‖euc4FstCLM z'‖; linarith⟩)
        have hH_bij : Function.Bijective (fderiv ℝ H_str z') :=
          hHstr_bij z' (by linarith) (by linarith [mem_closedBall_zero_iff.mp p.1.2]) hsnd'
        have hinner_bij : Function.Bijective (fderiv ℝ (fun w => f_merid (H_str (v5cFlipLam lam0 w))) z) := by
          have h1 := ((hMer_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp z'
            (hH_cd'.differentiableAt (by simp)).hasFDerivAt).comp z (v5cFlipLam lam0).hasFDerivAt
          have hfd_eq : fderiv ℝ (fun w => f_merid (H_str (v5cFlipLam lam0 w))) z =
              (fderiv ℝ f_merid (H_str z')).comp ((fderiv ℝ H_str z').comp (v5cFlipLam lam0)) := h1.fderiv
          rw [hfd_eq]
          exact ((hWA_dom _ hbox.2).2.comp hH_bij).comp (v5cFlipLam_bijective hlam0.ne')
        exact v5c_comp_openChart4D_bij φ
          (hMer_cd.contDiffAt.comp z (hH_cd'.comp z (v5cFlipLam lam0).contDiff.contDiffAt))
          (hWA_dom _ hbox.2).1 hinner_bij
      · have hgt : 1 - δ₂' < ‖euc4FstCLM z‖ := by linarith
        have hu_open : {w : Euc4 | 1 - δ₂' < ‖euc4FstCLM w‖ ∧ ‖euc4FstCLM w‖ < R_u1} ∈ 𝓝 z :=
          ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
            (isOpen_lt euc4FstCLM.continuous.norm continuous_const)).mem_nhds
            ⟨hgt, by change ‖euc4FstCLM z‖ < R_u1; rw [hfst]; linarith [mem_closedBall_zero_iff.mp p.1.2]⟩
        have hev : extMid =ᶠ[𝓝 z] (φ.map ∘ f_uturn) :=
          Filter.eventually_of_mem (Filter.inter_mem hu_open hw_open) fun w ⟨⟨hwlo, hwhi⟩, hww⟩ => by
            rw [hextMid_eq3 w hwlo]; dsimp only [ext3, Function.comp_apply]
            rw [hclampW_id w hww.le, v5cClampU_eq_self hRu1_lt (by linarith) hwhi.le]
        have hch : (chartAt Euc4 (extMid z) ∘ extMid) =ᶠ[𝓝 z]
            (chartAt Euc4 ((φ.map ∘ f_uturn) z) ∘ (φ.map ∘ f_uturn)) := by
          rw [hev.self_of_nhds]; exact hev.mono fun w hw => congrArg (chartAt Euc4 _) hw
        rw [hch.fderiv_eq]
        exact v5c_comp_openChart4D_bij φ
          (hUt_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
            (by change 0 < ‖euc4FstCLM z‖; linarith)))
          (hBox2 z (by linarith) (by rw [hfst]; linarith [mem_closedBall_zero_iff.mp p.1.2])
            (by rw [hsnd]; linarith [mem_closedBall_zero_iff.mp p.2.2]))
          (hUt_bij z (by linarith) (by rw [hfst]; exact mem_closedBall_zero_iff.mp p.1.2)
            (by rw [hsnd]; exact mem_closedBall_zero_iff.mp p.2.2))
  have hclW_h : ∀ p : StandardHandle, clampW (handleToEuc4 p) = handleToEuc4 p := fun p =>
    hclampW_id _ (by rw [euc4SndCLM_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2])
  refine ⟨extMid, hextMid_sm, hbij, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hlt : ‖(p.1 : Euc 2)‖ < 1 - δ₁
    · rw [hextMid_eq1 _ (by rw [euc4FstCLM_handleToEuc4]; exact hlt)]; dsimp only [ext1]; rw [hclW_h p]
    · rw [hextMid_eq2 _ (by rw [euc4FstCLM_handleToEuc4]; linarith) (by rw [euc4FstCLM_handleToEuc4]; linarith)]
      dsimp only [ext2, Function.comp_apply]; rw [hclW_h p]
      exact hAg12 _ (by rw [v5cFlipLam_fst, euc4FstCLM_handleToEuc4]; linarith)
        (by rw [v5cFlipLam_fst, euc4FstCLM_handleToEuc4]; linarith)
        ((v5cFlipLam_snd_norm_le hlam0.le (by linarith) _).trans
          (by rw [euc4SndCLM_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]))
  · intro p hlo hhi
    rw [hextMid_eq2 _ (by rw [euc4FstCLM_handleToEuc4]; linarith) (by rw [euc4FstCLM_handleToEuc4]; linarith)]
    dsimp only [ext2, Function.comp_apply]; rw [hclW_h p]
  · intro p hlo
    rw [hextMid_eq3 _ (by rw [euc4FstCLM_handleToEuc4]; linarith)]
    dsimp only [ext3, Function.comp_apply]
    rw [hclW_h p, v5cClampU_eq_self hRu1_lt (by rw [euc4FstCLM_handleToEuc4]; linarith)
      (by rw [euc4FstCLM_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2])]

/-- Step A2 of Case 2: packages `extMid` (free!) into `C_mid : SmoothCap4D b_A` and proves all
6 hypotheses of `v5c_outward_capA_finish_from_collar`. -/
private lemma v5c_case2_package_mid_cap
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {Z_fix : Set M}
    {δ : ℝ} (_hδ0 : 0 < δ)
    (hδ_disj : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2})
      (Z_fix ∪ stage3WhitneyObstacle P Qv.Q.S.F'))
    (hδ_whit : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2 ∧ (1 / 64 : ℝ) ≤ z 3})
      (Set.range (Qv.Q.S.whitney k).core))
    {W_A : Set Euc4} {H H_str : Euc4 → Euc4} {extMid : Euc4 → M}
    {δ₁ δ₂' h lam0 : ℝ}
    (hAtt_WA : v5cAttachingEuc4 ⊆ W_A)
    (hWA_inj : Set.InjOn ((Qv.Q.cornerChart k).chart.scaledEmbed ∘ swarmMeridianAExt) W_A)
    (_hδ1_4 : δ₁ < 1 / 4) (hδ2'0 : 0 < δ₂') (hδ2'1 : δ₂' ≤ 1 / 1024) (hδ2'_lt_δ1 : δ₂' < δ₁)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 64) (h2h_lt_δ : 2 * h < δ)
    (hlam0 : 0 < lam0) (hlam1 : lam0 ≤ 1 / 64)
    (hG_ok : ∀ s τ : ℝ, 1 / 32 ≤ s → s ≤ 1 → |τ| ≤ lam0 →
      v5cUTurnGDet h δ₂' (s, τ) < 0 ∧
      0 < (v5cUTurnG h δ₂' s τ).2 ∧
      (SwarmV5Geom.cliffR0 / 2) ^ 2 < (v5cUTurnG h δ₂' s τ).1 ^ 2 + (v5cUTurnG h δ₂' s τ).2 ^ 2 ∧
      (v5cUTurnG h δ₂' s τ).1 ^ 2 + (v5cUTurnG h δ₂' s τ).2 ^ 2 < (SwarmV5Geom.cliffR0 + 2 * h) ^ 2 ∧
      (s ≤ 3 / 8 → SwarmV5Geom.cliffR0 ^ 2 < (v5cUTurnG h δ₂' s τ).1 ^ 2 + (v5cUTurnG h δ₂' s τ).2 ^ 2) ∧
      (3 / 16 ≤ s → s ≤ 3 / 8 → (SwarmV5Geom.cliffR0 + h / 2) ^ 2 ≤ (v5cUTurnG h δ₂' s τ).1 ^ 2 + (v5cUTurnG h δ₂' s τ).2 ^ 2) ∧
      (∀ β : ℝ, |β| ≤ 1 / 8 →
        v5cUTurnG h δ₂' s τ ≠
          (SwarmV5Geom.cliffR0 * Real.cos (Real.pi / 4 - β), SwarmV5Geom.cliffR0 * Real.sin (Real.pi / 4 - β))))
    (hH_lt1_col : ∀ z : Euc4, 1 - δ₁ ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
      ‖euc4FstCLM (H z)‖ < 1)
    (hHstr_conv : ∀ z : Euc4, 1 - δ₁ ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
      ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ H_str z = (1 - t) • H z + t • z)
    (hHstr_safe : ∀ z : Euc4, 1 - δ₁ ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
      H_str z ∈ W_A ∧ ‖euc4FstCLM (H_str z)‖ < 5 / 4 ∧ ‖euc4SndCLM (H_str z)‖ < 9 / 8 ∧
        SwarmV5Geom.cliffRhoSq (swarmMeridianAExt (H_str z)) < (SwarmV5Geom.cliffR0 + δ) ^ 2)
    (hextMid_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extMid)
    (hbij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extMid (handleToEuc4 p)) ∘ extMid) (handleToEuc4 p)))
    (hEq1 : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 1 - δ₁ →
      extMid (handleToEuc4 p) = (Qv.capSmooth k (v5cCapAIdx Qv k)).disc.extMap (v5cFlipLam lam0 (handleToEuc4 p)))
    (hEq2 : ∀ p : StandardHandle, 1 - δ₁ ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ ≤ 1 - 31 * δ₂' / 32 →
      extMid (handleToEuc4 p) = (Qv.Q.cornerChart k).chart.scaledEmbed
        (swarmMeridianAExt (H_str (v5cFlipLam lam0 (handleToEuc4 p)))))
    (hEq3 : ∀ p : StandardHandle, 1 - 31 * δ₂' / 32 ≤ ‖(p.1 : Euc 2)‖ →
      extMid (handleToEuc4 p) = (Qv.Q.cornerChart k).chart.scaledEmbed
        (v5cUTurnExt4D h δ₂' lam0 (handleToEuc4 p))) :
    ∃ (C_mid : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (v5cCapAIdx Qv k))) (r₁ : ℝ),
      0 < r₁ ∧ r₁ < 1 ∧
      Set.range C_mid.disc.framing ⊆
        Set.range (Qv.capSmooth k (v5cCapAIdx Qv k)).disc.framing ∪
          (Qv.Q.cornerChart k).chart.scaledEmbed ''
            {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2} ∧
      Disjoint (Set.range C_mid.disc.framing) (Set.range (Qv.Q.torusPuncture k).framing) ∧
      Disjoint (Set.range C_mid.disc.framing) (Set.range (Qv.Q.S.whitney k).core) ∧
      Disjoint (Set.range C_mid.disc.core) (Qv.Q.clifford k).torus ∧
      (∀ p : StandardHandle, r₁ ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
        ∃ z ∈ Metric.ball (0 : Euc4) 2,
          SwarmV5Geom.cliffR0 ^ 2 < SwarmV5Geom.cliffRhoSq z ∧
          C_mid.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed z) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ = 1 →
        ∃ z ∈ Metric.ball (0 : Euc4) 2,
          SwarmV5Geom.cliffR0 ^ 2 ≤ SwarmV5Geom.cliffRhoSq z ∧
          C_mid.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed z) := by
  let jA := v5cCapAIdx Qv k
  let C_A := Qv.capSmooth k jA
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hInj4 := C.scaledEmbed_injOn hR4.le
  have hPiece1 : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 1 - δ₁ →
      ∃ pf : StandardHandle, ‖(pf.1 : Euc 2)‖ = ‖(p.1 : Euc 2)‖ ∧
        extMid (handleToEuc4 p) = C_A.disc.framing pf := fun p hp => by
    let pf : StandardHandle :=
      (p.1, ⟨euc4SndCLM (v5cFlipLam lam0 (handleToEuc4 p)), mem_closedBall_zero_iff.mpr
        ((v5cFlipLam_snd_norm_le hlam0.le (by linarith) _).trans
          (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2))⟩)
    have hpf : handleToEuc4 pf = v5cFlipLam lam0 (handleToEuc4 p) := by
      change euc2ProdToEuc4 (p.1.1, euc4SndCLM (v5cFlipLam lam0 (handleToEuc4 p))) = _
      have hf' : euc4FstCLM (v5cFlipLam lam0 (handleToEuc4 p)) = p.1.1 := by
        rw [v5cFlipLam_fst, euc4FstCLM_handleToEuc4]
      rw [← hf']; exact euc2ProdToEuc4_euc4ToEuc2Prod _
    exact ⟨pf, rfl, (hEq1 p hp).trans (by rw [← hpf, C_A.disc.extMap_eq pf])⟩
  have hPiece2 : ∀ p : StandardHandle, 1 - δ₁ ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ ≤ 1 - 31 * δ₂' / 32 →
      let z' := v5cFlipLam lam0 (handleToEuc4 p)
      extMid (handleToEuc4 p) = C.scaledEmbed (swarmMeridianAExt (H_str z')) ∧
        H_str z' ∈ W_A ∧ ‖euc4FstCLM (H_str z')‖ < 5 / 4 ∧ ‖euc4SndCLM (H_str z')‖ < 9 / 8 ∧
        SwarmV5Geom.cliffRhoSq (swarmMeridianAExt (H_str z')) < (SwarmV5Geom.cliffR0 + δ) ^ 2 := fun p hlo hhi =>
    ⟨hEq2 p hlo hhi, hHstr_safe _ (by rw [v5cFlipLam_fst, euc4FstCLM_handleToEuc4]; exact hlo)
      (by rw [v5cFlipLam_fst, euc4FstCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
      ((v5cFlipLam_snd_norm_le hlam0.le (by linarith) _).trans
        (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2))⟩
  have hPiece3 : ∀ p : StandardHandle, 1 - 31 * δ₂' / 32 ≤ ‖(p.1 : Euc 2)‖ →
      extMid (handleToEuc4 p) = C.scaledEmbed (v5cUTurnExt4D h δ₂' lam0 (handleToEuc4 p)) := hEq3
  have hcont_h : Continuous handleToEuc4 :=
    contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hCA_rng : Set.range C_A.disc.framing = Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jA) := by
    rw [Qv.capSmooth_eq k jA]
  let C_mid : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) jA) :=
    { disc :=
        { framing := { toFun := fun p => extMid (handleToEuc4 p), continuous_toFun := hextMid_sm.continuous.comp hcont_h }
          agrees_boundary := fun p => by
            have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
            change extMid (handleToEuc4 p.1) = _
            rw [hPiece3 p.1 (by linarith), v5cUTurnExt4D_eq_on_boundary (by rw [euc4FstCLM_handleToEuc4]; exact hp1),
              hLift.basisA_map_eq k p]
            change C.scaledEmbed (swarmMeridianAExt (handleToEuc4 p.1)) =
              C.scaledEmbed ((swarmModelStage.toThickened.basisA swarmModelIdx0).map p)
            rw [← swarmModelMeridianA.agrees_boundary p]; rfl
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            change extMid (handleToEuc4 p) ∈ _ at hK
            by_cases h1 : ‖(p.1 : Euc 2)‖ ≤ 1 - δ₁
            · obtain ⟨pf, _, hEq⟩ := hPiece1 p h1; rw [hEq] at hK
              exact Set.disjoint_left.mp C_A.disc.disjoint_K ⟨pf, rfl⟩ hK
            · by_cases h2 : ‖(p.1 : Euc 2)‖ ≤ 1 - 31 * δ₂' / 32
              · obtain ⟨hEq, _, _, _, hrho⟩ := hPiece2 p (le_of_not_ge h1) h2; rw [hEq] at hK
                exact Set.disjoint_left.mp hδ_disj ⟨swarmMeridianAExt _, hrho, rfl⟩ (Or.inr hK)
              · rw [hPiece3 p (le_of_not_ge h2)] at hK
                have hreg := v5cUTurnExt4D_regular_and_clear hh0 hh1 hδ2'0 hδ2'1 hlam0 hlam1 hG_ok
                  (z := handleToEuc4 p) (by rw [euc4FstCLM_handleToEuc4]; linarith)
                  (by rw [euc4FstCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
                  (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
                exact Set.disjoint_left.mp hδ_disj
                  ⟨_, hreg.2.2.1.trans (by nlinarith [SwarmV5Geom.cliffR0_pos]), rfl⟩ (Or.inr hK)
          locally_injective := v5c_locally_injective_of_bij_fderiv hextMid_sm hbij
          extMap := extMid
          contMDiff_extMap := hextMid_sm
          extMap_eq := fun _ => rfl }
      bij_fderiv := hbij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ ⟨q, hqEq⟩
        have hp_lt1 : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hpOpen
        change _ = extMid (handleToEuc4 p) at hqEq
        have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        have hq_map : (preparedCapBoundary (Qv.Q.transverseSurface k) jA).map q =
            C.scaledEmbed (swarmMeridianAExt (handleToEuc4 q.1)) := by
          rw [hLift.basisA_map_eq k q]
          change C.scaledEmbed ((swarmModelStage.toThickened.basisA swarmModelIdx0).map q) = _
          rw [← swarmModelMeridianA.agrees_boundary q]; rfl
        by_cases h1 : ‖(p.1 : Euc 2)‖ ≤ 1 - δ₁
        · obtain ⟨pf, hpf_n, hEq⟩ := hPiece1 p h1
          exact Set.disjoint_left.mp C_A.open_disj_bdy
            ⟨pf, mem_ball_zero_iff.mpr (by linarith), hEq.symm.trans hqEq.symm⟩ ⟨q, rfl⟩
        · by_cases h2 : ‖(p.1 : Euc 2)‖ ≤ 1 - 31 * δ₂' / 32
          · obtain ⟨hEq, hWA, _, _, _⟩ := hPiece2 p (le_of_not_ge h1) h2; rw [hEq, hq_map] at hqEq
            let z' := v5cFlipLam lam0 (handleToEuc4 p)
            have hq_att : handleToEuc4 q.1 ∈ v5cAttachingEuc4 :=
              ⟨by rw [euc4FstCLM_handleToEuc4]; exact hq1,
               by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2⟩
            have hz_eq : handleToEuc4 q.1 = H_str z' := hWA_inj (hAtt_WA hq_att) hWA hqEq
            have hfst' : ‖euc4FstCLM z'‖ = ‖(p.1 : Euc 2)‖ := by dsimp only [z']; rw [v5cFlipLam_fst, euc4FstCLM_handleToEuc4]
            have hsnd' : ‖euc4SndCLM z'‖ ≤ 1 :=
              (v5cFlipLam_snd_norm_le hlam0.le (by linarith) _).trans
                (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
            have hH_lt1 : ‖euc4FstCLM (H z')‖ < 1 := hH_lt1_col z' (by linarith) (by linarith) hsnd'
            obtain ⟨t, ⟨ht0, ht1⟩, hconv⟩ := hHstr_conv z' (by linarith) (by linarith) hsnd'
            have hHstr_lt1 : ‖euc4FstCLM (H_str z')‖ < 1 := by
              rw [hconv, map_add, map_smul, map_smul]
              have htri := norm_add_le ((1 - t) • euc4FstCLM (H z')) (t • euc4FstCLM z')
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0, hfst'] at htri
              by_cases ht_eq : t = 0
              · subst ht_eq; linarith only [htri, hH_lt1]
              · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
                nlinarith only [ht_pos, ht1, hH_lt1, hp_lt1, htri]
            have h1' : ‖euc4FstCLM (H_str z')‖ = 1 := by rw [← hz_eq, euc4FstCLM_handleToEuc4]; exact hq1
            linarith
          · rw [hPiece3 p (le_of_not_ge h2), hq_map] at hqEq
            have hreg := v5cUTurnExt4D_regular_and_clear hh0 hh1 hδ2'0 hδ2'1 hlam0 hlam1 hG_ok
              (z := handleToEuc4 p) (by rw [euc4FstCLM_handleToEuc4]; linarith)
              (by rw [euc4FstCLM_handleToEuc4]; exact hp_lt1.le)
              (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
            have hq2 := (v5c_swarmMeridianAExt_clear_pos
              (z := handleToEuc4 q.1)
              (by rw [euc4FstCLM_handleToEuc4, hq1]; norm_num)
              (by rw [euc4SndCLM_handleToEuc4]; exact (mem_closedBall_zero_iff.mp q.1.2.2).trans (by norm_num))).1
            have hEq := hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hq2))
              (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hreg.2.2.2.2.2.2.1)) hqEq
            exact hreg.2.2.2.2.2.2.2.2.2 (by rw [euc4FstCLM_handleToEuc4]; exact hp_lt1) q.1 hq1 hEq.symm }
  refine ⟨C_mid, 1 - 3 * δ₂' / 8, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; change extMid (handleToEuc4 p) ∈ _
    by_cases h1 : ‖(p.1 : Euc 2)‖ ≤ 1 - δ₁
    · obtain ⟨pf, _, hEq⟩ := hPiece1 p h1; left; exact ⟨pf, hEq.symm⟩
    · by_cases h2 : ‖(p.1 : Euc 2)‖ ≤ 1 - 31 * δ₂' / 32
      · obtain ⟨hEq, _, _, _, hrho⟩ := hPiece2 p (le_of_not_ge h1) h2; right; exact ⟨_, hrho, hEq.symm⟩
      · rw [hPiece3 p (le_of_not_ge h2)]; right
        have hreg := v5cUTurnExt4D_regular_and_clear hh0 hh1 hδ2'0 hδ2'1 hlam0 hlam1 hG_ok
          (z := handleToEuc4 p) (by rw [euc4FstCLM_handleToEuc4]; linarith)
          (by rw [euc4FstCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
          (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
        exact ⟨_, hreg.2.2.1.trans (by nlinarith [SwarmV5Geom.cliffR0_pos]), rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hqEq⟩
    change _ = extMid (handleToEuc4 p) at hqEq
    have hqp : (Qv.Q.torusPuncture k).framing q = C.scaledEmbed (swarmModelPuncture.framing q) :=
      hLift.puncture_framing_eq k q
    have hq2 : swarmModelPuncture.framing q ∈ Metric.ball (0 : Euc4) 2 := by
      rw [← swarmModelPuncture.extMap_eq q]; exact swarmModelPunctureExt_mem_ball2 _
    by_cases h1 : ‖(p.1 : Euc 2)‖ ≤ 1 - δ₁
    · obtain ⟨pf, _, hEq⟩ := hPiece1 p h1
      exact Set.disjoint_left.mp (Qv.cap_puncture_clear k k jA)
        (hCA_rng ▸ ⟨pf, hEq.symm.trans hqEq.symm⟩) ⟨q, rfl⟩
    · by_cases h2 : ‖(p.1 : Euc 2)‖ ≤ 1 - 31 * δ₂' / 32
      · obtain ⟨hEq, _, h54, h98, _⟩ := hPiece2 p (le_of_not_ge h1) h2; rw [hEq, hqp] at hqEq
        have hcl := v5c_swarmMeridianAExt_clear_pos h54.le h98.le
        have hEq' := hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hq2))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hcl.1)) hqEq
        have hneg := (swarmModelPuncture_framing_neg q).2; rw [hEq'] at hneg; linarith [hcl.2.1]
      · rw [hPiece3 p (le_of_not_ge h2), hqp] at hqEq
        have hreg := v5cUTurnExt4D_regular_and_clear hh0 hh1 hδ2'0 hδ2'1 hlam0 hlam1 hG_ok
          (z := handleToEuc4 p) (by rw [euc4FstCLM_handleToEuc4]; linarith)
          (by rw [euc4FstCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
          (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
        have hEq' := hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hq2))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hreg.2.2.2.2.2.2.1)) hqEq
        have hneg := (swarmModelPuncture_framing_neg q).2; rw [hEq'] at hneg; linarith [hreg.2.2.2.1]
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hW
    change extMid (handleToEuc4 p) ∈ _ at hW
    by_cases h1 : ‖(p.1 : Euc 2)‖ ≤ 1 - δ₁
    · obtain ⟨pf, _, hEq⟩ := hPiece1 p h1; rw [hEq] at hW
      exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k jA)
        (hCA_rng ▸ ⟨pf, rfl⟩) (Set.mem_iUnion.mpr ⟨k, hW⟩)
    · by_cases h2 : ‖(p.1 : Euc 2)‖ ≤ 1 - 31 * δ₂' / 32
      · obtain ⟨hEq, _, h54, h98, hrho⟩ := hPiece2 p (le_of_not_ge h1) h2; rw [hEq] at hW
        have hcl := v5c_swarmMeridianAExt_clear_pos h54.le h98.le
        exact Set.disjoint_left.mp hδ_whit ⟨_, ⟨hrho, hcl.2.2.1.le⟩, rfl⟩ hW
      · rw [hPiece3 p (le_of_not_ge h2)] at hW
        have hreg := v5cUTurnExt4D_regular_and_clear hh0 hh1 hδ2'0 hδ2'1 hlam0 hlam1 hG_ok
          (z := handleToEuc4 p) (by rw [euc4FstCLM_handleToEuc4]; linarith)
          (by rw [euc4FstCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
          (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
        have hz3 := v5cUTurnExt4D_z3_gt_1_64
          (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
          hreg.2.2.2.2.1 hreg.2.2.2.2.2.1
        exact Set.disjoint_left.mp hδ_whit
          ⟨_, ⟨hreg.2.2.1.trans (by nlinarith [SwarmV5Geom.cliffR0_pos]), hz3.le⟩, rfl⟩ hW
  · rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hT
    let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    change extMid (handleToEuc4 p) ∈ _ at hT
    by_cases h1 : ‖(u : Euc 2)‖ ≤ 1 - δ₁
    · have hfl0 : v5cFlipLam lam0 (handleToEuc4 p) = handleToEuc4 p := by
        rw [v5cFlipLam_apply, euc4FstCLM_handleToEuc4, euc4SndCLM_handleToEuc4]
        apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
        ext i; fin_cases i <;> simp [p]
      have hEq : extMid (handleToEuc4 p) = C_A.disc.core u := by
        rw [hEq1 p h1, hfl0, C_A.disc.extMap_eq p]; rfl
      rw [hEq] at hT
      exact Set.disjoint_left.mp (v5c_capA_core_disj_clifford_torus Qv hLift k) ⟨u, rfl⟩ hT
    · rw [Qv.Q.clifford_torus k] at hT; rcases hT with ⟨w, hwCT, hwEq⟩
      by_cases h2 : ‖(u : Euc 2)‖ ≤ 1 - 31 * δ₂' / 32
      · obtain ⟨hEq, _, h54, h98, _⟩ := hPiece2 p (le_of_not_ge h1) h2; rw [hEq] at hwEq
        have hcl := v5c_swarmMeridianAExt_clear_pos h54.le h98.le
        have hzw := hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (SwarmV5Geom.v5geom_cliffordTorus_subset_ball2 hwCT)))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hcl.1)) hwEq
        rw [← hzw, SwarmV5Geom.v5geom_cliffordTorus_rho0 hwCT] at hcl; exact lt_irrefl 0 hcl.2.2.2
      · rw [hPiece3 p (le_of_not_ge h2)] at hwEq
        have hreg := v5cUTurnExt4D_regular_and_clear hh0 hh1 hδ2'0 hδ2'1 hlam0 hlam1 hG_ok
          (z := handleToEuc4 p) (by rw [euc4FstCLM_handleToEuc4]; linarith)
          (by rw [euc4FstCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp u.2)
          (by rw [euc4SndCLM_handleToEuc4]; change ‖(0 : Euc 2)‖ ≤ 1; rw [norm_zero]; exact zero_le_one)
        have hzw := hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (SwarmV5Geom.v5geom_cliffordTorus_subset_ball2 hwCT)))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hreg.2.2.2.2.2.2.1)) hwEq
        have hgt := hreg.2.1
        rw [← hzw, SwarmV5Geom.v5geom_cliffordTorus_rho0 hwCT] at hgt
        nlinarith [SwarmV5Geom.cliffR0_pos]
  · intro p hp_lo hp_hi
    have hreg := v5cUTurnExt4D_regular_and_clear hh0 hh1 hδ2'0 hδ2'1 hlam0 hlam1 hG_ok
      (z := handleToEuc4 p) (by rw [euc4FstCLM_handleToEuc4]; linarith)
      (by rw [euc4FstCLM_handleToEuc4]; exact hp_hi.le)
      (by rw [euc4SndCLM_handleToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2)
    exact ⟨v5cUTurnExt4D h δ₂' lam0 (handleToEuc4 p), hreg.2.2.2.2.2.2.1,
      hreg.2.2.2.2.2.2.2.1 (by rw [euc4FstCLM_handleToEuc4]; exact hp_lo)
        (by rw [euc4FstCLM_handleToEuc4]; exact hp_hi),
      hPiece3 p (by linarith)⟩
  · intro p hp1
    have hEq := v5cUTurnExt4D_eq_on_boundary (h := h) (δ₂ := δ₂') (lam0 := lam0)
      (by rw [euc4FstCLM_handleToEuc4]; exact hp1)
    refine ⟨swarmMeridianAExt (handleToEuc4 p),
      (v5c_swarmMeridianAExt_clear_pos (by rw [euc4FstCLM_handleToEuc4, hp1]; norm_num)
        (by rw [euc4SndCLM_handleToEuc4]; exact (mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))).1, ?_, ?_⟩
    · obtain ⟨hn1, hn2⟩ := v5c_swarmMeridianAExt_norms (z := handleToEuc4 p)
        (by rw [euc4SndCLM_handleToEuc4]; exact (mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
      rw [euc4FstCLM_handleToEuc4, hp1, one_mul] at hn1
      unfold SwarmV5Geom.cliffRhoSq; rw [hn1, hn2, SwarmV5Geom.cliffR0_sq]
      set c := Real.cos (euc4SndCLM (handleToEuc4 p) 1 / 8)
      set s := Real.sin (euc4SndCLM (handleToEuc4 p) 1 / 8)
      have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      nlinarith
    · change extMid (handleToEuc4 p) = _; rw [hPiece3 p (by linarith), hEq]

/-- Step A of Case 2: straightens the collar, sets U-turn margins, calls `v5c_case2_build_extMid`,
and delegates packaging to `v5c_case2_package_mid_cap`. -/
private lemma v5c_outward_capA_case2_build_mid
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {Z_fix : Set M}
    (φ : OpenChart4D_A4 M)
    (hφ_map : φ.map = (Qv.Q.cornerChart k).chart.scaledEmbed)
    (hφ_dom : φ.dom = Metric.ball (0 : Euc4) 4)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_disj : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2})
      (Z_fix ∪ stage3WhitneyObstacle P Qv.Q.S.F'))
    (hδ_whit : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2 ∧ (1 / 64 : ℝ) ≤ z 3})
      (Set.range (Qv.Q.S.whitney k).core))
    {W_A W : Set Euc4} {H : Euc4 → Euc4}
    (hWA_open : IsOpen W_A) (hAtt_WA : v5cAttachingEuc4 ⊆ W_A)
    (hWA_ok : ∀ z ∈ W_A, swarmMeridianAExt z ∈ Metric.ball (0 : Euc4) 2 ∧
      Function.Bijective (fderiv ℝ swarmMeridianAExt z))
    (hWA_inj : Set.InjOn ((Qv.Q.cornerChart k).chart.scaledEmbed ∘ swarmMeridianAExt) W_A)
    (hW_open : IsOpen W) (hAtt_W : v5cAttachingEuc4 ⊆ W)
    (hH_cd : ContDiffOn ℝ ∞ H W)
    (hH_in : ∀ z ∈ W, H z ∈ W_A ∧
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmMeridianAExt (H z)) =
        (Qv.capSmooth k (v5cCapAIdx Qv k)).disc.extMap z)
    (hH_id : ∀ z ∈ v5cAttachingEuc4, H z = z)
    (hpos : ∀ z ∈ v5cAttachingEuc4,
      0 < inner ℝ (euc4FstCLM z) (euc4FstCLM (fderiv ℝ H z (euc2ProdToEuc4 (euc4FstCLM z, 0))))) :
    ∃ (C_mid : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (v5cCapAIdx Qv k))) (r₁ : ℝ),
      0 < r₁ ∧ r₁ < 1 ∧
      Set.range C_mid.disc.framing ⊆
        Set.range (Qv.capSmooth k (v5cCapAIdx Qv k)).disc.framing ∪
          (Qv.Q.cornerChart k).chart.scaledEmbed ''
            {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2} ∧
      Disjoint (Set.range C_mid.disc.framing) (Set.range (Qv.Q.torusPuncture k).framing) ∧
      Disjoint (Set.range C_mid.disc.framing) (Set.range (Qv.Q.S.whitney k).core) ∧
      Disjoint (Set.range C_mid.disc.core) (Qv.Q.clifford k).torus ∧
      (∀ p : StandardHandle, r₁ ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
        ∃ z ∈ Metric.ball (0 : Euc4) 2,
          SwarmV5Geom.cliffR0 ^ 2 < SwarmV5Geom.cliffRhoSq z ∧
          C_mid.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed z) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ = 1 →
        ∃ z ∈ Metric.ball (0 : Euc4) 2,
          SwarmV5Geom.cliffR0 ^ 2 ≤ SwarmV5Geom.cliffRhoSq z ∧
          C_mid.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed z) := by
  let jA := v5cCapAIdx Qv k
  let C_A := Qv.capSmooth k jA
  obtain ⟨ε₁, hε₁0, hε₁4, hε₁_ok⟩ := v5c_collar_norm_sign_of_radial_deriv hW_open hAtt_W hH_cd hH_id
    (sgn := 1) fun z hz => by have := hpos z hz; linarith
  let U_safe : Set Euc4 := W_A ∩
    {z : Euc4 | ‖euc4FstCLM z‖ < 5 / 4 ∧ ‖euc4SndCLM z‖ < 9 / 8 ∧
      SwarmV5Geom.cliffRhoSq (swarmMeridianAExt z) < (SwarmV5Geom.cliffR0 + δ) ^ 2}
  have hUsafe_open : IsOpen U_safe :=
    hWA_open.inter ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
        (isOpen_lt (SwarmV5Geom.continuous_cliffRhoSq.comp contDiff_swarmMeridianAExt.continuous) continuous_const)))
  have hAtt_Usafe : v5cAttachingEuc4 ⊆ U_safe := fun z hz => by
    refine ⟨hAtt_WA hz, by linarith [hz.1], by linarith [hz.2], ?_⟩
    obtain ⟨hn1, hn2⟩ := v5c_swarmMeridianAExt_norms (hz.2.trans (by norm_num))
    rw [hz.1, one_mul] at hn1
    unfold SwarmV5Geom.cliffRhoSq; rw [hn1, hn2]
    set c := Real.cos (euc4SndCLM z 1 / 8); set s := Real.sin (euc4SndCLM z 1 / 8)
    have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hEq : (1 + (c + s) / 64 - 1) ^ 2 + (1 + (c - s) / 64 - 1) ^ 2 = SwarmV5Geom.cliffR0 ^ 2 := by
      rw [SwarmV5Geom.cliffR0_sq]
      calc (1 + (c + s) / 64 - 1) ^ 2 + (1 + (c - s) / 64 - 1) ^ 2
          = 2 * (c ^ 2 + s ^ 2) / 64 ^ 2 := by ring
        _ = 2 / 64 ^ 2 := by rw [hsc]; ring
    rw [hEq]; nlinarith [SwarmV5Geom.cliffR0_pos]
  obtain ⟨ε_safe, hεs0, hεs_ok⟩ :=
    v5c_exists_compact_thickening_subset_open v5cAttachingEuc4_isCompact hUsafe_open hAtt_Usafe
  let ε_rad : ℝ := min ε₁ (ε_safe / 2)
  have hεr0 : 0 < ε_rad := lt_min hε₁0 (half_pos hεs0)
  let W' : Set Euc4 := W ∩ {z : Euc4 | 1 - ε_rad < ‖euc4FstCLM z‖}
  have hW'_open : IsOpen W' := hW_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
  have hAtt_W' : v5cAttachingEuc4 ⊆ W' := fun z hz => ⟨hAtt_W hz, by change 1 - ε_rad < ‖euc4FstCLM z‖; linarith [hz.1]⟩
  obtain ⟨δ₁, δ₂, H_str, hδ2_0, hδ2_lt_δ1, hδ1_4, hCol_W', hHstr_cd, hHstr_in, hHstr_out, hHstr_ok⟩ :=
    v5c_exists_collar_straighten_4d hW'_open hAtt_W' (hH_cd.mono inter_subset_left) hH_id hpos (half_pos hεs0)
  have hδ1_lt_εr : δ₁ < ε_rad := by
    let zt : Euc4 := euc2ProdToEuc4 ((1 - δ₁) • torusBaseE0, 0)
    have hzt : zt ∈ {z : Euc4 | 1 - δ₁ ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} := by
      refine ⟨?_, ?_, ?_⟩
      · rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, norm_torusBaseE0, mul_one, Real.norm_of_nonneg (by linarith)]
      · rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, norm_torusBaseE0, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
      · rw [euc4SndCLM_euc2ProdToEuc4, norm_zero]; exact zero_le_one
    have hmem := (hCol_W' hzt).2
    change 1 - ε_rad < ‖euc4FstCLM zt‖ at hmem
    rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, norm_torusBaseE0, mul_one, Real.norm_of_nonneg (by linarith)] at hmem
    linarith
  have hδ1_lt_ε1 : δ₁ < ε₁ := hδ1_lt_εr.trans_le (min_le_left _ _)
  have hδ1_lt_εs2 : δ₁ < ε_safe / 2 := hδ1_lt_εr.trans_le (min_le_right _ _)
  have hHstr_Usafe : ∀ z : Euc4, 1 - δ₁ ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
      H_str z ∈ U_safe := fun z hlo hhi hw => by
    have hu_pos : 0 < ‖euc4FstCLM z‖ := by linarith
    let zp : Euc4 := euc2ProdToEuc4 (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z, euc4SndCLM z)
    have hzp_att : zp ∈ v5cAttachingEuc4 :=
      ⟨by rw [euc4FstCLM_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
            inv_mul_cancel₀ hu_pos.ne'],
       by rw [euc4SndCLM_euc2ProdToEuc4]; exact hw⟩
    have hdist_zp : ‖z - zp‖ = 1 - ‖euc4FstCLM z‖ := by
      have hsub : z - zp = euc2ProdToEuc4 ((1 - ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z, 0) := by
        ext i; fin_cases i <;> simp [zp, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, sub_smul]
      rw [hsub]
      have hsq := euc4_norm_sq_eq_fst_snd (euc2ProdToEuc4 ((1 - ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z, (0 : Euc 2)))
      rw [euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
      have hn : ‖(1 - ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z‖ = 1 - ‖euc4FstCLM z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
          have : 1 ≤ ‖euc4FstCLM z‖⁻¹ := (one_le_inv₀ hu_pos).mpr hhi; linarith)]
        field_simp [hu_pos.ne']; ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((1 - ‖euc4FstCLM z‖⁻¹) • euc4FstCLM z, (0 : Euc 2)))]
    apply hεs_ok zp hzp_att
    rw [Metric.mem_ball, dist_eq_norm]
    have htri := norm_add_le (H_str z - z) (z - zp); rw [sub_add_sub_cancel] at htri
    linarith [(hHstr_ok z hlo hhi hw).2.1, hdist_zp]
  let h : ℝ := min (δ / 3) (1 / 64)
  have hh0 : 0 < h := lt_min (by linarith) (by norm_num)
  have hh1 : h ≤ 1 / 64 := min_le_right _ _
  have h2h_lt_δ : 2 * h < δ := by linarith [min_le_left (δ / 3) (1 / 64)]
  let δ₂' : ℝ := min δ₂ (1 / 1024)
  have hδ2'0 : 0 < δ₂' := lt_min hδ2_0 (by norm_num)
  have hδ2'1 : δ₂' ≤ 1 / 1024 := min_le_right _ _
  have hδ2'_le_δ2 : δ₂' ≤ δ₂ := min_le_left _ _
  obtain ⟨lam0, hlam0, hlam1, hG_ok⟩ := v5c_exists_uturn_lam0 hh0 hh1 hδ2'0 hδ2'1
  let U₁ : Set Euc4 := W' ∩ {z | 1 / 2 < ‖euc4FstCLM z‖} ∩ H_str ⁻¹' W_A
  have hU₁_open : IsOpen U₁ := by
    have hdom : IsOpen (W' ∩ {z : Euc4 | 1 / 2 < ‖euc4FstCLM z‖}) :=
      hW'_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
    rw [isOpen_iff_mem_nhds]; intro z ⟨hzdom, hzWA⟩
    exact Filter.inter_mem (hdom.mem_nhds hzdom)
      ((hHstr_cd.contDiffAt (hdom.mem_nhds hzdom)).continuousAt.preimage_mem_nhds (hWA_open.mem_nhds hzWA))
  let K₁ : Set Euc4 := {z : Euc4 | 1 - δ₁ ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hK₁_cpt : IsCompact K₁ :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))) fun z hz => by
      rw [mem_closedBall_zero_iff]; have hsq := euc4_norm_sq_eq_fst_snd z
      nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z), hz.2.1, hz.2.2]
  obtain ⟨ρ₁, hρ₁0, hρ₁_ok⟩ := v5c_exists_compact_thickening_subset_open hK₁_cpt hU₁_open fun z hz =>
    ⟨⟨hCol_W' hz, by change 1 / 2 < ‖euc4FstCLM z‖; linarith only [hz.1, hδ1_4]⟩, (hHstr_Usafe z hz.1 hz.2.1 hz.2.2).1⟩
  obtain ⟨ρ₂, hρ₂0, hρ₂_ok⟩ := v5c_exists_box_margin_uturn hδ2'0 (by linarith only [hδ2'1])
    (contDiffOn_v5cUTurnExt4D h δ₂' lam0).continuousOn fun z hlo hhi hw =>
      (v5cUTurnExt4D_regular_and_clear hh0 hh1 hδ2'0 hδ2'1 hlam0 hlam1 hG_ok hlo hhi hw).2.2.2.2.2.2.1
  let η_u : ℝ := min (min (ρ₁ / 4) (ρ₂ / 4)) (δ₁ / 4)
  have hηu0 : 0 < η_u := lt_min (lt_min (by linarith only [hρ₁0]) (by linarith only [hρ₂0])) (by linarith only [hδ2_0, hδ2_lt_δ1])
  have hηu_ρ1 : 2 * η_u < ρ₁ := by
    have h1 : η_u ≤ ρ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [h1, hρ₁0]
  have hηu_ρ2 : η_u ≤ ρ₂ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hηu_lt : η_u < δ₁ / 2 := by
    have h1 : η_u ≤ δ₁ / 4 := min_le_right _ _
    linarith only [h1, hδ2_0, hδ2_lt_δ1]
  let R_u2 : ℝ := 1 + η_u; let R_w2 : ℝ := 1 + η_u
  have hBox1 : ∀ z : Euc4, 1 - δ₁ - η_u ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ R_w2 →
      z ∈ W' ∧ H_str z ∈ W_A := fun z hlo hhi hw => by
    obtain ⟨z₀, hz₀, hd⟩ := v5c_annulus_proj_dist (a := 1 - δ₁) (b := 1) (e := η_u)
      (by linarith only [hδ1_4]) (by linarith only [hδ2_0, hδ2_lt_δ1]) hηu0
      z hlo (by linarith only [hhi, hηu0]) hw (by linarith only [hlo, hδ1_4, hηu_lt])
    have hmem := hρ₁_ok z₀ hz₀ (by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hd, hηu_ρ1])
    exact ⟨hmem.1.1, hmem.2⟩
  have hBox2 : ∀ z : Euc4, 1 - δ₂' ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ R_u2 → ‖euc4SndCLM z‖ ≤ R_w2 →
      v5cUTurnExt4D h δ₂' lam0 z ∈ φ.dom := fun z hlo hhi hw => by
    rw [hφ_dom]
    exact hρ₂_ok z hlo (by dsimp only [R_u2] at hhi; linarith only [hhi, hηu_ρ2])
      (by dsimp only [R_w2] at hw; linarith only [hw, hηu_ρ2])
  obtain ⟨extMid, hextMid_sm, hbij, hEq1, hEq2, hEq3⟩ := v5c_case2_build_extMid C_A φ
    (f_merid := swarmMeridianAExt) (f_uturn := v5cUTurnExt4D h δ₂' lam0) (H_str := H_str)
    hδ1_4 hδ2'0 (lt_of_le_of_lt hδ2'_le_δ2 hδ2_lt_δ1) hηu0 hηu_lt (by dsimp only [R_u2]; linarith only [hηu0])
    (by dsimp only [R_w2]; linarith only [hηu0]) hlam0 hlam1 hW'_open contDiff_swarmMeridianAExt
    (contDiffOn_v5cUTurnExt4D h δ₂' lam0) hHstr_cd hBox1 hBox2
    (fun z hz => ⟨by rw [hφ_dom]; exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hWA_ok z hz).1, (hWA_ok z hz).2⟩)
    (fun z hlo hhi hw => (hHstr_ok z hlo hhi hw).2.2.2)
    (fun z hlo hhi hw => (v5cUTurnExt4D_regular_and_clear hh0 hh1 hδ2'0 hδ2'1 hlam0 hlam1 hG_ok hlo hhi hw).1)
    (fun z hlo hhi hw => by
      rw [hφ_map, hHstr_in z hhi, (hH_in z (hBox1 z hlo (by linarith only [hhi, hδ2_0, hδ2_lt_δ1]) hw).1.1).2])
    (fun z hlo hhi => by
      rw [v5cUTurnExt4D_eq_on_inner hδ2'0 hδ2'1 hlo hhi,
        hHstr_out (v5cFlipLam lam0 z) (by rw [v5cFlipLam_fst]; linarith only [hlo, hδ2'_le_δ2]), v5cFlipLam_apply])
  exact v5c_case2_package_mid_cap Qv hLift k hδ0 hδ_disj hδ_whit hAtt_WA hWA_inj
    hδ1_4 hδ2'0 hδ2'1 (lt_of_le_of_lt hδ2'_le_δ2 hδ2_lt_δ1) hh0 hh1 h2h_lt_δ hlam0 hlam1 hG_ok
    (fun z hlo hhi hw => by
      have hs := (hε₁_ok z (by linarith only [hlo, hδ1_lt_ε1]) hhi hw).2.1
      nlinarith only [hs, norm_nonneg (euc4FstCLM (H z))])
    (fun z hlo hhi hw => (hHstr_ok z hlo hhi hw).2.2.1)
    (fun z hlo hhi hw => by
      have hUs := hHstr_Usafe z hlo hhi hw
      exact ⟨hUs.1, hUs.2.1, hUs.2.2.1, hUs.2.2.2⟩)
    hextMid_sm hbij hEq1
    (fun p hlo hhi => (hEq2 p hlo hhi).trans (by rw [hφ_map]))
    (fun p hlo => (hEq3 p hlo).trans (by rw [hφ_map]))

/-- **Universal Outward A-Cap Repair (`v5c_exists_outward_capA_universal`)**:
Unconditionally repairs `Qv.capSmooth k A` into a full outward A-cap clearing `D_thick k`,
ALL `SwarmV5.swarmLiftParTorus Qv hLift k`, `torusPuncture k`, and `whitney k .core`,
for ANY closed `Z_fix ⊆ M` disjoint from `D_thick k ∪ Set.range (Qv.Q.torusPuncture k).framing`! -/
theorem v5c_exists_outward_capA_universal
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {Z_fix : Set M} (hZ_cl : IsClosed Z_fix)
    (hZ_disj : Disjoint ((Qv.Q.transverseSurface k).body.thickening ∪
      Set.range (Qv.Q.torusPuncture k).framing) Z_fix) :
    Nonempty (V5COutwardCapAData Qv hLift k Z_fix) := by
  obtain ⟨δ_z, hδz0, hδz16, hδz_disj⟩ := SwarmV5Geom.exists_delta_clifford_nhd_disj_closed Qv hLift k
    (hZ_cl.union (SwarmV5Geom.v5geom_isClosed_stage3WhitneyObstacle Qv.Q.S))
    (Disjoint.union_right hZ_disj (Disjoint.union_left (Qv.Q.transverseSurface k).body.disjoint_K
      (Qv.Q.torusPuncture k).disjoint_K))
  obtain ⟨δ_w, hδw0, hδw16, hδw_disj⟩ := v5c_exists_delta_whitney_z3_clear Qv hLift k
  let δ : ℝ := min δ_z δ_w
  have hδ0 : 0 < δ := lt_min hδz0 hδw0
  have hδ16 : δ ≤ 1 / 16 := (min_le_left _ _).trans hδz16
  have hsq_z : (SwarmV5Geom.cliffR0 + δ) ^ 2 ≤ (SwarmV5Geom.cliffR0 + δ_z) ^ 2 := by
    nlinarith only [SwarmV5Geom.cliffR0_pos, hδ0, min_le_left δ_z δ_w]
  have hsq_w : (SwarmV5Geom.cliffR0 + δ) ^ 2 ≤ (SwarmV5Geom.cliffR0 + δ_w) ^ 2 := by
    nlinarith only [SwarmV5Geom.cliffR0_pos, hδ0, min_le_right δ_z δ_w]
  have hδ_disj : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2})
      (Z_fix ∪ stage3WhitneyObstacle P Qv.Q.S.F') :=
    hδz_disj.mono_left (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, show SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ_z) ^ 2 from lt_of_lt_of_le hz hsq_z, rfl⟩)
  have hδ_whit : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      {z : Euc4 | SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ) ^ 2 ∧ (1 / 64 : ℝ) ≤ z 3})
      (Set.range (Qv.Q.S.whitney k).core) :=
    hδw_disj.mono_left (by
      rintro _ ⟨z, ⟨hz1, hz3⟩, rfl⟩
      exact ⟨z, ⟨show SwarmV5Geom.cliffRhoSq z < (SwarmV5Geom.cliffR0 + δ_w) ^ 2 from lt_of_lt_of_le hz1 hsq_w, hz3⟩, rfl⟩)
  obtain ⟨W_A, W, _, H, hWA_open, hAtt_WA, hWA_ok, hWA_inj, _, _, _, hW_open, hAtt_W, hH_cd, hH_in, hH_att⟩ :=
    v5c_exists_pullback_capA_collar Qv hLift k
  rcases v5c_collar_pullback_dichotomy hW_open hAtt_W hH_cd
      (fun z hz => (hH_att z hz).1) (fun z hz => (hH_att z hz).2) with hneg | hpos
  · exact v5c_outward_capA_case1 Qv hLift k hδ0 hδ16 hδ_disj hWA_ok hW_open hAtt_W hH_cd hH_in
      (fun z hz => (hH_att z hz).1) hneg
  · obtain ⟨C_mid, r₁, hr₁0, hr₁1, hMid_sub, hMid_punc, hMid_whit, hMid_tor, hMid_out, hMid_bdy⟩ :=
      v5c_outward_capA_case2_build_mid Qv hLift k
        (OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four) rfl rfl
        hδ0 hδ_disj hδ_whit hWA_open hAtt_WA hWA_ok hWA_inj
        hW_open hAtt_W hH_cd hH_in (fun z hz => (hH_att z hz).1) hpos
    obtain ⟨C_outA, hout_sub, hout_punc, hout_whit, hout_body, hout_par⟩ :=
      v5c_outward_capA_finish_from_collar Qv hLift k hδ0 hδ16 hδ_disj C_mid hr₁0 hr₁1
        hMid_sub hMid_punc hMid_whit hMid_tor hMid_out hMid_bdy
    exact ⟨⟨δ, hδ0, hδ16, hδ_disj, C_outA, hout_sub, hout_punc, hout_whit, hout_body, hout_par⟩⟩

end UniversalOutwardCapA

#print axioms v5c_exists_outward_capA_universal

end SwarmV5Close

end Poincare4DModern.Core
