import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06B1_VertCorridorKeepClosedEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 06B2: Open Wing Collars, `C^∞` Radial Push-Out & 1D-Sard Wall Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_06B2_WingCollarAnd1DSardClear4D`)

Provides the exact geometric & differential-topological machinery that eliminates the multi-step
`b_B` wall obstruction across BOTH Pass 1B (Stage-1 `.parallelTorus`) and Pass 2 (Stage-2):

1. **`s32cParTorusWingCollar` & `s32c_wing_collar_exists_single` / `s32c_wing_collar_family_finite`**:
   For every `.parallelTorus m` Stage-1 puncture `(l, j)` satisfying `SwarmOblig2BStage1KindClear`
   and `V0Stage1ExtClear`, constructs `ε_par > 0` and the open wing collar
   `W_wing(l, j) := (S1.t l).torusMap j '' {Q > (7/16)^2 ∧ 1 < ‖v‖ < 1 + 3*ε_par ∧ 3/8 < |v 1|}`:
   - `W_wing(l, j)` is **open** in `M`,
   - `W_wing(l, j)` is **100% disjoint from `s32cStage1Obstacle Qv hLift S1 S2_r1`** (including
     `v0Stage4Obs_noCapBdy Qv`, ALL Stage-1 `S1.T l'`, AND ALL Stage-2 `(S2_r1.GA/GB l' j').bodyCarrier`,
     even `(l, j)`'s own `GA l j` and `GB l j`, because `torusBasisA/BMap` both satisfy `|v 1| ≤ 1/8 < 3/8`!),
     and disjoint from `v6StepDKMB Qv W.M_B` and all foreign `b_A k ∪ b_B k` (`k ≠ m`),
   - Every `b_B` hit on `(S1.t l).torusMap j`'s open collar `1 < ‖v‖ < 1 + 3*ε_par` automatically
     satisfies `(7/16)^2 < Q(θ, φ)` and `1/2 < |v 1|` (`v 0 = -(stripDeriv (v 1))⁻¹`), hence lies
     inside `W_wing(l, j)` (so `K_bB_out := v6StepDKbB Qv \ ⋃ W_wing` is a fixed **closed** obstacle!).
2. **`s32c_smooth_radial_pushout_torus`**:
   `C^∞` trimmed-torus radial push-out `P_ε : M → M` pushing `{Q ≥ 1/16 + η_Q, r_lo ≤ ‖v‖ ≤ 1 + 2*ε}`
   out to `{1 + ε ≤ ‖v'‖ ≤ 1 + 2*ε}` smoothly off `{‖v‖ ≤ r_lo / 2}`.
3. **`s32c_distinct_x_shift_hits_off_vertSegs`**:
   Upgrades `S32C_06B1.s32c_exists_horiz_shift_off_vertSegs` so the shifted hit points `φ '' P_hit`
   both avoid `s32cVertSegSet P_MB` AND have pairwise distinct `x`-coordinates, while fixing `P_MB`
   pointwise and staying supported inside `W_V ∩ parabLensInt2D`!
4. **`s32c_clear_KbB_on_compact_1D_single_wing` & `s32c_clear_KbB_on_compact_1D_in_Wwing`**:
   1D-Sard `v 0`-shift + local `θ`-rotation clearing `v6StepDKbB Qv` off any compact 1D vertical-segment
   union `K_1D` while fixing `K_fix` and modifying points ONLY inside `⋃ W_wing a`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace MeasureTheory
open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

/-! ## Section 1: Open Wing Collars `s32cParTorusWingCollar` & Closed `K_bB_out` -/

section OpenWingCollars

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Helper: image of an open subset `V ⊆ U` under a `C^∞` local diffeomorphism `G : Euc4 → M` on
open `U ⊆ Euc4` is open in `M`. -/
lemma s32c_isOpen_image_of_localDiffeo4D
    {G : Euc4 → M} {U V : Set Euc4}
    (hU_open : IsOpen U) (hV_open : IsOpen V) (hVU : V ⊆ U)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G U)
    (hG_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z)) :
    IsOpen (G '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzV, rfl⟩
  let e := chartAt Euc4 (G z)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
  have hGz_src : G z ∈ e.source := mem_chart_source Euc4 (G z)
  have hG_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G z :=
    hG_cd.contMDiffAt (hU_open.mem_nhds (hVU hzV))
  have heG_cd : ContDiffAt ℝ ∞ (e ∘ G) z :=
    contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hGz_src)).comp z hG_at)
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) z).toLinearMap (hG_bij z (hVU hzV))).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (e ∘ G) (L : Euc4 →L[ℝ] Euc4) z :=
    heG_cd.hasStrictFDerivAt_fderiv (by simp)
  let φ := hstrict.toOpenPartialHomeomorph (e ∘ G)
  have hz_src : z ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hG_pre : G ⁻¹' e.source ∈ 𝓝 z :=
    hG_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hGz_src)
  obtain ⟨W₀, hW₀_sub, hW₀_open, hz_W₀⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem (hV_open.mem_nhds hzV)
      (Filter.inter_mem (φ.open_source.mem_nhds hz_src) hG_pre))
  have hW₀_src : W₀ ⊆ φ.source := fun w hw => (hW₀_sub hw).2.1
  have hImg_open : IsOpen ((e ∘ G) '' W₀) := by
    have hEq : (e ∘ G) '' W₀ = φ '' W₀ := rfl
    rw [hEq]
    exact φ.isOpen_image_of_subset_source hW₀_open hW₀_src
  have hPre_open : IsOpen (e.source ∩ e ⁻¹' ((e ∘ G) '' W₀)) :=
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source hImg_open
  have hGz_mem : G z ∈ e.source ∩ e ⁻¹' ((e ∘ G) '' W₀) :=
    ⟨hGz_src, ⟨z, hz_W₀, rfl⟩⟩
  refine Filter.mem_of_superset (hPre_open.mem_nhds hGz_mem) ?_
  rintro y ⟨hy_src, w, hw, hEq⟩
  have hy_eq : G w = y := e.injOn (hW₀_sub hw).2.2 hy_src hEq
  exact ⟨w, (hW₀_sub hw).1, hy_eq⟩

omit [SecondCountableTopology M] in
/-- Smooth inverse `G_inv : M → Euc4` on `G '' V` (for open `V ⊆ U` on which a `C^∞` local
diffeomorphism `G : Euc4 → M` is injective). -/
lemma s32c_localDiffeo4D_smooth_inv
    {G : Euc4 → M} {U V : Set Euc4}
    (hU_open : IsOpen U) (hV_open : IsOpen V) (hVU : V ⊆ U)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G U)
    (hG_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_inj : Set.InjOn G V) :
    ∃ G_inv : M → Euc4,
      (∀ z ∈ V, G_inv (G z) = z) ∧
      (∀ y ∈ G '' V, G (G_inv y) = y ∧ G_inv y ∈ V) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_inv (G '' V) := by
  classical
  let G_inv : M → Euc4 := fun y =>
    if h : ∃ z ∈ V, G z = y then Classical.choose h else 0
  have hLeft : ∀ z ∈ V, G_inv (G z) = z := fun z hz => by
    have hex : ∃ w ∈ V, G w = G z := ⟨z, hz, rfl⟩
    dsimp only [G_inv]; rw [dite_eq_left hex]
    exact hG_inj (Classical.choose_spec hex).1 hz (Classical.choose_spec hex).2
  have hRight : ∀ y ∈ G '' V, G (G_inv y) = y ∧ G_inv y ∈ V := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hLeft z hz]; exact ⟨rfl, hz⟩
  refine ⟨G_inv, hLeft, hRight, fun y hy => ?_⟩
  rcases hy with ⟨z, hzV, rfl⟩
  let e := chartAt Euc4 (G z)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
  have hGz_src : G z ∈ e.source := mem_chart_source Euc4 (G z)
  have hG_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G z :=
    hG_cd.contMDiffAt (hU_open.mem_nhds (hVU hzV))
  have heG_cd : ContDiffAt ℝ ∞ (e ∘ G) z :=
    contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hGz_src)).comp z hG_at)
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) z).toLinearMap (hG_bij z (hVU hzV))).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (e ∘ G) (L : Euc4 →L[ℝ] Euc4) z :=
    heG_cd.hasStrictFDerivAt_fderiv (by simp)
  let φ := hstrict.toOpenPartialHomeomorph (e ∘ G)
  have hφ_symm_cd : ContDiffAt ℝ ∞ φ.symm (e (G z)) :=
    heG_cd.to_localInverse hstrict.hasFDerivAt (by simp)
  have hz_src : z ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hG_pre : G ⁻¹' e.source ∈ 𝓝 z :=
    hG_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hGz_src)
  obtain ⟨W₀, hW₀_sub, hW₀_open, hz_W₀⟩ :=
    _root_.mem_nhds_iff.mp (Filter.inter_mem (hV_open.mem_nhds hzV)
      (Filter.inter_mem (φ.open_source.mem_nhds hz_src) hG_pre))
  have hOpenGW₀ : IsOpen (G '' W₀) :=
    s32c_isOpen_image_of_localDiffeo4D hU_open hW₀_open (fun w hw => hVU (hW₀_sub hw).1) hG_cd hG_bij
  have hEq_ev : G_inv =ᶠ[𝓝 (G z)] (φ.symm ∘ e) := by
    refine Filter.mem_of_superset (hOpenGW₀.mem_nhds ⟨z, hz_W₀, rfl⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    change G_inv (G w) = φ.symm (e (G w))
    rw [hLeft w (hW₀_sub hw).1]
    exact (φ.left_inv (hW₀_sub hw).2.1).symm
  have hcomp_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ.symm ∘ e) (G z) :=
    (contMDiffAt_iff_contDiffAt.mpr hφ_symm_cd).comp (G z)
      (he_on.contMDiffAt (e.open_source.mem_nhds hGz_src))
  exact (hcomp_at.congr_of_eventuallyEq hEq_ev).contMDiffWithinAt

/-- Smoothness of `r2bTorusUnpackTheta` and `r2bTorusUnpackPhi` on `r2bTorusUnpackDom`. -/
lemma s32c_contDiffOn_r2bTorusUnpackTheta :
    ContDiffOn ℝ ∞ r2bTorusUnpackTheta r2bTorusUnpackDom := by
  have hne : ∀ z ∈ r2bTorusUnpackDom, euc4FstCLM z ≠ 0 := fun _ hz => hz.1
  have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => euc4FstCLM z) r2bTorusUnpackDom :=
    euc4FstCLM.contDiff.contDiffOn
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) r2bTorusUnpackDom :=
    h1.norm ℝ hne
  exact (hn.inv fun z hz => (norm_ne_zero_iff.mpr (hne z hz))).smul h1

lemma s32c_contDiffOn_r2bTorusUnpackPhi :
    ContDiffOn ℝ ∞ r2bTorusUnpackPhi r2bTorusUnpackDom := by
  have hne : ∀ z ∈ r2bTorusUnpackDom, euc4SndCLM z ≠ 0 := fun _ hz => hz.2
  have h2 : ContDiffOn ℝ ∞ (fun z : Euc4 => euc4SndCLM z) r2bTorusUnpackDom :=
    euc4SndCLM.contDiff.contDiffOn
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4SndCLM z‖) r2bTorusUnpackDom :=
    h2.norm ℝ hne
  exact (hn.inv fun z hz => (norm_ne_zero_iff.mpr (hne z hz))).smul h2

/-- Right inverse of `r2bTorusUnpack`: for `z ∈ r2bTorusUnpackDom`,
`torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) (r2bTorusUnpackV z) = z` and both
unpacked angles have norm `1`. -/
lemma s32c_torusThickMap_r2bTorusUnpack {z : Euc4} (hz : z ∈ r2bTorusUnpackDom) :
    ‖r2bTorusUnpackTheta z‖ = 1 ∧
    ‖r2bTorusUnpackPhi z‖ = 1 ∧
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) (r2bTorusUnpackV z) = z := by
  have h1pos : 0 < ‖euc4FstCLM z‖ := norm_pos_iff.mpr hz.1
  have h2pos : 0 < ‖euc4SndCLM z‖ := norm_pos_iff.mpr hz.2
  have hθn : ‖r2bTorusUnpackTheta z‖ = 1 := by
    unfold r2bTorusUnpackTheta
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h1pos).le, inv_mul_cancel₀ h1pos.ne']
  have hφn : ‖r2bTorusUnpackPhi z‖ = 1 := by
    unfold r2bTorusUnpackPhi
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h2pos).le, inv_mul_cancel₀ h2pos.ne']
  refine ⟨hθn, hφn, ?_⟩
  unfold torusThickMap r2bTorusUnpackTheta r2bTorusUnpackPhi r2bTorusUnpackV
  have hc0 : (1 + (1 / 4 : ℝ) * (4 * (‖euc4FstCLM z‖ - 1))) * ‖euc4FstCLM z‖⁻¹ = 1 := by
    field_simp [h1pos.ne']; ring
  have hc1 : (1 + (1 / 4 : ℝ) * (4 * (‖euc4SndCLM z‖ - 1))) * ‖euc4SndCLM z‖⁻¹ = 1 := by
    field_simp [h2pos.ne']; ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul, hc0, hc1, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

/-- Smoothness of `torusThickMap` as a function of `(θ, φ, v) ∈ (Euc 2 × Euc 2) × Euc 2`. -/
lemma s32c_contDiff_torusThickMap :
    ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => torusThickMap p.1.1 p.1.2 p.2) := by
  have hθ : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => p.1.1) := contDiff_fst.comp contDiff_fst
  have hφ : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => p.1.2) := contDiff_snd.comp contDiff_fst
  have hv0 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hv1 : ContDiff ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul hv0)).smul hθ).prodMk
      ((contDiff_const.add (contDiff_const.mul hv1)).smul hφ))

/-- Model open wing set in `Euc4`: `{Q(θ, φ) > (7/16)^2 ∧ 1 < ‖v‖ < 1 + 3*ε ∧ 3/8 < |v 1|}`. -/
def s32cModelWingOpen (ε : ℝ) : Set Euc4 :=
  {z ∈ r2bTorusUnpackDom |
    (7 / 16 : ℝ) ^ 2 < r2bTorusQ z ∧
    1 < ‖r2bTorusUnpackV z‖ ∧
    ‖r2bTorusUnpackV z‖ < 1 + 3 * ε ∧
    3 / 8 < |(r2bTorusUnpackV z) 1|}

lemma s32cModelWingOpen_isOpen (ε : ℝ) : IsOpen (s32cModelWingOpen ε) := by
  have hQ : ContinuousOn r2bTorusQ r2bTorusUnpackDom := s32c_contDiffOn_r2bTorusQ.continuousOn
  have hV : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
  have h1 : IsOpen (r2bTorusUnpackDom ∩ r2bTorusQ ⁻¹' Set.Ioi ((7 / 16 : ℝ) ^ 2)) :=
    hQ.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Ioi
  have h2 : IsOpen (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Ioo (1 : ℝ) (1 + 3 * ε)) :=
    hV.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Ioo
  have h3 : IsOpen (r2bTorusUnpackDom ∩ (fun z => |(r2bTorusUnpackV z) 1|) ⁻¹' Set.Ioi (3 / 8 : ℝ)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs.comp_continuousOn hV).isOpen_inter_preimage
      r2bTorusUnpackDom_isOpen isOpen_Ioi
  have hEq : s32cModelWingOpen ε =
      (r2bTorusUnpackDom ∩ r2bTorusQ ⁻¹' Set.Ioi ((7 / 16 : ℝ) ^ 2)) ∩
      (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Ioo (1 : ℝ) (1 + 3 * ε)) ∩
      (r2bTorusUnpackDom ∩ (fun z => |(r2bTorusUnpackV z) 1|) ⁻¹' Set.Ioi (3 / 8 : ℝ)) := by
    ext z; simp only [s32cModelWingOpen, mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, mem_ofPred_eq]
    tauto
  rw [hEq]
  exact (h1.inter h2).inter h3

lemma s32cModelWingOpen_eq_image {ε : ℝ} (_hε0 : 0 < ε) (hε8 : 3 * ε < 1) :
    s32cModelWingOpen ε =
      (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        ({q : BoundaryS1 × BoundaryS1 |
            (7 / 16 : ℝ) ^ 2 < ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2} ×ˢ
          {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ < 1 + 3 * ε ∧ 3 / 8 < |v 1|}) := by
  ext z; constructor
  · intro ⟨hdom, hQ, hv1, hv2, hvy⟩
    obtain ⟨hθn, hφn, hrec⟩ := s32c_torusThickMap_r2bTorusUnpack hdom
    let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr hθn⟩
    let φ : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr hφn⟩
    refine ⟨((θ, φ), r2bTorusUnpackV z), ⟨hQ, hv1, hv2, hvy⟩, hrec⟩
  · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv1, hv2, hvy⟩, rfl⟩
    have hv_lt2 : ‖v‖ < 2 := hv2.trans (by linarith)
    have h0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv_lt2
    have h1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv_lt2
    obtain ⟨hdom, hV, hΘ, hΦ⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by linarith [(abs_lt.mp h0).1]) (by linarith [(abs_lt.mp h1).1])
    refine ⟨hdom, ?_, by rw [hV]; exact hv1, by rw [hV]; exact hv2, by rw [hV]; exact hvy⟩
    unfold r2bTorusQ; rw [hΘ, hΦ]; exact hQ

/-- Open wing collar `W_wing(l, j, ε)` of Stage-1 torus `(S1.t l).torusMap j`. -/
def s32cParTorusWingCollar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (ε : ℝ) : Set M :=
  (S1.t l).torusMap j '' s32cModelWingOpen ε

private lemma s32c_norm_torusThickMap_sub_v (θ φ : BoundaryS1) (v₁ v₂ : Euc 2) :
    ‖torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂‖ ≤ (1 / 2 : ℝ) * ‖v₁ - v₂‖ := by
  have hsub : torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂ =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * (v₁ - v₂) 0) • θ.1, ((1 / 4 : ℝ) * (v₁ - v₂) 1) • φ.1) := by
    change euc2ProdToEuc4CLM ((1 + (1 / 4 : ℝ) * v₁ 0) • θ.1, (1 + (1 / 4 : ℝ) * v₁ 1) • φ.1) -
      euc2ProdToEuc4CLM ((1 + (1 / 4 : ℝ) * v₂ 0) • θ.1, (1 + (1 / 4 : ℝ) * v₂ 1) • φ.1) = _
    rw [← map_sub euc2ProdToEuc4CLM]
    change euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v₁ 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₂ 0) • θ.1,
      (1 + (1 / 4 : ℝ) * v₁ 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₂ 1) • φ.1) = _
    congr 1; apply Prod.ext
    · ext i; simp [PiLp.sub_apply]; ring
    · ext i; simp [PiLp.sub_apply]; ring
  rw [hsub]
  have hsq : ∀ a b : Euc 2, ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
    have h : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
  have h1 := hsq (((1 / 4 : ℝ) * (v₁ - v₂) 0) • θ.1) (((1 / 4 : ℝ) * (v₁ - v₂) 1) • φ.1)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    norm_eq_one_of_boundaryS1 θ, norm_eq_one_of_boundaryS1 φ, mul_one, mul_one,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1
  have c0 : |(v₁ - v₂) 0| ≤ ‖v₁ - v₂‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v₁ - v₂) 0
  have c1 : |(v₁ - v₂) 1| ≤ ‖v₁ - v₂‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v₁ - v₂) 1
  linarith

/-- Closedness of `v6StepDKbB Qv`. -/
lemma s32c_v6StepDKbB_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    IsClosed (v6StepDKbB Qv) := by
  have hAtt_cpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hlf : LocallyFinite (fun m : Qv.Q.S.κ =>
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) :=
    Qv.Q.transverse_lf.subset fun m =>
      ((Qv.Q.transverseSurface m).body.basisB_subset _).trans (Set.subset_union_left.trans Set.subset_union_left)
  exact hlf.isClosed_iUnion fun m =>
    (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.continuous).isClosed

/-- Helper: on `torusBasisAMap p`, `|(r2bTorusUnpackV (torusBasisAMap p)) 1| ≤ 1 / 8`. -/
private lemma s32c_torusBasisA_abs_v1_le (p : attachingRegion) :
    |(r2bTorusUnpackV (torusBasisAMap p)) 1| ≤ 1 / 8 := by
  set w1 : ℝ := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 1
  let vp : Euc 2 := rotAngle2D w1 torusBaseE0
  have hvp_n : ‖vp‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hvp0 : -4 < vp 0 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vp 0).trans_eq hvp_n
    linarith [(abs_le.mp h).1]
  have hvp1 : -4 < vp 1 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vp 1).trans_eq hvp_n
    linarith [(abs_le.mp h).1]
  let φp : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let θp : BoundaryS1 := ⟨p.1.1.1, p.2⟩
  have h2 := (r2bTorusUnpack_torusThickMap (θ := θp) (φ := φp) hvp0 hvp1).2.1
  have hbas : torusBasisAMap p = torusThickMap θp.1 φp.1 vp := rfl
  rw [hbas, h2]
  have hw1_abs : |w1| ≤ 1 / 8 := by
    have hp2 : |(p.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    dsimp only [w1]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  simp only [vp, rotAngle2D_torusBaseE0, WithLp.ofLp_toLp, Matrix.cons_val_one]
  exact Real.abs_sin_le_abs.trans hw1_abs

/-- Helper: on `torusBasisBMap p`, `|(r2bTorusUnpackV (torusBasisBMap p)) 1| ≤ 1 / 8`. -/
private lemma s32c_torusBasisB_abs_v1_le (p : attachingRegion) :
    |(r2bTorusUnpackV (torusBasisBMap p)) 1| ≤ 1 / 8 := by
  set w1 : ℝ := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 1
  let vp : Euc 2 := rotAngle2D w1 torusAntiE0
  have hvp_n : ‖vp‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hvp0 : -4 < vp 0 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vp 0).trans_eq hvp_n
    linarith [(abs_le.mp h).1]
  have hvp1 : -4 < vp 1 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vp 1).trans_eq hvp_n
    linarith [(abs_le.mp h).1]
  let θp : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let φp : BoundaryS1 := ⟨p.1.1.1, p.2⟩
  have h2 := (r2bTorusUnpack_torusThickMap (θ := θp) (φ := φp) hvp0 hvp1).2.1
  have hbas : torusBasisBMap p = torusThickMap θp.1 φp.1 vp := rfl
  rw [hbas, h2]
  have hw1_abs : |w1| ≤ 1 / 8 := by
    have hp2 : |(p.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    dsimp only [w1]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  simp only [vp, rotAngle2D_torusAntiE0, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg]
  exact Real.abs_sin_le_abs.trans hw1_abs

/-- Pointwise core of `s32c_wing_collar_disj_s2_aux`: `{Q ≥ (7/16)^2, ‖v‖ = 1, |v 1| ≥ 1/4}` misses all Stage-2 bodies. -/
private lemma s32c_wing_collar_kw0_disj_s2
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (θ φ : BoundaryS1) (v : Euc 2)
    (hQ : (7 / 16 : ℝ) ^ 2 ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2)
    (hv1 : ‖v‖ = 1) (hvy : (1 / 4 : ℝ) ≤ |v 1|) :
    torusThickMap θ.1 φ.1 v ∈ (S1.t l).torusOpenDom j ∧
    (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∉
      ⋃ k : Qv.Q.S.κ,
        (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GA k j').bodyCarrier) ∪
        (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GB k j').bodyCarrier) := by
  have hz_mod : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D :=
    ⟨((θ, φ), ⟨v, mem_closedBall_zero_iff.mpr hv1.le⟩),
      ⟨show (1 / 16 : ℝ) ≤ _ by linarith, trivial⟩, rfl⟩
  have hv_lt2 : |v 0| < 2 ∧ |v 1| < 2 :=
    ⟨((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_eq hv1).trans_lt (by norm_num),
     ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_eq hv1).trans_lt (by norm_num)⟩
  have h1 := (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
    (by linarith [(abs_lt.mp hv_lt2.1).1]) (by linarith [(abs_lt.mp hv_lt2.2).1])).2.1
  refine ⟨(S1.t l).htor_dom j hz_mod, fun hS2 => ?_⟩
  rcases Set.mem_iUnion.mp hS2 with ⟨k, hA | hB⟩
  · rcases Set.mem_iUnion.mp hA with ⟨j', hj'⟩
    have hS1l : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, hz_mod, rfl⟩)
    by_cases hkl : k = l
    · subst k
      have hmem_bA : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈
          Set.range ((S1.T l).stage.toThickened.basisA j').map := by
        rw [← S2_r1.seamA l j']; exact ⟨hj', hS1l⟩
      obtain ⟨hG, -, hA_eq, -⟩ := S1.stage1_basis_props l
      rcases hmem_bA with ⟨p, hp⟩
      let j0 : Fin (S1.C l).g := j'.cast hG
      have hj'_eq : j' = j0.cast hG.symm := by ext; simp [j0]
      rw [hj'_eq, hA_eq j0 p] at hp
      have hj0_eq : j0 = j := by
        by_contra hne
        exact Set.disjoint_left.mp ((S1.t l).htor_pw hne)
          ⟨torusBasisAMap p, (s32c_torusBasisAMap_props p).1, rfl⟩
          ⟨torusThickMap θ.1 φ.1 v, hz_mod, hp.symm⟩
      rw [hj0_eq] at hp
      have hz_eq := (S1.t l).htor_inj j (s32c_torusBasisAMap_props p).1 hz_mod hp
      have hv_le : |v 1| ≤ 1 / 8 := by
        have h := congrArg (fun z => |(r2bTorusUnpackV z) 1|) hz_eq
        rw [h1] at h; rw [← h]; exact s32c_torusBasisA_abs_v1_le p
      linarith
    · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 k l hkl (.inl j')) hj' hS1l
  · rcases Set.mem_iUnion.mp hB with ⟨j', hj'⟩
    have hS1l : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, hz_mod, rfl⟩)
    by_cases hkl : k = l
    · subst k
      have hmem_bB : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈
          Set.range ((S1.T l).stage.toThickened.basisB j').map := by
        rw [← S2_r1.seamB l j']; exact ⟨hj', hS1l⟩
      obtain ⟨hG, -, -, hB_eq⟩ := S1.stage1_basis_props l
      rcases hmem_bB with ⟨p, hp⟩
      let j0 : Fin (S1.C l).g := j'.cast hG
      have hj'_eq : j' = j0.cast hG.symm := by ext; simp [j0]
      rw [hj'_eq, hB_eq j0 p] at hp
      have hj0_eq : j0 = j := by
        by_contra hne
        exact Set.disjoint_left.mp ((S1.t l).htor_pw hne)
          ⟨torusBasisBMap p, (s32c_torusBasisBMap_props p).1, rfl⟩
          ⟨torusThickMap θ.1 φ.1 v, hz_mod, hp.symm⟩
      rw [hj0_eq] at hp
      have hz_eq := (S1.t l).htor_inj j (s32c_torusBasisBMap_props p).1 hz_mod hp
      have hv_le : |v 1| ≤ 1 / 8 := by
        have h := congrArg (fun z => |(r2bTorusUnpackV z) 1|) hz_eq
        rw [h1] at h; rw [← h]; exact s32c_torusBasisB_abs_v1_le p
      linarith
    · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 k l hkl (.inr j')) hj' hS1l

private lemma s32c_Kw0_isCompact :
    IsCompact ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      ({q : BoundaryS1 × BoundaryS1 | (7 / 16 : ℝ) ^ 2 ≤ ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2} ×ˢ
       {v : Euc 2 | ‖v‖ = 1 ∧ (1 / 4 : ℝ) ≤ |v 1|})) := by
  let Q_euc : Set (Euc 2 × Euc 2) :=
    {q | q.1 ∈ Metric.sphere (0 : Euc 2) 1 ∧ q.2 ∈ Metric.sphere (0 : Euc 2) 1 ∧
      (7 / 16 : ℝ) ^ 2 ≤ ‖q.1 - torusBaseE0‖ ^ 2 + ‖q.2 - torusBaseE0‖ ^ 2}
  let V_w0 : Set (Euc 2) := {v : Euc 2 | ‖v‖ = 1 ∧ (1 / 4 : ℝ) ≤ |v 1|}
  have hEq : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      ({q : BoundaryS1 × BoundaryS1 | (7 / 16 : ℝ) ^ 2 ≤ ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2} ×ˢ V_w0) =
      (fun p : (Euc 2 × Euc 2) × Euc 2 => torusThickMap p.1.1 p.1.2 p.2) '' (Q_euc ×ˢ V_w0) := by
    ext z; constructor
    · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv⟩, rfl⟩
      exact ⟨((θ.1, φ.1), v), ⟨⟨θ.2, φ.2, hQ⟩, hv⟩, rfl⟩
    · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨⟨hθ, hφ, hQ⟩, hv⟩, rfl⟩
      exact ⟨((⟨θ, hθ⟩, ⟨φ, hφ⟩), v), ⟨hQ, hv⟩, rfl⟩
  rw [hEq]
  have hQ_cpt : IsCompact Q_euc :=
    ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_sphere (0 : Euc 2) 1)).of_isClosed_subset
      ((isClosed_sphere.preimage continuous_fst).inter
        ((isClosed_sphere.preimage continuous_snd).inter
          (isClosed_le continuous_const
            (((continuous_fst.sub continuous_const).norm.pow 2).add
              ((continuous_snd.sub continuous_const).norm.pow 2)))))
      fun _ h => ⟨h.1, h.2.1⟩
  have hV_cpt : IsCompact V_w0 :=
    (isCompact_sphere (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs))
      fun _ hv => mem_sphere_zero_iff_norm.mpr hv.1
  exact (hQ_cpt.prod hV_cpt).image s32c_torusThickMap_continuous

private lemma s32c_stage2_all_isClosed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) :
    IsClosed (⋃ k : Qv.Q.S.κ,
      (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GA k j').bodyCarrier) ∪
      (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GB k j').bodyCarrier)) := by
  have hlf : LocallyFinite (fun k : Qv.Q.S.κ =>
      (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GA k j').bodyCarrier) ∪
      (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GB k j').bodyCarrier)) :=
    (s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1).subset fun k => by
      rintro y (hA | hB)
      · exact Or.inl (Or.inr hA)
      · exact Or.inr hB
  exact hlf.isClosed_iUnion fun k =>
    (isClosed_iUnion_of_finite fun j' => (S2_r1.GA k j').isCompact_bodyCarrier.isClosed).union
      (isClosed_iUnion_of_finite fun j' => (S2_r1.GB k j').isCompact_bodyCarrier.isClosed)

/-- Helper 1 for `s32c_wing_collar_exists_single`: open collar `r_s2 > 0` around `{Q ≥ (7/16)^2, ‖v‖ = 1, |v 1| ≥ 1/4}`
disjoint from all Stage-2 branch bodies `K_s2_all`. -/
private lemma s32c_wing_collar_disj_s2_aux
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    ∃ r_s2 : ℝ, 0 < r_s2 ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
        1 < ‖v‖ → ‖v‖ < 1 + r_s2 → ‖v‖ < 9 / 8 → (3 / 8 : ℝ) < |v 1| →
        (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∉
          ⋃ k : Qv.Q.S.κ,
            (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GA k j').bodyCarrier) ∪
            (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GB k j').bodyCarrier) := by
  let K_s2_all : Set M := ⋃ k : Qv.Q.S.κ,
    (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GA k j').bodyCarrier) ∪
    (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GB k j').bodyCarrier)
  have hKs2_cl : IsClosed K_s2_all := s32c_stage2_all_isClosed Qv hLift S1 S2_r1
  let K_w0 : Set Euc4 := (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
    ({q : BoundaryS1 × BoundaryS1 | (7 / 16 : ℝ) ^ 2 ≤ ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2} ×ˢ
     {v : Euc 2 | ‖v‖ = 1 ∧ (1 / 4 : ℝ) ≤ |v 1|})
  have hKw0_cpt : IsCompact K_w0 := s32c_Kw0_isCompact
  let U_s2c : Set Euc4 := (S1.t l).torusOpenDom j ∩ ((S1.t l).torusMap j) ⁻¹' K_s2_allᶜ
  have hUs2c_open : IsOpen U_s2c :=
    ((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t l).htor_open j) hKs2_cl.isOpen_compl
  have hKw0_sub_Us2c : K_w0 ⊆ U_s2c := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv1, hvy⟩, rfl⟩
    exact s32c_wing_collar_kw0_disj_s2 Qv hLift S1 S2_r1 l j θ φ v hQ hv1 hvy
  obtain ⟨r_s2, hrs2_pos, hrs2_sub⟩ := hKw0_cpt.exists_thickening_subset_open hUs2c_open hKw0_sub_Us2c
  refine ⟨r_s2, hrs2_pos, fun θ φ v hQ hv1 hv2 hv98 hvy => ?_⟩
  let v0 : Euc 2 := ‖v‖⁻¹ • v
  have hv_pos : 0 < ‖v‖ := by linarith
  have hv0_n : ‖v0‖ = 1 := by
    dsimp only [v0]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hv_pos).le, inv_mul_cancel₀ hv_pos.ne']
  have hv0_y : (1 / 4 : ℝ) ≤ |v0 1| := by
    have h1 : |v0 1| = ‖v‖⁻¹ * |v 1| := by
      change |‖v‖⁻¹ * v 1| = _; rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos)]
    rw [h1, inv_mul_eq_div, le_div_iff₀ hv_pos]
    linarith
  have hz0_mem : torusThickMap θ.1 φ.1 v0 ∈ K_w0 :=
    ⟨((θ, φ), v0), ⟨hQ.le, hv0_n, hv0_y⟩, rfl⟩
  have hdv : ‖v - v0‖ = ‖v‖ - 1 := by
    have hEq : v - v0 = (1 - ‖v‖⁻¹) • v := by
      dsimp only [v0]; rw [sub_smul, one_smul]
    have hnn : 0 ≤ 1 - ‖v‖⁻¹ := by
      rw [sub_nonneg, inv_le_one_iff₀]; exact Or.inr hv1.le
    rw [hEq, norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']
  have hdist_lt : dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 v0) < r_s2 := by
    rw [dist_eq_norm]
    calc ‖torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v0‖
          ≤ (1 / 2 : ℝ) * ‖v - v0‖ := s32c_norm_torusThickMap_sub_v θ φ v v0
        _ = (1 / 2 : ℝ) * (‖v‖ - 1) := by rw [hdv]
        _ < r_s2 := by linarith
  exact (hrs2_sub (Metric.mem_thickening_iff.mpr ⟨_, hz0_mem, hdist_lt⟩)).2

/-- Helper 2 for `s32c_wing_collar_exists_single`: wing capture for `v6StepDKbB Qv` points at `1 < ‖v‖ < 9/8`. -/
private lemma s32c_wing_collar_capture_bB_aux
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) (sgn : Bool) {α ρ_par : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ_par) (hρ8 : ρ_par ≤ α / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hv1 : 1 < ‖v‖) (hv98 : ‖v‖ < 9 / 8)
    (hbB : (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v)) ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) :
    (1 / 2 : ℝ) < |v 1| ∧ v 0 = -(stripDeriv (v 1))⁻¹ := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ_par ≤ 1 / 32 := by linarith
  have hv0_lt : |v 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv98).trans (by norm_num)
  have hv1_lt : |v 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv98).trans (by norm_num)
  have hball := (v0_cliffRhoSq_swarmParTorusMap sgn hα16 hρ0 hρ32
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0_lt hv1_lt).2
  have hz4 : swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
  rcases hbB with ⟨p, hp⟩
  have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map p =
      (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
    rw [hLift.basisB_map_eq m p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
  have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
  have hSc_eq : swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v) = swarmModelMeridianB.framing p.1 :=
    (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le hz4 hp4
      (hp.symm.trans hp_eq)
  obtain ⟨_, _, _, hv0_eq⟩ :=
    (r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα200 hρ0 hρ8 θ φ hv0_lt hv1_lt).mp ⟨p, hSc_eq⟩
  refine ⟨?_, hv0_eq⟩
  by_contra hle; push Not at hle
  have hsd := stripDeriv_eq_arcsin_deriv hle
  have hv0_sq : (v 0) ^ 2 = 1 - (v 1) ^ 2 := by
    rw [hv0_eq, hsd, inv_inv, neg_sq]
    have hv1sq : (v 1) ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
    exact Real.sq_sqrt (by linarith)
  have hn_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hv0_sq]; ring
  nlinarith [norm_nonneg v]

/-- **Single-Puncture Wing Collar Theorem (`s32c_wing_collar_exists_single`)**:
For any `.parallelTorus m` Stage-1 puncture `(l, j)` inside an open `U_shell`, produces `ε_par > 0`
with all wing-collar openness, full-obstacle disjointness (including `(l, j)`'s own Stage-2
`GA l j` & `GB l j`!), and exact `b_B` wing-capture properties! -/
theorem s32c_wing_collar_exists_single
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTorNS : ∀ k l' j', Disjoint ((S1.t l').torusMap j' '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (hbasisA hbasisB)
    (hkind_eq : S1.kind l j = .parallelTorus m sgn α ρ_par hα hρ0 hρ hbasisA hbasisB)
    {U_shell : Set M} (hU_open : IsOpen U_shell)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell) :
    ∃ ε_par : ℝ, 0 < ε_par ∧ 3 * ε_par < 1 / 8 ∧
      (let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
       let C_full : Set Euc4 := mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 3 * ε_par))
       let W_wing : Set M := s32cParTorusWingCollar S1 l j ε_par
       C_full ⊆ (S1.t l).torusOpenDom j ∧
       Set.InjOn ((S1.t l).torusMap j) C_full ∧
       (S1.t l).torusMap j '' C_full ⊆ U_shell ∧
       Disjoint ((S1.t l).torusMap j '' C_full) (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKMB Qv W.M_B) ∧
       (∀ k : Qv.Q.S.κ, k ≠ m →
         Disjoint ((S1.t l).torusMap j '' C_full)
           (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
            Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) ∧
       Disjoint ((S1.t l).torusMap j ''
           (mkT '' ({q : BoundaryS1 × BoundaryS1 |
               q ∈ torusPunctured2D ∧
               ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2} ×ˢ
             Metric.closedBall (0 : Euc 2) (1 + 3 * ε_par))))
         (v0AllCapBdy Qv) ∧
       (∀ (θ φ : BoundaryS1) (v : Euc 2),
         (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
         ‖v‖ < 1 + 3 * ε_par →
         (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) =
           (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v))) ∧
       IsOpen W_wing ∧
       W_wing ⊆ U_shell ∧
       Disjoint W_wing (s32cStage1Obstacle Qv hLift S1 S2_r1 ∪ v6StepDKMB Qv W.M_B) ∧
       (∀ (θ φ : BoundaryS1) (v : Euc 2),
         (θ, φ) ∈ torusPunctured2D → 1 < ‖v‖ → ‖v‖ < 1 + 3 * ε_par →
         (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv →
           (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
           1 / 2 < |v 1| ∧
           v 0 = -(stripDeriv (v 1))⁻¹ ∧
           (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈ W_wing)) := by
  classical
  have hk_kind := hKind l j
  have hk_ext := hExt l j
  rw [hkind_eq] at hk_kind hk_ext
  obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
  obtain ⟨ε_ext, hε_ext0, hExt_eq⟩ := hk_ext
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  let K_forS1 : Set M := ⋃ k : {k : Qv.Q.S.κ // k ≠ l}, (S1.T k.1).stage.toThickened.thickening
  have hKforS1_cl : IsClosed K_forS1 := by
    have hlf : LocallyFinite (fun k : {k : Qv.Q.S.κ // k ≠ l} => (S1.T k.1).stage.toThickened.thickening) :=
      ((s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1).comp_injective Subtype.val_injective).subset fun k =>
        Set.subset_union_left.trans Set.subset_union_left
    exact hlf.isClosed_iUnion fun k =>
      (S1.T k.1).stage.toThickened.isCompact_thickening.isClosed
  have hTor_disj_obs_forS1 :
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (v0Stage4Obs_noCapBdy Qv ∪ K_forS1) := by
    rw [Set.disjoint_left]; rintro y hy (hObs | hFor)
    · rcases hObs with (hW | hCol) | hNS
      · exact Set.disjoint_left.mp ((S1.t l).htor_K j) hy hW
      · rcases Set.mem_iUnion.mp hCol with ⟨k, hk⟩
        by_cases hkl : k = l
        · rw [hkl] at hk; exact Set.disjoint_left.mp (S1.torus_own_collar l j) hy hk
        · exact Set.disjoint_left.mp (S1.torus_foreign_collar l k (Ne.symm hkl) j) hy
            (Set.image_subset_range _ _ hk)
      · rcases Set.mem_iUnion.mp hNS with ⟨k, hk⟩
        exact Set.disjoint_left.mp (hTorNS k l j) hy hk
    · rcases Set.mem_iUnion.mp hFor with ⟨⟨k, hkl⟩, hk⟩
      have hS1l : y ∈ (S1.T l).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
      exact Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hkl)) hS1l hk
  obtain ⟨ε_c1, hε1_pos, _, hcol1⟩ :=
    v0_torus_collar_clear_obs_and_KMB Qv hLift S1 S2_r1 W l j
      ((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hKforS1_cl)
      hU_open hTor_disj_obs_forS1 hTor_shell
  obtain ⟨ε_forB, hεforB_pos, _, hcolForB⟩ :=
    v0_stage1_parTorus_collar_clear_foreign_capBdy Qv hLift S1 hKind l j m sgn α ρ_par hα hρ0 hρ hbasisA hbasisB hkind_eq
  obtain ⟨ε_in, hεin_pos, hcolIn⟩ :=
    r2b_stage1_innerQ_collar_disj_all_capBdy Qv hLift hCorner_pw S1 hKind hExt l j
  obtain ⟨ε_self, hεself_pos, _, hcolSelf⟩ :=
    r2b_stage1_torus_normal_shell_avoids_self Qv hLift S1 l j
  obtain ⟨r_s2, hrs2_pos, hs2_disj⟩ := s32c_wing_collar_disj_s2_aux Qv hLift S1 S2_r1 l j
  let ε_bound : ℝ := min (min (min (2 * ε_c1) (2 * ε_forB)) (min ε_in ε_self))
      (min (min ε_ext (1 / 16)) (min r_s2 (1 / 16)))
  have hεb_pos : 0 < ε_bound := by positivity
  let ε_par : ℝ := ε_bound / 4
  have hεpar_pos : 0 < ε_par := by positivity
  have h3ε_lt_eb : 3 * ε_par < ε_bound := by dsimp only [ε_par]; linarith
  have h3ε_lt_18 : 3 * ε_par < 1 / 8 := by
    have : ε_bound ≤ 1 / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have h3ε_le_2c1 : 3 * ε_par / 2 ≤ ε_c1 := by
    have : ε_bound ≤ 2 * ε_c1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have h3ε_le_2fB : 3 * ε_par / 2 ≤ ε_forB := by
    have : ε_bound ≤ 2 * ε_forB := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have h3ε_le_in : 3 * ε_par ≤ ε_in := by
    have : ε_bound ≤ ε_in := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h3ε_le_self : 3 * ε_par ≤ ε_self := by
    have : ε_bound ≤ ε_self := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have h3ε_lt_ext : 3 * ε_par < ε_ext := by
    have : ε_bound ≤ ε_ext := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have h3ε_lt_rs2 : 3 * ε_par < r_s2 := by
    have : ε_bound ≤ r_s2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  obtain ⟨hDom1, hInj1, hDisj1, hDisjMB1, hShell1⟩ := hcol1 (3 * ε_par / 2) (by positivity) h3ε_le_2c1
  obtain ⟨_, _, hForB1⟩ := hcolForB (3 * ε_par / 2) (by positivity) h3ε_le_2fB
  have h2eq : 1 + 2 * (3 * ε_par / 2) = 1 + 3 * ε_par := by ring
  rw [h2eq] at hDom1 hInj1 hDisj1 hDisjMB1 hShell1 hForB1
  have hWing_sub_Cfull : s32cModelWingOpen ε_par ⊆
      mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 3 * ε_par)) := by
    rw [s32cModelWingOpen_eq_image hεpar_pos (by linarith)]
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, _, hv2, _⟩, rfl⟩
    change (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 at hQ
    exact ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ by linarith, mem_closedBall_zero_iff.mpr hv2.le⟩, rfl⟩
  have hWing_open : IsOpen (s32cParTorusWingCollar S1 l j ε_par) :=
    s32c_isOpen_image_of_localDiffeo4D ((S1.t l).htor_open j) (s32cModelWingOpen_isOpen ε_par)
      (hWing_sub_Cfull.trans hDom1) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
  have hWing_disj_s2 : Disjoint (s32cParTorusWingCollar S1 l j ε_par)
      (⋃ k : Qv.Q.S.κ,
        (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GA k j').bodyCarrier) ∪
        (⋃ j' : Fin (S1.T k).stage.toThickened.genus, (S2_r1.GB k j').bodyCarrier)) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hS2
    rw [s32cModelWingOpen_eq_image hεpar_pos (by linarith)] at hz
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv1, hv2, hvy⟩, rfl⟩
    exact hs2_disj θ φ v hQ hv1 (hv2.trans (by linarith)) (hv2.trans (by linarith)) hvy hS2
  have hWing_disj_allS1 : Disjoint (s32cParTorusWingCollar S1 l j ε_par)
      (⋃ k : Qv.Q.S.κ, (S1.T k).stage.toThickened.thickening) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hS1
    rcases Set.mem_iUnion.mp hS1 with ⟨k, hk⟩
    by_cases hkl : k = l
    · subst hkl
      rw [s32cModelWingOpen_eq_image hεpar_pos (by linarith)] at hz
      rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv1, hv2, _⟩, rfl⟩
      change (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 at hQ
      let w : BoundaryS1 := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (by linarith)).le,
          inv_mul_cancel₀ (by linarith)]⟩
      have hv_eq : v = (1 + (‖v‖ - 1)) • w.1 := by
        dsimp only [w]; rw [smul_smul]; have : (1 + (‖v‖ - 1)) * ‖v‖⁻¹ = 1 := by field_simp [(by linarith : ‖v‖ ≠ 0)]; ring
        rw [this, one_smul]
      rw [hv_eq] at hk
      exact (hcolSelf (θ, φ) (show (1 / 16 : ℝ) ≤ _ by linarith) w (‖v‖ - 1) (by linarith) (by linarith)).2 hk
    · exact Set.disjoint_left.mp hDisj1 ⟨z, hWing_sub_Cfull hz, rfl⟩ (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hkl⟩, hk⟩))
  refine ⟨ε_par, hεpar_pos, h3ε_lt_18, hDom1, hInj1, hShell1, ?_, hForB1, ?_, ?_, hWing_open,
    (Set.image_mono hWing_sub_Cfull).trans hShell1, ?_, ?_⟩
  · exact Disjoint.union_right (hDisj1.mono_right Set.subset_union_left) hDisjMB1
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨q, v⟩, ⟨⟨hq, hQle⟩, hv⟩, rfl⟩, rfl⟩ hCap
    exact (hcolIn q v hq hQle ((mem_closedBall_zero_iff.mp hv).trans (by linarith))).2 hCap
  · intro θ φ v hQ hv
    exact (hExt_eq θ φ v hQ (hv.trans (by linarith))).2
  · refine Disjoint.union_right ?_ (hDisjMB1.mono_left (Set.image_mono hWing_sub_Cfull))
    refine Disjoint.union_right (Disjoint.union_right ?_ hWing_disj_allS1) hWing_disj_s2
    exact (hDisj1.mono_right Set.subset_union_left).mono_left (Set.image_mono hWing_sub_Cfull)
  · intro θ φ v hq hv1 hv2 hbB
    have hQgt : (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 := by
      by_contra hle; push Not at hle
      exact (hcolIn (θ, φ) v hq hle (hv2.le.trans (by linarith))).2 (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hbB)
    have hEq_ext := (hExt_eq θ φ v hQgt (hv2.trans (by linarith))).2
    rcases Set.mem_iUnion.mp hbB with ⟨k, p, hp⟩
    have hkm : k = m := by
      by_contra hne
      have hmemC : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈
          (S1.t l).torusMap j '' (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 3 * ε_par))) :=
        ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv2.le⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hForB1 k hne) hmemC (Or.inr ⟨p, hp⟩)
    subst hkm
    obtain ⟨hv1_gt_half, hv0_eq⟩ := s32c_wing_collar_capture_bB_aux Qv hLift k sgn hα0 hα200 hρ0 hρ8
      θ φ hv1 (hv2.trans (by linarith)) ⟨p, hp.trans hEq_ext⟩
    have hWing_mem : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈ s32cParTorusWingCollar S1 l j ε_par := by
      refine ⟨torusThickMap θ.1 φ.1 v, ?_, rfl⟩
      rw [s32cModelWingOpen_eq_image hεpar_pos (by linarith)]
      exact ⟨((θ, φ), v), ⟨hQgt, hv1, hv2, by linarith⟩, rfl⟩
    exact ⟨hQgt, hv1_gt_half, hv0_eq, hWing_mem⟩

/-- Helper: shrinking `ε_par` preserves ALL properties of `s32c_wing_collar_exists_single`
(used to make a finite family of collars pairwise disjoint!). -/
lemma s32cModelWingOpen_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    s32cModelWingOpen ε₁ ⊆ s32cModelWingOpen ε₂ := fun _ hz =>
  ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1.trans_le (by linarith), hz.2.2.2.2⟩

/-- **Finite Pairwise-Disjoint Wing-Collar Family & Closed `K_bB_out` (`s32c_wing_collar_family_finite`)**:
Given finitely many distinct `.parallelTorus` punctures `idx : Fin M_par → Σ l, Fin (S1.C l).g`
lying inside `U_shell`, shrinks their wing-collar radii `ε_par a` so their closed `(1 + 3*ε_par a)`-collars
are **pairwise disjoint**, and certifies `IsClosed (v6StepDKbB Qv \ ⋃ a, s32cParTorusWingCollar ...)`! -/
theorem s32c_wing_collar_family_finite
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTorNS : ∀ k l' j', Disjoint ((S1.t l').torusMap j' '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    {M_par : ℕ} (idx : Fin M_par → Σ l : Qv.Q.S.κ, Fin (S1.C l).g)
    (hidx_inj : Function.Injective idx)
    (hidx_par : ∀ a : Fin M_par, ∃ m sgn α ρ_par hα hρ0 hρ hA hB,
      S1.kind (idx a).1 (idx a).2 = .parallelTorus m sgn α ρ_par hα hρ0 hρ hA hB)
    {U_shell : Set M} (hU_open : IsOpen U_shell)
    (hidx_shell : ∀ a : Fin M_par, (S1.t (idx a).1).torusMap (idx a).2 '' modelPuncturedTorus4D ⊆ U_shell) :
    ∃ ε_par : Fin M_par → ℝ,
      (∀ a : Fin M_par, 0 < ε_par a ∧ 3 * ε_par a < 1 / 8) ∧
      (let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
       let C_full (a : Fin M_par) : Set Euc4 :=
         mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 3 * ε_par a))
       let W_wing (a : Fin M_par) : Set M := s32cParTorusWingCollar S1 (idx a).1 (idx a).2 (ε_par a)
       (Pairwise fun a b : Fin M_par =>
         Disjoint ((S1.t (idx a).1).torusMap (idx a).2 '' C_full a)
           ((S1.t (idx b).1).torusMap (idx b).2 '' C_full b)) ∧
       (∀ a : Fin M_par,
         C_full a ⊆ (S1.t (idx a).1).torusOpenDom (idx a).2 ∧
         Set.InjOn ((S1.t (idx a).1).torusMap (idx a).2) (C_full a) ∧
         (S1.t (idx a).1).torusMap (idx a).2 '' C_full a ⊆ U_shell ∧
         Disjoint ((S1.t (idx a).1).torusMap (idx a).2 '' C_full a) (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKMB Qv W.M_B) ∧
         IsOpen (W_wing a) ∧
         W_wing a ⊆ U_shell ∧
         Disjoint (W_wing a) (s32cStage1Obstacle Qv hLift S1 S2_r1 ∪ v6StepDKMB Qv W.M_B) ∧
         (∀ (m : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ) (hα hρ0 hρ hA hB),
           S1.kind (idx a).1 (idx a).2 = .parallelTorus m sgn α ρ_par hα hρ0 hρ hA hB →
           ∀ (θ φ : BoundaryS1) (v : Euc 2),
             (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
             ‖v‖ < 1 + 3 * ε_par a →
             (S1.t (idx a).1).torusMap (idx a).2 (torusThickMap θ.1 φ.1 v) =
               (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v))) ∧
         (∀ (θ φ : BoundaryS1) (v : Euc 2),
           (θ, φ) ∈ torusPunctured2D → 1 < ‖v‖ → ‖v‖ < 1 + 3 * ε_par a →
           (S1.t (idx a).1).torusMap (idx a).2 (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv →
             (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
             1 / 2 < |v 1| ∧
             v 0 = -(stripDeriv (v 1))⁻¹ ∧
             (S1.t (idx a).1).torusMap (idx a).2 (torusThickMap θ.1 φ.1 v) ∈ W_wing a)) ∧
       IsClosed (v6StepDKbB Qv \ ⋃ a : Fin M_par, W_wing a)) := by
  classical
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hTor_pw : Pairwise fun a b : Fin M_par =>
      Disjoint ((S1.t (idx a).1).torusMap (idx a).2 '' modelPuncturedTorus4D)
        ((S1.t (idx b).1).torusMap (idx b).2 '' modelPuncturedTorus4D) := by
    intro a b hab
    by_cases h1 : (idx a).1 = (idx b).1
    · have hne_idx : idx a ≠ idx b := fun h => hab (hidx_inj h)
      rcases ha_eq : idx a with ⟨la, ja⟩
      rcases hb_eq : idx b with ⟨lb, jb⟩
      rw [ha_eq, hb_eq] at h1 hne_idx; dsimp only at h1; subst h1
      have hj_ne : ja ≠ jb := fun h => hne_idx (by subst h; rfl)
      exact (S1.t la).htor_pw hj_ne
    · refine (S1.torus_pw_cross h1).mono ?_ ?_
      · exact Set.subset_iUnion (fun j => (S1.t (idx a).1).torusMap j '' modelPuncturedTorus4D) (idx a).2
      · exact Set.subset_iUnion (fun j => (S1.t (idx b).1).torusMap j '' modelPuncturedTorus4D) (idx b).2
  -- Separate compact Stage-1 tori into pairwise-disjoint open neighborhoods `V_sep a`:
  have hTor_cpt : ∀ a : Fin M_par, IsCompact ((S1.t (idx a).1).torusMap (idx a).2 '' modelPuncturedTorus4D) := fun a =>
    s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t (idx a).1).htor_cd (idx a).2).continuousOn.mono ((S1.t (idx a).1).htor_dom (idx a).2))
  have hDist_pair : ∀ a : Fin M_par, ∃ ρ_sep : ℝ, 0 < ρ_sep ∧
      ∀ b : Fin M_par, b ≠ a →
        Disjoint (Metric.thickening ρ_sep ((S1.t (idx a).1).torusMap (idx a).2 '' modelPuncturedTorus4D))
          (Metric.thickening ρ_sep ((S1.t (idx b).1).torusMap (idx b).2 '' modelPuncturedTorus4D)) := by
    intro a
    let K_other : Set M := ⋃ (b : Fin M_par) (_ : b ≠ a),
      (S1.t (idx b).1).torusMap (idx b).2 '' modelPuncturedTorus4D
    have hKo_cl : IsClosed K_other :=
      isClosed_iUnion_of_finite fun b => isClosed_iUnion_of_finite fun _ => (hTor_cpt b).isClosed
    have hDisj_o : Disjoint ((S1.t (idx a).1).torusMap (idx a).2 '' modelPuncturedTorus4D) K_other := by
      rw [Set.disjoint_left]; intro y hy ho
      rcases Set.mem_iUnion₂.mp ho with ⟨b, hba, hyb⟩
      exact Set.disjoint_left.mp (hTor_pw hba.symm) hy hyb
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := (hTor_cpt a).exists_thickening_subset_open hKo_cl.isOpen_compl
      (fun y hy => Set.disjoint_left.mp hDisj_o hy)
    refine ⟨r₀ / 2, half_pos hr₀, fun b hba => ?_⟩
    rw [Set.disjoint_left]; intro z hza hzb
    obtain ⟨ya, hya, hda⟩ := Metric.mem_thickening_iff.mp hza
    obtain ⟨yb, hyb, hdb⟩ := Metric.mem_thickening_iff.mp hzb
    have hdy : dist yb ya < r₀ := by
      calc dist yb ya ≤ dist yb z + dist z ya := dist_triangle yb z ya
        _ = dist z yb + dist z ya := by rw [dist_comm yb z]
        _ < r₀ / 2 + r₀ / 2 := add_lt_add hdb hda
        _ = r₀ := add_halves r₀
    exact hr₀_sub (Metric.mem_thickening_iff.mpr ⟨ya, hya, hdy⟩) (Set.mem_iUnion₂.mpr ⟨b, hba, hyb⟩)
  choose ρ_sep hρsep0 hρsep_pw using hDist_pair
  -- Uniform lower bound `ρ_min` across `Fin M_par`:
  let ρ_min : ℝ := if h : (Finset.univ : Finset (Fin M_par)).Nonempty then
      (Finset.univ.image ρ_sep).min' (h.image _) else 1
  have hρmin0 : 0 < ρ_min := by
    dsimp only [ρ_min]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hmem; rcases Finset.mem_image.mp hmem with ⟨a, _, rfl⟩; exact hρsep0 a
    · exact zero_lt_one
  have hρmin_le : ∀ a : Fin M_par, ρ_min ≤ ρ_sep a := fun a => by
    dsimp only [ρ_min]; rw [dite_eq_left ⟨a, Finset.mem_univ a⟩]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
  -- For each `a : Fin M_par`, invoke `s32c_wing_collar_exists_single` inside `U_shell ∩ thickening ρ_min Tor_a`:
  have hEach : ∀ a : Fin M_par, ∃ ε_a : ℝ, 0 < ε_a ∧ 3 * ε_a < 1 / 8 ∧
      (let C_a := mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 3 * ε_a))
       let W_a := s32cParTorusWingCollar S1 (idx a).1 (idx a).2 ε_a
       C_a ⊆ (S1.t (idx a).1).torusOpenDom (idx a).2 ∧
       Set.InjOn ((S1.t (idx a).1).torusMap (idx a).2) C_a ∧
       (S1.t (idx a).1).torusMap (idx a).2 '' C_a ⊆
         U_shell ∩ Metric.thickening ρ_min ((S1.t (idx a).1).torusMap (idx a).2 '' modelPuncturedTorus4D) ∧
       Disjoint ((S1.t (idx a).1).torusMap (idx a).2 '' C_a) (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKMB Qv W.M_B) ∧
       IsOpen W_a ∧
       W_a ⊆ U_shell ∧
       Disjoint W_a (s32cStage1Obstacle Qv hLift S1 S2_r1 ∪ v6StepDKMB Qv W.M_B) ∧
       (∀ (m : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ) (hα hρ0 hρ hA hB),
         S1.kind (idx a).1 (idx a).2 = .parallelTorus m sgn α ρ_par hα hρ0 hρ hA hB →
         ∀ (θ φ : BoundaryS1) (v : Euc 2),
           (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
           ‖v‖ < 1 + 3 * ε_a →
           (S1.t (idx a).1).torusMap (idx a).2 (torusThickMap θ.1 φ.1 v) =
             (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v))) ∧
       (∀ (θ φ : BoundaryS1) (v : Euc 2),
         (θ, φ) ∈ torusPunctured2D → 1 < ‖v‖ → ‖v‖ < 1 + 3 * ε_a →
         (S1.t (idx a).1).torusMap (idx a).2 (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv →
           (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
           1 / 2 < |v 1| ∧
           v 0 = -(stripDeriv (v 1))⁻¹ ∧
           (S1.t (idx a).1).torusMap (idx a).2 (torusThickMap θ.1 φ.1 v) ∈ W_a)) := fun a => by
    obtain ⟨m, sgn, α, ρ_par, hα, hρ0, hρ, hA, hB, hkind_eq⟩ := hidx_par a
    obtain ⟨ε_a, hε0, hε8, hDom, hInj, hSh, hObs, _, _, hExt_a, hWopen, hWsh, hWdisj, hCap⟩ :=
      s32c_wing_collar_exists_single Qv hLift hCorner_pw S1 hTorNS hKind hExt S2_r1 W
        (idx a).1 (idx a).2 m sgn α ρ_par hα hρ0 hρ hA hB hkind_eq
        (hU_open.inter Metric.isOpen_thickening)
        (Set.subset_inter (hidx_shell a) (Metric.self_subset_thickening hρmin0 _))
    refine ⟨ε_a, hε0, hε8, hDom, hInj, hSh, hObs, hWopen, hWsh.trans Set.inter_subset_left, hWdisj, ?_, hCap⟩
    intro m' sgn' α' ρ' hα' hρ0' hρ' hA' hB' hk'
    rw [hkind_eq] at hk'; cases hk'
    exact hExt_a
  choose ε_par hε0 hε8 hDom hInj hSh hObs hWopen hWsh hWdisj hExt_a hCap using hEach
  refine ⟨ε_par, fun a => ⟨hε0 a, hε8 a⟩, ?_, fun a => ⟨hDom a, hInj a, (hSh a).trans Set.inter_subset_left,
    hObs a, hWopen a, hWsh a, hWdisj a, hExt_a a, hCap a⟩, ?_⟩
  · intro a b hab
    refine (hρsep_pw a b hab.symm).mono ?_ ?_
    · exact ((hSh a).trans Set.inter_subset_right).trans (Metric.thickening_mono (hρmin_le a) _)
    · exact ((hSh b).trans Set.inter_subset_right).trans (Metric.thickening_mono (hρmin_le a) _)
  · exact (s32c_v6StepDKbB_isClosed Qv).sdiff (isOpen_iUnion hWopen)

end OpenWingCollars

/-! ## Section 2: `C^∞` Trimmed Torus Radial Push-Out (`s32c_smooth_radial_pushout_torus`) -/

section SmoothRadialPushout

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 600000 in
omit [SecondCountableTopology M] in
/-- **`C^∞` Trimmed-Torus Radial Push-Out (`s32c_smooth_radial_pushout_torus`)**:
Given a `C^∞` torus embedding `G : Euc4 → M` on open `UG`, injective on
`N_full := mkT '' (torusPunctured2D × closedBall 0 (1 + 2*ε))`, constructs `P : M → M` that:
- equals `id` outside `G '' N_supp` (compact subset of the interior of `N_trim`),
- is **`C^∞` (`ContMDiffOn`)** on the open complement `M \ G '' (mkT '' (torusPunctured2D × closedBall 0 (r_lo / 2)))`,
- radially pushes every `(θ, φ, v)` with `Q ≥ 1/16 + η_Q` and `r_lo ≤ ‖v‖ ≤ 1 + 2*ε` to
  `(θ, φ, t • v)` with `1 + ε ≤ ‖t • v‖ ≤ 1 + 2*ε` (and `t • v = (1 + ε) • (v / ‖v‖)` when `‖v‖ ≤ 1 + ε`)! -/
theorem s32c_smooth_radial_pushout_torus
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {η_Q r_lo ε : ℝ} (hηQ0 : 0 < η_Q) (hηQ_lt : η_Q < 1 / 32)
    (hrlo0 : 0 < r_lo) (_hrlo1 : r_lo < 1) (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hFull_sub :
      (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG)
    (hFull_inj : Set.InjOn G
      ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) :
    let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
    let N_core : Set Euc4 := mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (r_lo / 2))
    let N_trim : Set Euc4 :=
      mkT '' ({q : BoundaryS1 × BoundaryS1 |
          1 / 16 + η_Q / 2 ≤ ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2} ×ˢ
        {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
    ∃ P : M → M,
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ P (G '' N_core)ᶜ ∧
      (∀ y : M, y ∉ G '' N_trim → P y = y) ∧
      (∀ (θ φ : BoundaryS1) (v : Euc 2),
        (θ, φ) ∈ torusPunctured2D → r_lo / 2 ≤ ‖v‖ → ‖v‖ ≤ 1 + 2 * ε →
        ∃ t : ℝ, 1 ≤ t ∧ ‖t • v‖ ≤ 1 + 2 * ε ∧
          P (G (torusThickMap θ.1 φ.1 v)) = G (torusThickMap θ.1 φ.1 (t • v)) ∧
          (1 / 16 + η_Q ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
           r_lo ≤ ‖v‖ → 1 + ε ≤ ‖t • v‖ ∧ (‖v‖ ≤ 1 + ε → ‖t • v‖ = 1 + 3 * ε / 2))) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_cont : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  let N_full : Set Euc4 := mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  let N_core : Set Euc4 := mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (r_lo / 2))
  let N_trim : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 |
        1 / 16 + η_Q / 2 ≤ ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2} ×ˢ
      {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  let N_supp : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 |
        1 / 16 + 5 * η_Q / 8 ≤ ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2} ×ˢ
      {v : Euc 2 | 5 * r_lo / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 3 * ε / 2})
  -- Open model collar `V_open ⊆ N_full` strictly containing `N_supp`:
  let V_open : Set Euc4 :=
    {z ∈ r2bTorusUnpackDom |
      1 / 16 + η_Q / 2 < r2bTorusQ z ∧
      r_lo / 2 < ‖r2bTorusUnpackV z‖ ∧
      ‖r2bTorusUnpackV z‖ < 1 + 2 * ε}
  have hV_open : IsOpen V_open := by
    have hQ : ContinuousOn r2bTorusQ r2bTorusUnpackDom := s32c_contDiffOn_r2bTorusQ.continuousOn
    have hV : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
    have h1 := hQ.isOpen_inter_preimage r2bTorusUnpackDom_isOpen (isOpen_Ioi (a := (1 / 16 + η_Q / 2 : ℝ)))
    have h2 := hV.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen (isOpen_Ioo (a := r_lo / 2) (b := 1 + 2 * ε))
    have hEq : V_open =
        (r2bTorusUnpackDom ∩ r2bTorusQ ⁻¹' Set.Ioi (1 / 16 + η_Q / 2)) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Ioo (r_lo / 2) (1 + 2 * ε)) := by
      ext z; simp only [V_open, mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, mem_ofPred_eq]; tauto
    rw [hEq]; exact h1.inter h2
  have hV_sub_Nfull : V_open ⊆ N_full := by
    intro z ⟨hdom, hQ, _, hv2⟩
    obtain ⟨hθn, hφn, hrec⟩ := s32c_torusThickMap_r2bTorusUnpack hdom
    let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr hθn⟩
    let φ : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr hφn⟩
    exact ⟨((θ, φ), r2bTorusUnpackV z), ⟨show (1 / 16 : ℝ) ≤ _ by unfold r2bTorusQ at hQ; linarith,
      mem_closedBall_zero_iff.mpr hv2.le⟩, hrec⟩
  have hNsupp_sub_V : N_supp ⊆ V_open := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv1, hv2⟩, rfl⟩
    change 1 / 16 + 5 * η_Q / 8 ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 at hQ
    have hv_lt2 : ‖v‖ < 2 := hv2.trans_lt (by linarith)
    have h0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv_lt2
    have h1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv_lt2
    obtain ⟨hdom, hV, hΘ, hΦ⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by linarith [(abs_lt.mp h0).1]) (by linarith [(abs_lt.mp h1).1])
    refine ⟨hdom, ?_, by rw [hV]; linarith, by rw [hV]; linarith⟩
    unfold r2bTorusQ; rw [hΘ, hΦ]; linarith
  have hNsupp_sub_Ntrim : N_supp ⊆ N_trim := by
    rintro _ ⟨⟨q, v⟩, ⟨hQ, hv1, hv2⟩, rfl⟩
    change 1 / 16 + 5 * η_Q / 8 ≤ ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 at hQ
    exact ⟨(q, v), ⟨show 1 / 16 + η_Q / 2 ≤ _ by linarith, by linarith, by linarith⟩, rfl⟩
  have hNsupp_cpt : IsCompact N_supp := by
    have hQc : IsCompact {q : BoundaryS1 × BoundaryS1 |
        1 / 16 + 5 * η_Q / 8 ≤ ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2} :=
      (isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
    have hVc : IsCompact {v : Euc 2 | 5 * r_lo / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 3 * ε / 2} :=
      (isCompact_closedBall (0 : Euc 2) (1 + 3 * ε / 2)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun _ hv => mem_closedBall_zero_iff.mpr hv.2)
    exact (hQc.prod hVc).image hmkT_cont
  have hGNsupp_cl : IsClosed (G '' N_supp) :=
    (hNsupp_cpt.image_of_continuousOn
      (hG_cd.continuousOn.mono ((hNsupp_sub_V.trans hV_sub_Nfull).trans hFull_sub))).isClosed
  obtain ⟨G_inv, hGinv_left, hGinv_right, hGinv_cd⟩ :=
    s32c_localDiffeo4D_smooth_inv hUG_open hV_open (hV_sub_Nfull.trans hFull_sub) hG_cd hG_bij
      (hFull_inj.mono hV_sub_Nfull)
  -- Smooth bump multiplier `scaleV z` on `V_open`:
  let χQ (z : Euc4) : ℝ := v0Bump1D (1 / 16 + 5 * η_Q / 8) (1 / 16 + 7 * η_Q / 8) (r2bTorusQ z)
  let χLo (z : Euc4) : ℝ := v0Bump1D ((5 * r_lo / 8) ^ 2) ((7 * r_lo / 8) ^ 2) (‖r2bTorusUnpackV z‖ ^ 2)
  let χHi (z : Euc4) : ℝ := 1 - v0Bump1D ((1 + ε) ^ 2) ((1 + 3 * ε / 2) ^ 2) (‖r2bTorusUnpackV z‖ ^ 2)
  let χAll (z : Euc4) : ℝ := χQ z * χLo z * χHi z
  let tgtRad (z : Euc4) : ℝ := (1 - χAll z) * ‖r2bTorusUnpackV z‖ + χAll z * (1 + 3 * ε / 2)
  let pModel (z : Euc4) : Euc4 :=
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z)
      ((tgtRad z / ‖r2bTorusUnpackV z‖) • r2bTorusUnpackV z)
  have hχ_bounds : ∀ z : Euc4, 0 ≤ χAll z ∧ χAll z ≤ 1 := fun z => by
    have h1 := v0Bump1D_bounds (a := 1 / 16 + 5 * η_Q / 8) (b := 1 / 16 + 7 * η_Q / 8) (r2bTorusQ z)
    have h2 := v0Bump1D_bounds (a := (5 * r_lo / 8) ^ 2) (b := (7 * r_lo / 8) ^ 2) (‖r2bTorusUnpackV z‖ ^ 2)
    have h3 := v0Bump1D_bounds (a := (1 + ε) ^ 2) (b := (1 + 3 * ε / 2) ^ 2) (‖r2bTorusUnpackV z‖ ^ 2)
    have h12 : 0 ≤ χQ z * χLo z ∧ χQ z * χLo z ≤ 1 := ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
    have h3' : 0 ≤ χHi z ∧ χHi z ≤ 1 := ⟨by dsimp only [χHi]; linarith, by dsimp only [χHi]; linarith⟩
    exact ⟨mul_nonneg h12.1 h3'.1, by dsimp only [χAll]; nlinarith⟩
  have hχ_zero_out : ∀ z ∈ V_open, z ∉ N_supp → χAll z = 0 := fun z hz hnot => by
    obtain ⟨hθn, hφn, hrec⟩ := s32c_torusThickMap_r2bTorusUnpack hz.1
    let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr hθn⟩
    let φ : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr hφn⟩
    have hor : r2bTorusQ z < 1 / 16 + 5 * η_Q / 8 ∨
        ‖r2bTorusUnpackV z‖ < 5 * r_lo / 8 ∨ 1 + 3 * ε / 2 < ‖r2bTorusUnpackV z‖ := by
      by_contra hall; push Not at hall
      exact hnot ⟨((θ, φ), r2bTorusUnpackV z), ⟨hall.1, hall.2.1, hall.2.2⟩, hrec⟩
    dsimp only [χAll]
    rcases hor with hq | hlo | hhi
    · have h0 : χQ z = 0 := v0Bump1D_zero (by linarith) hq.le
      rw [h0, zero_mul, zero_mul]
    · have hsq : ‖r2bTorusUnpackV z‖ ^ 2 ≤ (5 * r_lo / 8) ^ 2 := by nlinarith [norm_nonneg (r2bTorusUnpackV z)]
      have h0 : χLo z = 0 := v0Bump1D_zero (by nlinarith) hsq
      rw [h0, mul_zero, zero_mul]
    · have hsq : (1 + 3 * ε / 2) ^ 2 ≤ ‖r2bTorusUnpackV z‖ ^ 2 := by nlinarith [norm_nonneg (r2bTorusUnpackV z)]
      have h1 : v0Bump1D ((1 + ε) ^ 2) ((1 + 3 * ε / 2) ^ 2) (‖r2bTorusUnpackV z‖ ^ 2) = 1 :=
        v0Bump1D_one (by nlinarith) hsq
      have h0 : χHi z = 0 := by dsimp only [χHi]; rw [h1, sub_self]
      rw [h0, mul_zero]
  have hpModel_id_out : ∀ z ∈ V_open, z ∉ N_supp → pModel z = z := fun z hz hnot => by
    have h0 := hχ_zero_out z hz hnot
    have hnv : ‖r2bTorusUnpackV z‖ ≠ 0 := (by linarith [hz.2.2.1] : 0 < ‖r2bTorusUnpackV z‖).ne'
    have ht : tgtRad z / ‖r2bTorusUnpackV z‖ = 1 := by
      dsimp only [tgtRad]; rw [h0]; simp [div_self hnv]
    dsimp only [pModel]; rw [ht, one_smul]
    exact (s32c_torusThickMap_r2bTorusUnpack hz.1).2.2
  have hpModel_mem_Nfull : ∀ z ∈ V_open, pModel z ∈ N_full := fun z hz => by
    obtain ⟨hθn, hφn, _⟩ := s32c_torusThickMap_r2bTorusUnpack hz.1
    let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr hθn⟩
    let φ : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr hφn⟩
    have hnv : 0 < ‖r2bTorusUnpackV z‖ := by linarith [hz.2.2.1]
    have hχb := hχ_bounds z
    have hmin_pos : 0 < min ‖r2bTorusUnpackV z‖ (1 + 3 * ε / 2) := lt_min hnv (by linarith)
    have ht_pos : 0 < tgtRad z := by
      dsimp only [tgtRad]
      nlinarith [min_le_left ‖r2bTorusUnpackV z‖ (1 + 3 * ε / 2),
        min_le_right ‖r2bTorusUnpackV z‖ (1 + 3 * ε / 2), hχb.1, hχb.2, hmin_pos]
    have ht_le : tgtRad z ≤ 1 + 2 * ε := by dsimp only [tgtRad]; nlinarith [hχb.1, hχb.2, hz.2.2.2, hε0]
    refine ⟨((θ, φ), (tgtRad z / ‖r2bTorusUnpackV z‖) • r2bTorusUnpackV z), ⟨?_, ?_⟩, rfl⟩
    · have hQz : 1 / 16 + η_Q / 2 < r2bTorusQ z := hz.2.1
      unfold r2bTorusQ at hQz
      change (1 / 16 : ℝ) ≤ _; linarith
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg ht_pos.le hnv.le),
        div_mul_cancel₀ _ hnv.ne']
      exact ht_le
  have hpModel_cd : ContDiffOn ℝ ∞ pModel V_open := by
    have hVsub : V_open ⊆ r2bTorusUnpackDom := fun _ hz => hz.1
    have hθ_cd : ContDiffOn ℝ ∞ r2bTorusUnpackTheta V_open := s32c_contDiffOn_r2bTorusUnpackTheta.mono hVsub
    have hφ_cd : ContDiffOn ℝ ∞ r2bTorusUnpackPhi V_open := s32c_contDiffOn_r2bTorusUnpackPhi.mono hVsub
    have hv_cd : ContDiffOn ℝ ∞ r2bTorusUnpackV V_open := contDiffOn_r2bTorusUnpackV.mono hVsub
    have hQ_cd : ContDiffOn ℝ ∞ r2bTorusQ V_open := s32c_contDiffOn_r2bTorusQ.mono hVsub
    have hv_ne : ∀ z ∈ V_open, r2bTorusUnpackV z ≠ 0 := fun z hz =>
      norm_ne_zero_iff.mp (by linarith [hz.2.2.1] : 0 < ‖r2bTorusUnpackV z‖).ne'
    have hnv_cd : ContDiffOn ℝ ∞ (fun z => ‖r2bTorusUnpackV z‖) V_open := hv_cd.norm ℝ hv_ne
    have hnsq_cd : ContDiffOn ℝ ∞ (fun z => ‖r2bTorusUnpackV z‖ ^ 2) V_open := hnv_cd.pow 2
    have hχAll_cd : ContDiffOn ℝ ∞ χAll V_open :=
      (((contDiff_v0Bump1D _ _).comp_contDiffOn hQ_cd).mul
        ((contDiff_v0Bump1D _ _).comp_contDiffOn hnsq_cd)).mul
        (contDiffOn_const.sub ((contDiff_v0Bump1D _ _).comp_contDiffOn hnsq_cd))
    have htgt_cd : ContDiffOn ℝ ∞ tgtRad V_open :=
      ((contDiffOn_const.sub hχAll_cd).mul hnv_cd).add (hχAll_cd.mul contDiffOn_const)
    have hsc_cd : ContDiffOn ℝ ∞ (fun z => tgtRad z / ‖r2bTorusUnpackV z‖) V_open :=
      htgt_cd.div hnv_cd fun z hz => (by linarith [hz.2.2.1] : 0 < ‖r2bTorusUnpackV z‖).ne'
    exact s32c_contDiff_torusThickMap.comp_contDiffOn
      ((hθ_cd.prodMk hφ_cd).prodMk (hsc_cd.smul hv_cd))
  -- Define global map `P : M → M`:
  let P : M → M := fun y => if y ∈ G '' V_open then G (pModel (G_inv y)) else y
  have hP_eq_out : ∀ y : M, y ∉ G '' N_supp → P y = y := fun y hy => by
    dsimp only [P]; split_ifs with hV
    · obtain ⟨hGy, hGinvV⟩ := hGinv_right y hV
      have hnot : G_inv y ∉ N_supp := fun hmem => hy ⟨G_inv y, hmem, hGy⟩
      rw [hpModel_id_out (G_inv y) hGinvV hnot, hGy]
    · rfl
  have hOpen_GV : IsOpen (G '' V_open) :=
    s32c_isOpen_image_of_localDiffeo4D hUG_open hV_open (hV_sub_Nfull.trans hFull_sub) hG_cd hG_bij
  have hP_cd_compl : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ P (G '' N_core)ᶜ := by
    intro y _
    by_cases hy : y ∈ G '' V_open
    · have hcomp : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun x => G (pModel (G_inv x))) (G '' V_open) :=
        hG_cd.comp ((hpModel_cd.contMDiffOn.comp hGinv_cd fun x hx => (hGinv_right x hx).2))
          fun x hx => hFull_sub (hpModel_mem_Nfull _ (hGinv_right x hx).2)
      have hev : P =ᶠ[𝓝 y] fun x => G (pModel (G_inv x)) :=
        Filter.mem_of_superset (hOpen_GV.mem_nhds hy) fun x hx => by
          show (if x ∈ G '' V_open then G (pModel (G_inv x)) else x) = G (pModel (G_inv x))
          rw [ite_eq_left hx]
      exact ((hcomp.contMDiffAt (hOpen_GV.mem_nhds hy)).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hnot_supp : y ∉ G '' N_supp := fun ⟨z, hz, hzy⟩ => hy ⟨z, hNsupp_sub_V hz, hzy⟩
      have hev : P =ᶠ[𝓝 y] id :=
        Filter.mem_of_superset (hGNsupp_cl.isOpen_compl.mem_nhds hnot_supp) fun x hx => hP_eq_out x hx
      exact (contMDiffAt_id.congr_of_eventuallyEq hev).contMDiffWithinAt
  refine ⟨P, hP_cd_compl, fun y hy => hP_eq_out y (fun h => hy (Set.image_mono hNsupp_sub_Ntrim h)), ?_⟩
  intro θ φ v hq hv_lo hv_hi
  set z : Euc4 := torusThickMap θ.1 φ.1 v
  have hv_lt2 : ‖v‖ < 2 := hv_hi.trans_lt (by linarith)
  have h0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv_lt2
  have h1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv_lt2
  obtain ⟨hdom, hV_eq, hΘ_eq, hΦ_eq⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
    (by linarith [(abs_lt.mp h0).1]) (by linarith [(abs_lt.mp h1).1])
  by_cases hzV : z ∈ V_open
  · have hP_val : P (G z) = G (pModel z) := by
      dsimp only [P]; rw [ite_eq_left ⟨z, hzV, rfl⟩, hGinv_left z hzV]
    have hnv : 0 < ‖v‖ := by linarith
    let t : ℝ := tgtRad z / ‖v‖
    have hχb := hχ_bounds z
    have htgt_ge_v : ‖v‖ ≤ tgtRad z := by
      by_cases hv32 : ‖v‖ ≤ 1 + 3 * ε / 2
      · dsimp only [tgtRad]; rw [hV_eq]; nlinarith
      · push Not at hv32
        have hsq : (1 + 3 * ε / 2) ^ 2 ≤ ‖r2bTorusUnpackV z‖ ^ 2 := by rw [hV_eq]; nlinarith
        have h1 : v0Bump1D ((1 + ε) ^ 2) ((1 + 3 * ε / 2) ^ 2) (‖r2bTorusUnpackV z‖ ^ 2) = 1 :=
          v0Bump1D_one (by nlinarith) hsq
        have hχ0 : χAll z = 0 := by dsimp only [χAll, χHi]; rw [h1, sub_self, mul_zero]
        dsimp only [tgtRad]; rw [hχ0, hV_eq]; ring_nf; exact le_rfl
    have htgt_le : tgtRad z ≤ 1 + 2 * ε := by
      dsimp only [tgtRad]; rw [hV_eq]; nlinarith
    have ht_ge1 : 1 ≤ t := (one_le_div hnv).mpr htgt_ge_v
    have htv_norm : ‖t • v‖ = tgtRad z := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
      exact div_mul_cancel₀ _ hnv.ne'
    have hP_eq : P (G z) = G (torusThickMap θ.1 φ.1 (t • v)) := by
      rw [hP_val]; dsimp only [pModel]; rw [hΘ_eq, hΦ_eq, hV_eq]
    refine ⟨t, ht_ge1, by rw [htv_norm]; exact htgt_le, hP_eq, fun hQge hvrlo => ?_⟩
    rw [htv_norm]
    by_cases hv1e : ‖v‖ ≤ 1 + ε
    · have hQ_val : 1 / 16 + 7 * η_Q / 8 ≤ r2bTorusQ z := by
        unfold r2bTorusQ; rw [hΘ_eq, hΦ_eq]; linarith
      have hQ1 : χQ z = 1 := v0Bump1D_one (by linarith) hQ_val
      have hLo_val : (7 * r_lo / 8) ^ 2 ≤ ‖r2bTorusUnpackV z‖ ^ 2 := by rw [hV_eq]; nlinarith
      have hLo1 : χLo z = 1 := v0Bump1D_one (by nlinarith) hLo_val
      have hHi_val : ‖r2bTorusUnpackV z‖ ^ 2 ≤ (1 + ε) ^ 2 := by rw [hV_eq]; nlinarith
      have hHi0 : v0Bump1D ((1 + ε) ^ 2) ((1 + 3 * ε / 2) ^ 2) (‖r2bTorusUnpackV z‖ ^ 2) = 0 :=
        v0Bump1D_zero (by nlinarith) hHi_val
      have hHi1 : χHi z = 1 := by change 1 - v0Bump1D _ _ _ = 1; rw [hHi0, sub_zero]
      have hAll1 : χAll z = 1 := by change χQ z * χLo z * χHi z = 1; rw [hQ1, hLo1, hHi1]; ring
      have htgt_eq : tgtRad z = 1 + 3 * ε / 2 := by
        change (1 - χAll z) * ‖r2bTorusUnpackV z‖ + χAll z * (1 + 3 * ε / 2) = _; rw [hAll1]; ring
      exact ⟨by linarith, fun _ => htgt_eq⟩
    · push Not at hv1e
      exact ⟨by linarith, fun h => (not_le_of_gt hv1e h).elim⟩
  · have hz_not_supp : z ∉ N_supp := fun h => hzV (hNsupp_sub_V h)
    have hGz_not_supp : G z ∉ G '' N_supp := by
      rintro ⟨w, hw, hEq⟩
      have hz_nf : z ∈ N_full := ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv_hi⟩, rfl⟩
      have hw_eq : w = z := hFull_inj (hNsupp_sub_V.trans hV_sub_Nfull hw) hz_nf hEq
      exact hz_not_supp (hw_eq ▸ hw)
    refine ⟨1, le_rfl, by simpa using hv_hi, by rw [one_smul, hP_eq_out (G z) hGz_not_supp], fun hQge hvrlo => ?_⟩
    have hv_ge : 1 + 2 * ε ≤ ‖v‖ := by
      by_contra hlt; push Not at hlt
      apply hzV
      refine ⟨hdom, ?_, by rw [hV_eq]; linarith, by rw [hV_eq]; exact hlt⟩
      unfold r2bTorusQ; rw [hΘ_eq, hΦ_eq]; linarith
    rw [one_smul]
    exact ⟨by linarith, fun h => by linarith⟩

end SmoothRadialPushout

/-! ## Section 3: Distinct-`x` Hit Shift Off `s32cVertSegSet P_MB` -/

section DistinctXHitShift

/-- **Distinct-`x` Horizontal Hit-Shift Diffeomorphism Off `s32cVertSegSet P_MB`
(`s32c_distinct_x_shift_hits_off_vertSegs`)**:
Composes `S32C_06B1.s32c_exists_horiz_shift_off_vertSegs` with tiny horizontal nudges inside
pairwise-disjoint open balls around the shifted hits (disjoint from `s32cVertSegSet P_MB` and
`parabLensBdry2D`), producing `φ : SmoothEucDiffeo 2` that:
- fixes `Metric.thickening δ_bdry parabLensBdry2D`, `parabLens2Dᶜ`, and `P_MB` pointwise,
- maps `W_V` into `W_V` (for any open `W_V ⊇ s32cVertSegSet P_MB`, preserving `V_MB` avoidance!),
- sends every `p ∈ P_hit` strictly off `s32cVertSegSet P_MB`, AND
- gives all points of `φ.toEquiv '' P_hit` **pairwise distinct `x`-coordinates**! -/
theorem s32c_distinct_x_shift_hits_off_vertSegs
    {P_MB P_hit W_V : Set (Euc 2)}
    (hPMB_fin : P_MB.Finite) (hPMB_int : P_MB ⊆ parabLensInt2D)
    (hPhit_fin : P_hit.Finite) (hPhit_int : P_hit ⊆ parabLensInt2D)
    (hDisj : Disjoint P_hit P_MB)
    (hWV_open : IsOpen W_V) (hV_sub_W : s32cVertSegSet P_MB ⊆ W_V) :
    ∃ (δ_bdry : ℝ) (φ : SmoothEucDiffeo 2),
      0 < δ_bdry ∧
      (∀ z : Euc 2, z ∈ Metric.thickening δ_bdry parabLensBdry2D ∨ z ∉ parabLens2D → φ.toEquiv z = z) ∧
      (∀ q ∈ P_MB, φ.toEquiv q = q) ∧
      (∀ z : Euc 2, z ∈ parabLens2D ↔ φ.toEquiv z ∈ parabLens2D) ∧
      (∀ z : Euc 2, z ∈ parabLensInt2D ↔ φ.toEquiv z ∈ parabLensInt2D) ∧
      (∀ z : Euc 2, z ∈ s32cVertSegSet P_MB → φ.toEquiv.symm z ∈ W_V) ∧
      (∀ p ∈ P_hit, φ.toEquiv p ∉ s32cVertSegSet P_MB) ∧
      Set.InjOn (fun p : Euc 2 => (φ.toEquiv p) 0) P_hit := by
  classical
  -- Step 1: First shift all `p ∈ P_hit` off `s32cVertSegSet P_MB` via `S32C_06B1`:
  obtain ⟨δ₁, φ₁, hδ₁0, hφ₁_fix, hφ₁_Wout, hφ₁_PMB, hφ₁_lens, hφ₁_int, hφ₁_W, hφ₁_offV⟩ :=
    s32c_exists_horiz_shift_off_vertSegs hPMB_fin hPMB_int hPhit_fin hPhit_int hDisj hWV_open hV_sub_W
  -- Step 2: Enumerate `P_hit` as `p : Fin N → Euc 2` and work with `q a := φ₁ (p a) ∈ parabLensInt2D \ V_MB`:
  let eH := hPhit_fin.equivFin
  let N : ℕ := Nat.card P_hit
  let p_orig : Fin N → Euc 2 := fun a => (eH.symm a).1
  let q_pt : Fin N → Euc 2 := fun a => φ₁.toEquiv (p_orig a)
  have hq_inj : Function.Injective q_pt := fun a b h =>
    eH.symm.injective (Subtype.ext (φ₁.toEquiv.injective h))
  have hq_open : ∀ a : Fin N, q_pt a ∈ parabLensInt2D \ s32cVertSegSet P_MB := fun a =>
    ⟨(hφ₁_int (p_orig a)).mp (hPhit_int (eH.symm a).2), hφ₁_offV (p_orig a) (eH.symm a).2⟩
  obtain ⟨r_b, hrb0, hrb_sub, hrb_pw⟩ :=
    s32c_exists_disjoint_radii_in_open hq_inj (isOpen_parabLensInt2D.sdiff (s32cVertSegSet_isClosed hPMB_fin)) hq_open
  -- Build smooth vector fields `V_a` supported in `ball (q_pt a) (r_b a / 2)` shifting horizontally by distinct `c_a`:
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hStep_each : ∀ a : Fin N, ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < r_b a / 4 ∧
      ∀ c : ℝ, 0 ≤ c → c ≤ c₀ →
        ∃ ψ : SmoothEucDiffeo 2,
          (∀ z : Euc 2, r_b a / 2 ≤ ‖z - q_pt a‖ → ψ.toEquiv z = z) ∧
          ψ.toEquiv (q_pt a) = q_pt a + c • e0 := fun a => by
    let χ : Euc 2 → ℝ := fun z => 1 - v0Bump1D ((r_b a / 3) ^ 2) ((r_b a / 2) ^ 2) (‖z - q_pt a‖ ^ 2)
    let V : Euc 2 → Euc 2 := fun z => χ z • e0
    have hχ_cd : ContDiff ℝ ∞ χ :=
      contDiff_const.sub ((contDiff_v0Bump1D _ _).comp ((contDiff_norm_sq_euc 2).comp (contDiff_id.sub contDiff_const)))
    have hV_cd : ContDiff ℝ ∞ V := hχ_cd.smul contDiff_const
    have hV_zero_ball : ∀ z : Euc 2, r_b a / 2 ≤ ‖z - q_pt a‖ → V z = 0 := fun z hz => by
      have hsq : (r_b a / 2) ^ 2 ≤ ‖z - q_pt a‖ ^ 2 := by nlinarith [hrb0 a]
      have h1 : v0Bump1D ((r_b a / 3) ^ 2) ((r_b a / 2) ^ 2) (‖z - q_pt a‖ ^ 2) = 1 :=
        v0Bump1D_one (by nlinarith [hrb0 a]) hsq
      dsimp only [V, χ]; rw [h1, sub_self, zero_smul]
    have hV_zero_R : ∀ z : Euc 2, ‖q_pt a‖ + r_b a + 1 ≤ ‖z‖ → V z = 0 := fun z hz => by
      apply hV_zero_ball
      have htri := norm_sub_norm_le z (q_pt a)
      linarith [hrb0 a]
    have hR_pos : 0 < ‖q_pt a‖ + r_b a + 1 := by linarith [norm_nonneg (q_pt a), hrb0 a]
    obtain ⟨c_max, hcmax0, hmk⟩ := v0_exists_compact_step_diffeo V hV_cd hR_pos hV_zero_R
    refine ⟨min c_max (r_b a / 5), lt_min hcmax0 (div_pos (hrb0 a) (by norm_num)),
      (min_le_right _ _).trans_lt (by linarith [hrb0 a]), fun c hc0 hcle => ?_⟩
    obtain ⟨ψ, hψ⟩ := hmk c hc0 (hcle.trans (min_le_left _ _))
    refine ⟨ψ, fun z hz => by rw [hψ z, hV_zero_ball z hz, smul_zero, add_zero], ?_⟩
    rw [hψ (q_pt a)]
    have hχ1 : χ (q_pt a) = 1 := by
      dsimp only [χ]; rw [sub_self, norm_zero, zero_pow two_ne_zero,
        v0Bump1D_zero (by nlinarith [hrb0 a]) (by positivity), sub_zero]
    dsimp only [V]; rw [hχ1, one_smul]
  choose c_max hcmax0 hcmax_lt hmk_each using hStep_each
  -- Choose `c : Fin N → ℝ` iteratively so all `(q_pt a) 0 + c a` are pairwise distinct!
  have hPickC : ∀ m : ℕ, m ≤ N → ∃ c : Fin N → ℝ,
      (∀ a : Fin N, 0 ≤ c a ∧ c a ≤ c_max a) ∧
      ∀ a b : Fin N, a.1 < m → b.1 < m → (q_pt a) 0 + c a = (q_pt b) 0 + c b → a = b := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨fun _ => 0, fun a => ⟨le_rfl, (hcmax0 a).le⟩, fun a _ ha => (Nat.not_lt_zero _ ha).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc_b, hc_inj⟩ := ih (Nat.le_of_succ_le hm)
      let a₀ : Fin N := ⟨m, hm⟩
      let bad : Finset ℝ :=
        (Finset.univ.filter fun b : Fin N => b.1 < m).image fun b => (q_pt b) 0 + c b - (q_pt a₀) 0
      obtain ⟨t, ht_Ioo, ht_not⟩ := ((Set.Ioo_infinite (hcmax0 a₀)).sdiff bad.finite_toSet).nonempty
      let c' : Fin N → ℝ := Function.update c a₀ t
      refine ⟨c', fun a => ?_, fun a b ha hb hEq => ?_⟩
      · by_cases ha0 : a = a₀
        · subst ha0; simp [c', ht_Ioo.1.le, ht_Ioo.2.le]
        · simp [c', ha0, hc_b a]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | hae
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hbe
          · have hneA : a ≠ a₀ := fun h => by rw [h] at ha'; exact lt_irrefl _ ha'
            have hneB : b ≠ a₀ := fun h => by rw [h] at hb'; exact lt_irrefl _ hb'
            have h1 : c' a = c a := Function.update_of_ne hneA t c
            have h2 : c' b = c b := Function.update_of_ne hneB t c
            rw [h1, h2] at hEq; exact hc_inj a b ha' hb' hEq
          · exfalso
            have hba : b = a₀ := Fin.ext hbe
            subst hba
            have hneA : a ≠ a₀ := fun h => by rw [h] at ha'; exact lt_irrefl _ ha'
            have h1 : c' a = c a := Function.update_of_ne hneA t c
            have h2 : c' a₀ = t := Function.update_self a₀ t c
            rw [h1, h2] at hEq
            exact ht_not (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha'⟩, by linarith⟩)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb' | hbe
          · exfalso
            have haa : a = a₀ := Fin.ext hae
            subst haa
            have hneB : b ≠ a₀ := fun h => by rw [h] at hb'; exact lt_irrefl _ hb'
            have h1 : c' a₀ = t := Function.update_self a₀ t c
            have h2 : c' b = c b := Function.update_of_ne hneB t c
            rw [h1, h2] at hEq
            exact ht_not (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb'⟩, by linarith⟩)
          · exact Fin.ext (hae.trans hbe.symm)
  obtain ⟨c_val, hc_b, hc_inj⟩ := hPickC N le_rfl
  choose ψ_a hψa_fix hψa_q using fun a : Fin N => hmk_each a (c_val a) (hc_b a).1 (hc_b a).2
  -- Compose `ψ_a` sequentially (disjoint supports in `ball (q_pt a) (r_b a / 2)`!):
  have hComp : ∀ m : ℕ, m ≤ N → ∃ Ψ : SmoothEucDiffeo 2,
      (∀ z : Euc 2, (∀ a : Fin N, a.1 < m → r_b a / 2 ≤ ‖z - q_pt a‖) → Ψ.toEquiv z = z) ∧
      (∀ a : Fin N, a.1 < m → Ψ.toEquiv (q_pt a) = q_pt a + c_val a • e0) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨⟨Equiv.refl _, contDiff_id, contDiff_id⟩, fun _ _ => rfl, fun _ ha => (Nat.not_lt_zero _ ha).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨Ψ, hΨ_fix, hΨ_q⟩ := ih (Nat.le_of_succ_le hm)
      let a₀ : Fin N := ⟨m, hm⟩
      let Ψ' : SmoothEucDiffeo 2 :=
        { toEquiv := Ψ.toEquiv.trans (ψ_a a₀).toEquiv
          contDiff_toFun := (ψ_a a₀).contDiff_toFun.comp Ψ.contDiff_toFun
          contDiff_invFun := Ψ.contDiff_invFun.comp (ψ_a a₀).contDiff_invFun }
      refine ⟨Ψ', fun z hz => ?_, fun a ha => ?_⟩
      · change (ψ_a a₀).toEquiv (Ψ.toEquiv z) = z
        rw [hΨ_fix z fun a ha => hz a (Nat.lt_succ_of_lt ha), hψa_fix a₀ z (hz a₀ (Nat.lt_succ_self m))]
      · change (ψ_a a₀).toEquiv (Ψ.toEquiv (q_pt a)) = q_pt a + c_val a • e0
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | hae
        · rw [hΨ_q a ha']
          have hmem_cb : q_pt a + c_val a • e0 ∈ Metric.closedBall (q_pt a) (r_b a) := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hc_b a).1]
            have he0n : ‖e0‖ = 1 := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
            rw [he0n, mul_one]; linarith [(hc_b a).2, hcmax_lt a, hrb0 a]
          have hout : r_b a₀ / 2 ≤ ‖(q_pt a + c_val a • e0) - q_pt a₀‖ := by
            by_contra hlt; push Not at hlt
            have hne : a ≠ a₀ := fun h => by subst h; exact lt_irrefl _ ha'
            exact Set.disjoint_left.mp (hrb_pw hne) hmem_cb
              (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [hrb0 a₀]))
          exact hψa_fix a₀ _ hout
        · have haa : a = a₀ := Fin.ext hae
          subst haa
          have hq_out : ∀ b : Fin N, b.1 < m → r_b b / 2 ≤ ‖q_pt a₀ - q_pt b‖ := fun b hb => by
            by_contra hlt; push Not at hlt
            have hne : b ≠ a₀ := fun h => by subst h; exact lt_irrefl _ hb
            exact Set.disjoint_left.mp (hrb_pw hne)
              (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [hrb0 b]))
              (Metric.mem_closedBall_self (hrb0 a₀).le)
          rw [hΨ_fix (q_pt a₀) hq_out, hψa_q a₀]
  obtain ⟨Ψ, hΨ_fix, hΨ_q⟩ := hComp N le_rfl
  -- Total diffeo `φ := Ψ ∘ φ₁`:
  let φ : SmoothEucDiffeo 2 :=
    { toEquiv := φ₁.toEquiv.trans Ψ.toEquiv
      contDiff_toFun := Ψ.contDiff_toFun.comp φ₁.contDiff_toFun
      contDiff_invFun := φ₁.contDiff_invFun.comp Ψ.contDiff_invFun }
  -- Compact union of closed balls `K_balls := ⋃ a, closedBall (q_pt a) (r_b a / 2) ⊆ parabLensInt2D \ V_MB`:
  let K_balls : Set (Euc 2) := ⋃ a : Fin N, Metric.closedBall (q_pt a) (r_b a / 2)
  have hKb_cl : IsClosed K_balls := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  have hKb_sub : K_balls ⊆ parabLensInt2D \ s32cVertSegSet P_MB := by
    rintro z hz; rcases Set.mem_iUnion.mp hz with ⟨a, ha⟩
    exact hrb_sub a (Metric.closedBall_subset_closedBall (by linarith [hrb0 a]) ha)
  have hBdry_sub_lens : parabLensBdry2D ⊆ parabLens2D := fun z hz => by
    have hsq : z 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hz.1, abs_nonneg (z 0)]
    refine ⟨hz.1, ?_, ?_⟩ <;> rcases hz.2 with h | h <;> linarith
  have hBdry_cl : IsClosed parabLensBdry2D :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      ((isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
  have hBdry_cpt : IsCompact parabLensBdry2D :=
    isCompact_parabLens2D.of_isClosed_subset hBdry_cl hBdry_sub_lens
  obtain ⟨δ₂, hδ₂0, hδ₂_sub⟩ := hBdry_cpt.exists_thickening_subset_open hKb_cl.isOpen_compl
    (fun z hz hKb => by
      have hint := (hKb_sub hKb).1
      rcases hz.2 with hlo | hhi <;> [linarith [hint.2.1]; linarith [hint.2.2]])
  have hΨ_fix_outK : ∀ z : Euc 2, z ∉ K_balls → Ψ.toEquiv z = z := fun z hz =>
    hΨ_fix z fun a _ => by
      by_contra hlt; push Not at hlt
      exact hz (Set.mem_iUnion.mpr ⟨a, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)⟩)
  have hΨ_mem_K : ∀ z : Euc 2, z ∈ K_balls ↔ Ψ.toEquiv z ∈ K_balls := fun z => by
    constructor
    · intro hz; by_contra hnot
      exact hnot (by rw [Ψ.toEquiv.injective (hΨ_fix_outK (Ψ.toEquiv z) hnot)]; exact hz)
    · intro hz; by_contra hnot
      rw [hΨ_fix_outK z hnot] at hz; exact hnot hz
  have hΨ_fix_V : ∀ z ∈ s32cVertSegSet P_MB, Ψ.toEquiv z = z := fun z hz =>
    hΨ_fix_outK z fun hK => (hKb_sub hK).2 hz
  refine ⟨min δ₁ δ₂, φ, lt_min hδ₁0 hδ₂0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change Ψ.toEquiv (φ₁.toEquiv z) = z
    have h1 : φ₁.toEquiv z = z := hφ₁_fix z (hz.imp (fun h => Metric.thickening_mono (min_le_left _ _) _ h) id)
    rw [h1]
    refine hΨ_fix_outK z fun hK => ?_
    rcases hz with hth | hout
    · exact hδ₂_sub (Metric.thickening_mono (min_le_right _ _) _ hth) hK
    · exact hout (parabLensInt2D_subset_parabLens2D (hKb_sub hK).1)
  · intro q hq
    change Ψ.toEquiv (φ₁.toEquiv q) = q
    rw [hφ₁_PMB q hq, hΨ_fix_V q (mem_s32cVertSegSet_self hq)]
  · intro z
    change z ∈ parabLens2D ↔ Ψ.toEquiv (φ₁.toEquiv z) ∈ parabLens2D
    rw [hφ₁_lens z]
    by_cases hK : φ₁.toEquiv z ∈ K_balls
    · exact ⟨fun _ => parabLensInt2D_subset_parabLens2D (hKb_sub ((hΨ_mem_K _).mp hK)).1,
             fun _ => parabLensInt2D_subset_parabLens2D (hKb_sub hK).1⟩
    · rw [hΨ_fix_outK _ hK]
  · intro z
    change z ∈ parabLensInt2D ↔ Ψ.toEquiv (φ₁.toEquiv z) ∈ parabLensInt2D
    rw [hφ₁_int z]
    by_cases hK : φ₁.toEquiv z ∈ K_balls
    · exact ⟨fun _ => (hKb_sub ((hΨ_mem_K _).mp hK)).1, fun _ => (hKb_sub hK).1⟩
    · rw [hΨ_fix_outK _ hK]
  · intro z hz
    change φ₁.toEquiv.symm (Ψ.toEquiv.symm z) ∈ W_V
    have hΨ_sym : Ψ.toEquiv.symm z = z := (Equiv.symm_apply_eq Ψ.toEquiv).mpr (hΨ_fix_V z hz).symm
    rw [hΨ_sym, hφ₁_W, Equiv.apply_symm_apply]
    exact hV_sub_W hz
  · intro p hp
    let a : Fin N := eH ⟨p, hp⟩
    have hpa : p_orig a = p := by dsimp only [p_orig, a]; rw [Equiv.symm_apply_apply]
    change Ψ.toEquiv (φ₁.toEquiv p) ∉ s32cVertSegSet P_MB
    rw [← hpa]
    change Ψ.toEquiv (q_pt a) ∉ s32cVertSegSet P_MB
    have hqK : q_pt a ∈ K_balls := Set.mem_iUnion.mpr ⟨a, Metric.mem_closedBall_self (by linarith [hrb0 a])⟩
    exact (hKb_sub ((hΨ_mem_K _).mp hqK)).2
  · intro p₁ hp₁ p₂ hp₂ hEq
    let a : Fin N := eH ⟨p₁, hp₁⟩
    let b : Fin N := eH ⟨p₂, hp₂⟩
    have hp₁a : p_orig a = p₁ := by dsimp only [p_orig, a]; rw [Equiv.symm_apply_apply]
    have hp₂b : p_orig b = p₂ := by dsimp only [p_orig, b]; rw [Equiv.symm_apply_apply]
    have h1 : (φ.toEquiv p₁) 0 = (q_pt a) 0 + c_val a := by
      rw [← hp₁a]; change (Ψ.toEquiv (q_pt a)) 0 = _; rw [hΨ_q a a.2]
      simp [e0]
    have h2 : (φ.toEquiv p₂) 0 = (q_pt b) 0 + c_val b := by
      rw [← hp₂b]; change (Ψ.toEquiv (q_pt b)) 0 = _; rw [hΨ_q b b.2]
      simp [e0]
    dsimp only at hEq
    rw [h1, h2] at hEq
    have hab := hc_inj a b a.2 b.2 hEq
    rw [← hp₁a, ← hp₂b, hab]

end DistinctXHitShift

/-! ## Section 4: 1D-Sard `v 0`-Shift & Local `θ`-Rotation Clearance on `W_wing` -/

section OneDSardWallClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- `stripDeriv` is globally `C^∞` on `ℝ` since its denominator stays `≥ 1 / 2`. -/
lemma s32c_contDiff_stripDeriv : ContDiff ℝ ∞ stripDeriv := by
  have hden : ContDiff ℝ ∞ (fun s : ℝ => 1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1))) :=
    contDiff_const.sub ((contDiff_id.pow 2).mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const))))
  have hsq : ContDiff ℝ ∞ (fun s : ℝ => Real.sqrt (1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1)))) :=
    hden.sqrt fun s => by linarith [(stripDeriv_denom_bounds s).1]
  exact contDiff_const.div hsq fun s => (Real.sqrt_pos.mpr (by linarith [(stripDeriv_denom_bounds s).1])).ne'

/-- Elementary `BoundaryS1` angle recovery for any wall point `θ` avoiding `{‖θ - e₀‖ ≤ 7/16}` and
the lower-right quadrant `t ∈ [-π/2, 0]`: gives `t_s ∈ (7/16, 3π/2)` with `θ = rotAngle2D t_s e₀`. -/
lemma s32c_unit_angle_from_wall (θ : BoundaryS1)
    (hθ_gt : (7 / 16 : ℝ) < ‖(θ : Euc 2) - torusBaseE0‖)
    (hθ_no_neg : ∀ t : ℝ, -Real.pi / 2 ≤ t → t ≤ 0 → (θ : Euc 2) ≠ rotAngle2D t torusBaseE0) :
    ∃ t_s : ℝ, (7 / 16 : ℝ) < t_s ∧ t_s < 3 * Real.pi / 2 ∧ (θ : Euc 2) = rotAngle2D t_s torusBaseE0 := by
  have hθn : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hsq : ((θ : Euc 2) 0) ^ 2 + ((θ : Euc 2) 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (θ : Euc 2); rw [Fin.sum_univ_two, hθn] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have h0_le : |(θ : Euc 2) 0| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg ((θ : Euc 2) 1)]
  set α : ℝ := Real.arccos ((θ : Euc 2) 0)
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hαpi : α ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos α = (θ : Euc 2) 0 := Real.cos_arccos (abs_le.mp h0_le).1 (abs_le.mp h0_le).2
  have hsin_sq : (Real.sin α) ^ 2 = ((θ : Euc 2) 1) ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq α; rw [hcos] at hcs; linarith
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi
  by_cases h1 : 0 ≤ (θ : Euc 2) 1
  · have hsin : Real.sin α = (θ : Euc 2) 1 := by nlinarith
    have hθ_eq : (θ : Euc 2) = rotAngle2D α torusBaseE0 := by
      ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, hcos, hsin]
    have hdist_sq : (7 / 16 : ℝ) ^ 2 < 2 - 2 * Real.cos α := by
      rw [← r2b_rotAngle2D_dist_sq_base α, ← hθ_eq]; nlinarith [norm_nonneg ((θ : Euc 2) - torusBaseE0)]
    have hle_sq : 2 - 2 * Real.cos α ≤ α ^ 2 := by
      have hhalf : 2 - 2 * Real.cos α = 4 * (Real.sin (α / 2)) ^ 2 := by
        have h := Real.cos_two_mul' (α / 2); have hcs := Real.cos_sq_add_sin_sq (α / 2)
        rw [show 2 * (α / 2) = α by ring] at h; nlinarith
      rw [hhalf]
      have hs := Real.abs_sin_le_abs (x := α / 2)
      have hsq2 : (Real.sin (α / 2)) ^ 2 ≤ (α / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (α / 2)), ← sq_abs (α / 2)]
        nlinarith [abs_nonneg (Real.sin (α / 2)), abs_nonneg (α / 2)]
      linarith
    refine ⟨α, by nlinarith, by linarith [Real.pi_pos], hθ_eq⟩
  · push Not at h1
    have hsin : Real.sin α = -((θ : Euc 2) 1) := by nlinarith
    let t_s : ℝ := 2 * Real.pi - α
    have hθ_eq : (θ : Euc 2) = rotAngle2D t_s torusBaseE0 := by
      ext i; fin_cases i
      · simp [t_s, rotAngle2D_torusBaseE0, Real.cos_two_pi_sub, hcos]
      · simp [t_s, rotAngle2D_torusBaseE0, Real.sin_two_pi_sub, hsin]
    have ht_gt : (7 / 16 : ℝ) < t_s := by dsimp only [t_s]; linarith [Real.pi_gt_three]
    have ht_lt : t_s < 3 * Real.pi / 2 := by
      by_contra hge; push Not at hge
      have hneg_eq : (θ : Euc 2) = rotAngle2D (-α) torusBaseE0 := by
        ext i; fin_cases i
        · simp [rotAngle2D_torusBaseE0, Real.cos_neg, hcos]
        · simp [rotAngle2D_torusBaseE0, Real.sin_neg, hsin]
      exact hθ_no_neg (-α) (by dsimp only [t_s] at hge; linarith) (by linarith) hneg_eq
    exact ⟨t_s, ht_gt, ht_lt, hθ_eq⟩

/-- For `t_s ∈ (7/16, 3π/2)` and `Δ := 7π/4 - t_s`, rotating any `θ : BoundaryS1` within `1/50` of
`rotAngle2D t_s e₀` (with `7/16 < ‖θ - e₀‖`) by `λ * Δ` (`λ ∈ [0, 1]`) stays strictly outside
`‖· - e₀‖ ≤ 7/16` throughout `[0, 1]`, and lands in `{rotAngle2D t' e₀ | -π/2 ≤ t' ≤ 0}` at `λ = 1`! -/
lemma s32c_theta_rot_path_props {t_s : ℝ} (ht_lo : (7 / 16 : ℝ) < t_s) (ht_hi : t_s < 3 * Real.pi / 2)
    (θ : BoundaryS1) (hθ_near : ‖(θ : Euc 2) - rotAngle2D t_s torusBaseE0‖ < 1 / 50)
    (hθ_gt : (7 / 16 : ℝ) < ‖(θ : Euc 2) - torusBaseE0‖) :
    let Δ : ℝ := 7 * Real.pi / 4 - t_s
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, (7 / 16 : ℝ) ^ 2 < ‖rotAngle2D (lam * Δ) θ.1 - torusBaseE0‖ ^ 2) ∧
    (∃ t' : ℝ, -Real.pi / 2 ≤ t' ∧ t' ≤ 0 ∧ rotAngle2D Δ θ.1 = rotAngle2D t' torusBaseE0) := by
  set Δ : ℝ := 7 * Real.pi / 4 - t_s
  have hθn : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  let u : Euc 2 := rotAngle2D (-t_s) θ.1
  have hun : ‖u‖ = 1 := by rw [norm_rotAngle2D, hθn]
  have hu_rot : rotAngle2D t_s u = θ.1 := by
    dsimp only [u]; rw [← rotAngle2D_add]; simp [rotAngle2D_zero]
  have hu_dist_sq : ‖u - torusBaseE0‖ ^ 2 = ‖(θ : Euc 2) - rotAngle2D t_s torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, u, rotAngle2D,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      Real.cos_neg, Real.sin_neg, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq t_s
    have hsq : ((θ : Euc 2) 0) ^ 2 + ((θ : Euc 2) 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq (θ : Euc 2); rw [Fin.sum_univ_two, hθn] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    nlinarith [sq_nonneg (Real.cos t_s), sq_nonneg (Real.sin t_s)]
  have hu_near : ‖u - torusBaseE0‖ < 1 / 50 := by
    nlinarith [norm_nonneg (u - torusBaseE0), norm_nonneg ((θ : Euc 2) - rotAngle2D t_s torusBaseE0)]
  have hu0_pos : 0 < u 0 := by
    have h0 : |u 0 - 1| < 1 / 50 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - torusBaseE0) 0).trans_lt hu_near
      simpa [PiLp.sub_apply, torusBaseE0] using this
    linarith [(abs_lt.mp h0).1]
  have hu1_lt : |u 1| < 1 / 50 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - torusBaseE0) 1).trans_lt hu_near
    simpa [PiLp.sub_apply, torusBaseE0] using this
  have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hun] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  set δ : ℝ := Real.arcsin (u 1)
  have hsin_δ : Real.sin δ = u 1 := Real.sin_arcsin (by linarith [(abs_lt.mp hu1_lt).1]) (by linarith [(abs_lt.mp hu1_lt).2])
  have hcos_δ : Real.cos δ = u 0 := by
    have hnn : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hcs := Real.cos_sq_add_sin_sq δ; rw [hsin_δ] at hcs; nlinarith
  have hu_eq : u = rotAngle2D δ torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, hcos_δ, hsin_δ]
  have hθ_eq : (θ : Euc 2) = rotAngle2D (t_s + δ) torusBaseE0 := by
    rw [← hu_rot, hu_eq, ← rotAngle2D_add]
  have hδ_lt : |δ| < 1 / 25 := by
    by_contra hge; push Not at hge
    have hpi := Real.pi_gt_three
    have hδ_le : |δ| ≤ Real.pi / 2 := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsin_lb : Real.sin (1 / 25) ≤ |Real.sin δ| := by
      have habs_sin : |Real.sin δ| = Real.sin |δ| := by
        rcases le_or_gt 0 δ with hnn | hneg
        · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [(abs_le.mp hδ_le).2]))]
        · rw [abs_of_neg hneg, Real.sin_neg, abs_of_nonpos (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -δ) (by linarith [(abs_le.mp hδ_le).1]), Real.sin_neg δ])]
      rw [habs_sin]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [abs_nonneg δ], by linarith⟩ hge
    have hcube := r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1 / 25)
    rw [hsin_δ] at hsin_lb; linarith
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith [Real.pi_pos]
  constructor
  · intro lam hlam
    set α : ℝ := t_s + δ + lam * Δ
    have hrot_eq : rotAngle2D (lam * Δ) θ.1 = rotAngle2D α torusBaseE0 := by
      rw [hθ_eq, ← rotAngle2D_add]; congr 1; ring
    rw [hrot_eq, r2b_rotAngle2D_dist_sq_base α]
    have hpi := Real.pi_gt_three
    have hα_lo : t_s + δ ≤ α := by dsimp only [α]; nlinarith [hlam.1]
    have hα_hi : α ≤ 7 * Real.pi / 4 + δ := by dsimp only [α, Δ]; nlinarith [hlam.2]
    have htd_pos : 0 < t_s + δ := by linarith [(abs_lt.mp hδ_lt).1]
    by_cases hα_pi : α ≤ Real.pi
    · have hcos_le : Real.cos α ≤ Real.cos (t_s + δ) :=
        Real.strictAntiOn_cos.antitoneOn ⟨htd_pos.le, by linarith⟩ ⟨by linarith, hα_pi⟩ hα_lo
      have hdist0 : (7 / 16 : ℝ) ^ 2 < 2 - 2 * Real.cos (t_s + δ) := by
        rw [← r2b_rotAngle2D_dist_sq_base, ← hθ_eq]; nlinarith [norm_nonneg ((θ : Euc 2) - torusBaseE0)]
      linarith
    · push Not at hα_pi
      have hsub_ge : Real.pi / 6 ≤ 2 * Real.pi - α := by linarith [(abs_lt.mp hδ_lt).2]
      have hsub_le : 2 * Real.pi - α ≤ Real.pi := by linarith
      have hcos_eq : Real.cos α = Real.cos (2 * Real.pi - α) := by rw [Real.cos_two_pi_sub]
      have hcos_le : Real.cos (2 * Real.pi - α) ≤ Real.cos (Real.pi / 6) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hsub_le⟩ hsub_ge
      rw [Real.cos_pi_div_six] at hcos_le
      have hsq3 : Real.sqrt 3 / 2 < 7 / 8 := by
        have h1 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 3]
      linarith
  · refine ⟨-Real.pi / 4 + δ, by linarith [(abs_lt.mp hδ_lt).1, Real.pi_gt_three],
      by linarith [(abs_lt.mp hδ_lt).2, Real.pi_gt_three], ?_⟩
    rw [hθ_eq, ← rotAngle2D_add]
    have harg : Δ + (t_s + δ) = (-Real.pi / 4 + δ) + 2 * Real.pi := by dsimp only [Δ]; ring
    rw [harg]
    ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Helper: smooth product bump `χ ∈ C^∞(Euc 2, [0, 1])` equal to `1` on an open neighborhood `V₁`
of compact `S_bad ⊆ U_w` and vanishing outside a compact `K_supp ⊆ U_w`! -/
private lemma s32c_exists_smooth_bump_compact_in_open
    {S_bad U_w : Set (Euc 2)} (hS_cpt : IsCompact S_bad) (hU_open : IsOpen U_w) (hSU : S_bad ⊆ U_w) :
    ∃ (V₁ K_supp : Set (Euc 2)) (χ : Euc 2 → ℝ),
      IsOpen V₁ ∧ S_bad ⊆ V₁ ∧ IsCompact K_supp ∧ K_supp ⊆ U_w ∧ V₁ ⊆ K_supp ∧
      ContDiff ℝ ∞ χ ∧
      (∀ p : Euc 2, 0 ≤ χ p ∧ χ p ≤ 1) ∧
      (∀ p ∈ V₁, χ p = 1) ∧
      (∀ p : Euc 2, p ∉ K_supp → χ p = 0) := by
  classical
  have hBall : ∀ x ∈ S_bad, ∃ r_x > 0, Metric.closedBall x r_x ⊆ U_w := fun x hx => by
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.mp hU_open x (hSU hx)
    exact ⟨r₀ / 2, half_pos hr₀, (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hsub⟩
  choose r_x hrx0 hrx_sub using hBall
  obtain ⟨F, hFcov⟩ := hS_cpt.elim_nhds_subcover'
    (fun x hx => Metric.ball x (r_x x hx / 2))
    (fun x hx => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos (hrx0 x hx))))
  let V₁ : Set (Euc 2) := ⋃ x ∈ F, Metric.ball x.1 (r_x x.1 x.2 / 2)
  let K_supp : Set (Euc 2) := ⋃ x ∈ F, Metric.closedBall x.1 (r_x x.1 x.2)
  let ψ (x : S_bad) (p : Euc 2) : ℝ :=
    1 - v0Bump1D ((r_x x.1 x.2 / 2) ^ 2) ((r_x x.1 x.2) ^ 2) (‖p - x.1‖ ^ 2)
  let χ (p : Euc 2) : ℝ := 1 - ∏ x ∈ F, (1 - ψ x p)
  have hψ_b : ∀ x p, 0 ≤ ψ x p ∧ ψ x p ≤ 1 := fun x p => by
    have hb := v0Bump1D_bounds (a := (r_x x.1 x.2 / 2) ^ 2) (b := (r_x x.1 x.2) ^ 2) (‖p - x.1‖ ^ 2)
    exact ⟨by dsimp only [ψ]; linarith, by dsimp only [ψ]; linarith⟩
  have hψ_cd : ∀ x, ContDiff ℝ ∞ (ψ x) := fun x =>
    contDiff_const.sub ((contDiff_v0Bump1D _ _).comp ((contDiff_norm_sq_euc 2).comp (contDiff_id.sub contDiff_const)))
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have hprod_cd : ∀ G : Finset S_bad, ContDiff ℝ ∞ (fun p : Euc 2 => ∏ x ∈ G, (1 - ψ x p)) := fun G => by
      induction G using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Euc 2 => (1 : ℝ)))
      | @insert a s ha ih =>
        have hEq : (fun p : Euc 2 => ∏ x ∈ insert a s, (1 - ψ x p)) =
            fun p => (1 - ψ a p) * ∏ x ∈ s, (1 - ψ x p) := by
          funext p; exact Finset.prod_insert ha
        rw [hEq]; exact (contDiff_const.sub (hψ_cd a)).mul ih
    exact contDiff_const.sub (hprod_cd F)
  have hprod_b : ∀ p, 0 ≤ ∏ x ∈ F, (1 - ψ x p) ∧ ∏ x ∈ F, (1 - ψ x p) ≤ 1 := fun p => by
    have hG : ∀ G : Finset S_bad, 0 ≤ ∏ x ∈ G, (1 - ψ x p) ∧ ∏ x ∈ G, (1 - ψ x p) ≤ 1 := fun G => by
      induction G using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 : 0 ≤ 1 - ψ a p := by linarith [(hψ_b a p).2]
        have ha1 : 1 - ψ a p ≤ 1 := by linarith [(hψ_b a p).1]
        exact ⟨mul_nonneg ha0 ih.1, by nlinarith⟩
    exact hG F
  refine ⟨V₁, K_supp, χ,
    isOpen_biUnion fun _ _ => Metric.isOpen_ball, hFcov,
    F.isCompact_biUnion fun _ _ => isCompact_closedBall _ _,
    Set.iUnion₂_subset fun x _ => hrx_sub x.1 x.2,
    Set.iUnion₂_mono fun x _ => Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (half_le_self (hrx0 x.1 x.2).le)),
    hχ_cd, fun p => ⟨by dsimp only [χ]; linarith [(hprod_b p).2], by dsimp only [χ]; linarith [(hprod_b p).1]⟩,
    fun p hp => ?_, fun p hp => ?_⟩
  · rcases Set.mem_iUnion₂.mp hp with ⟨x, hxF, hpx⟩
    have hsq : ‖p - x.1‖ ^ 2 ≤ (r_x x.1 x.2 / 2) ^ 2 := by
      have hlt : ‖p - x.1‖ < r_x x.1 x.2 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hpx
      nlinarith [norm_nonneg (p - x.1)]
    have h0 : v0Bump1D ((r_x x.1 x.2 / 2) ^ 2) ((r_x x.1 x.2) ^ 2) (‖p - x.1‖ ^ 2) = 0 :=
      v0Bump1D_zero (by nlinarith [hrx0 x.1 x.2]) hsq
    have hψ1 : ψ x p = 1 := by dsimp only [ψ]; rw [h0, sub_zero]
    have hp0 : ∏ y ∈ F, (1 - ψ y p) = 0 := Finset.prod_eq_zero hxF (by rw [hψ1, sub_self])
    dsimp only [χ]; rw [hp0, sub_zero]
  · have hprod1 : ∏ x ∈ F, (1 - ψ x p) = 1 := by
      refine Finset.prod_eq_one fun x hxF => ?_
      have hgt : r_x x.1 x.2 < ‖p - x.1‖ := by
        by_contra hle; push Not at hle
        exact hp (Set.mem_iUnion₂.mpr ⟨x, hxF, Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle)⟩)
      have hsq : (r_x x.1 x.2) ^ 2 ≤ ‖p - x.1‖ ^ 2 := by nlinarith [hrx0 x.1 x.2]
      have h1 : v0Bump1D ((r_x x.1 x.2 / 2) ^ 2) ((r_x x.1 x.2) ^ 2) (‖p - x.1‖ ^ 2) = 1 :=
        v0Bump1D_one (by nlinarith [hrx0 x.1 x.2]) hsq
      have hψ0 : ψ x p = 0 := by dsimp only [ψ]; rw [h1, sub_self]
      rw [hψ0, sub_zero]
    dsimp only [χ]; rw [hprod1, sub_self]

set_option maxHeartbeats 1600000 in
/-- **Single-Wing 1D-Sard `v 0`-Shift + `θ`-Rotation Clearance (`s32c_clear_KbB_on_compact_1D_single_wing`)**:
Clears ALL `W_wing ∩ v6StepDKbB Qv` hits off a compact 1D union of vertical segments `K_1D`,
fixing `K_fix` and modifying points ONLY inside `W_wing` (mapping into `W_wing`)! -/
theorem s32c_clear_KbB_on_compact_1D_single_wing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (hbasisA hbasisB)
    (hkind_eq : S1.kind l j = .parallelTorus m sgn α ρ_par hα hρ0 hρ hbasisA hbasisB)
    {ε_par : ℝ} (hε0 : 0 < ε_par) (h3ε8 : 3 * ε_par < 1 / 8)
    (hDom : s32cModelWingOpen ε_par ⊆ (S1.t l).torusOpenDom j)
    (hInj : Set.InjOn ((S1.t l).torusMap j) (s32cModelWingOpen ε_par))
    (hExt_eq : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
      ‖v‖ < 1 + 3 * ε_par →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v)))
    (hCap : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      (θ, φ) ∈ torusPunctured2D → 1 < ‖v‖ → ‖v‖ < 1 + 3 * ε_par →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv →
        (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
        1 / 2 < |v 1| ∧ v 0 = -(stripDeriv (v 1))⁻¹ ∧
        (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈ s32cParTorusWingCollar S1 l j ε_par)
    {f : Euc 2 → M} {U_sm : Set (Euc 2)}
    (hf_cont : ContinuousOn f parabLens2D)
    (hUsm_open : IsOpen U_sm)
    (hf_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_sm)
    {N_seg : ℕ} (x_seg y_lo y_hi : Fin N_seg → ℝ)
    (hSeg_sub : ∀ b : Fin N_seg, (fun y : ℝ => WithLp.toLp 2 ![x_seg b, y]) '' Set.Icc (y_lo b) (y_hi b) ⊆ parabLens2D)
    {K_fix : Set (Euc 2)} (hKfix_cl : IsClosed K_fix)
    (hBad_good : ∀ p ∈ (⋃ b : Fin N_seg, (fun y : ℝ => WithLp.toLp 2 ![x_seg b, y]) '' Set.Icc (y_lo b) (y_hi b)),
      f p ∈ s32cParTorusWingCollar S1 l j ε_par → f p ∈ v6StepDKbB Qv → p ∈ U_sm ∧ p ∉ K_fix)
    (hSbad_cpt : IsCompact {p ∈ (⋃ b : Fin N_seg, (fun y : ℝ => WithLp.toLp 2 ![x_seg b, y]) '' Set.Icc (y_lo b) (y_hi b)) |
      f p ∈ s32cParTorusWingCollar S1 l j ε_par ∧ f p ∈ v6StepDKbB Qv}) :
    let W_wing := s32cParTorusWingCollar S1 l j ε_par
    let K_1D := ⋃ b : Fin N_seg, (fun y : ℝ => WithLp.toLp 2 ![x_seg b, y]) '' Set.Icc (y_lo b) (y_hi b)
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ K_fix, f' p = f p) ∧
      (∀ p : Euc 2, f' p = f p ∨ (f p ∈ W_wing ∧ f' p ∈ W_wing)) ∧
      (∀ p ∈ K_1D, f' p ∈ W_wing → f' p ∉ v6StepDKbB Qv) := by
  classical
  have hk_kind := hKind l j; rw [hkind_eq] at hk_kind
  obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
  let G := (S1.t l).torusMap j
  let V_wing := s32cModelWingOpen ε_par
  let W_wing := s32cParTorusWingCollar S1 l j ε_par
  let segPt (b : Fin N_seg) (t : Euc 1) : Euc 2 := WithLp.toLp 2 ![x_seg b, t 0]
  have hsegPt_cd : ∀ b : Fin N_seg, ContDiff ℝ ∞ (segPt b) := fun b => by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  let K_1D : Set (Euc 2) := ⋃ b : Fin N_seg, (fun y : ℝ => WithLp.toLp 2 ![x_seg b, y]) '' Set.Icc (y_lo b) (y_hi b)
  have hK1D_sub : K_1D ⊆ parabLens2D := Set.iUnion_subset hSeg_sub
  have hK1D_cpt : IsCompact K_1D := isCompact_iUnion fun b =>
    isCompact_Icc.image (by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i <;> [exact continuous_const; exact continuous_id])
  have hW_open : IsOpen W_wing :=
    s32c_isOpen_image_of_localDiffeo4D ((S1.t l).htor_open j) (s32cModelWingOpen_isOpen ε_par)
      hDom ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
  obtain ⟨G_inv, hGinv_left, hGinv_right, hGinv_cd⟩ :=
    s32c_localDiffeo4D_smooth_inv ((S1.t l).htor_open j) (s32cModelWingOpen_isOpen ε_par)
      hDom ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) hInj
  let S_bad : Set (Euc 2) := {p ∈ K_1D | f p ∈ W_wing ∧ f p ∈ v6StepDKbB Qv}
  let U_w : Set (Euc 2) := (U_sm ∩ f ⁻¹' W_wing) \ K_fix
  have hUw_open : IsOpen U_w :=
    (hf_sm.continuousOn.isOpen_inter_preimage hUsm_open hW_open).sdiff hKfix_cl
  have hSbad_sub : S_bad ⊆ U_w := fun p hp =>
    let hg := hBad_good p hp.1 hp.2.1 hp.2.2
    ⟨⟨hg.1, hp.2.1⟩, hg.2⟩
  -- Build smooth bump `χ₁` supported in compact `K_supp ⊆ U_w`, equal to `1` on open `V₁ ⊇ S_bad`:
  obtain ⟨V₁, K_supp, χ₁, hV₁_open, hSbad_V₁, hKsupp_cpt, hKsupp_Uw, hV₁_Ksupp, hχ₁_cd, hχ₁_b, hχ₁_one, hχ₁_zero⟩ :=
    s32c_exists_smooth_bump_compact_in_open hSbad_cpt hUw_open hSbad_sub
  -- Smooth pullback coordinates `(zF, θF, φF, vF)` on `U_w`:
  let zF (p : Euc 2) : Euc4 := G_inv (f p)
  have hzF_mem : ∀ p ∈ U_w, zF p ∈ V_wing ∧ G (zF p) = f p := fun p hp =>
    ⟨(hGinv_right (f p) hp.1.2).2, (hGinv_right (f p) hp.1.2).1⟩
  have hzF_cd : ContDiffOn ℝ ∞ zF U_w :=
    contMDiffOn_iff_contDiffOn.mp (hGinv_cd.comp (hf_sm.mono (by exact fun _ hp => hp.1.1)) fun _ hp => hp.1.2)
  let θF (p : Euc 2) : Euc 2 := r2bTorusUnpackTheta (zF p)
  let φF (p : Euc 2) : Euc 2 := r2bTorusUnpackPhi (zF p)
  let vF (p : Euc 2) : Euc 2 := r2bTorusUnpackV (zF p)
  have hθF_cd : ContDiffOn ℝ ∞ θF U_w := s32c_contDiffOn_r2bTorusUnpackTheta.comp hzF_cd fun p hp => (hzF_mem p hp).1.1
  have hφF_cd : ContDiffOn ℝ ∞ φF U_w := s32c_contDiffOn_r2bTorusUnpackPhi.comp hzF_cd fun p hp => (hzF_mem p hp).1.1
  have hvF_cd : ContDiffOn ℝ ∞ vF U_w := contDiffOn_r2bTorusUnpackV.comp hzF_cd fun p hp => (hzF_mem p hp).1.1
  -- Wall function `hB(p) := (vF p) 0 + (stripDeriv ((vF p) 1))⁻¹` (`C^∞` on `U_w`):
  let hB (p : Euc 2) : ℝ := (vF p) 0 + (stripDeriv ((vF p) 1))⁻¹
  have hhB_cd : ContDiffOn ℝ ∞ hB U_w :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hvF_cd).add
      ((s32c_contDiff_stripDeriv.comp_contDiffOn
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hvF_cd)).inv
        fun p _ => by
          dsimp only [Function.comp_apply]
          linarith [(stripDeriv_bounds ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (vF p))).1])
  -- Uniform `c_max > 0` keeping `vF p + (χ₁ p * c, 0)` strictly inside `V_wing` on `K_supp` AND keeping
  -- `(K_1D ∩ K_supp) \ V₁` strictly away from `v6StepDKbB Qv`:
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0n : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
  have hcm1_ex : ∃ c₁ > 0, ∀ p ∈ K_supp, 1 + c₁ < ‖vF p‖ ∧ ‖vF p‖ + c₁ < 1 + 3 * ε_par := by
    by_cases hne : K_supp.Nonempty
    · let g_m (p : Euc 2) : ℝ := min (‖vF p‖ - 1) ((1 + 3 * ε_par) - ‖vF p‖)
      have hgm_c : ContinuousOn g_m K_supp :=
        ((hvF_cd.continuousOn.mono hKsupp_Uw).norm.sub continuousOn_const).inf
          (continuousOn_const.sub (hvF_cd.continuousOn.mono hKsupp_Uw).norm)
      obtain ⟨p_m, hpm, hmin⟩ := hKsupp_cpt.exists_isMinOn hne hgm_c
      have hm_pos : 0 < g_m p_m := lt_min (by linarith [(hzF_mem p_m (hKsupp_Uw hpm)).1.2.2.1])
        (by linarith [(hzF_mem p_m (hKsupp_Uw hpm)).1.2.2.2.1])
      refine ⟨g_m p_m / 2, half_pos hm_pos, fun p hp => ?_⟩
      have hle : g_m p_m ≤ g_m p := hmin hp
      exact ⟨by linarith [le_trans hle (min_le_left _ _)], by linarith [le_trans hle (min_le_right _ _)]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨1 / 4, by norm_num, fun p hp => by rw [hne] at hp; exact hp.elim⟩
  obtain ⟨c₁, hc₁0, hc₁_b⟩ := hcm1_ex
  let shiftZ (c : ℝ) (p : Euc 2) : Euc4 :=
    torusThickMap (θF p) (φF p) (vF p + (χ₁ p * c) • e0)
  have hshiftZ_wing : ∀ c : ℝ, 0 ≤ c → c ≤ c₁ → ∀ p ∈ K_supp, shiftZ c p ∈ V_wing := fun c hc0 hcle p hp => by
    have hzW := (hzF_mem p (hKsupp_Uw hp)).1
    obtain ⟨hθn, hφn, _⟩ := s32c_torusThickMap_r2bTorusUnpack hzW.1
    let θp : BoundaryS1 := ⟨θF p, mem_sphere_zero_iff_norm.mpr hθn⟩
    let φp : BoundaryS1 := ⟨φF p, mem_sphere_zero_iff_norm.mpr hφn⟩
    have hχ := hχ₁_b p
    have hnorm_sh : ‖(χ₁ p * c) • e0‖ ≤ c₁ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hχ.1 hc0), he0n, mul_one]; nlinarith
    have hlo : 1 < ‖vF p + (χ₁ p * c) • e0‖ := by
      have htri := norm_sub_norm_le (vF p) (-((χ₁ p * c) • e0))
      rw [sub_neg_eq_add, norm_neg] at htri; linarith [(hc₁_b p hp).1]
    have hhi : ‖vF p + (χ₁ p * c) • e0‖ < 1 + 3 * ε_par := by
      have htri := norm_add_le (vF p) ((χ₁ p * c) • e0)
      linarith [(hc₁_b p hp).2]
    have hy1 : (vF p + (χ₁ p * c) • e0) 1 = (vF p) 1 := by simp [e0]
    dsimp only [V_wing]
    rw [s32cModelWingOpen_eq_image hε0 (by linarith)]
    refine ⟨((θp, φp), vF p + (χ₁ p * c) • e0), ⟨?_, hlo, hhi, ?_⟩, rfl⟩
    · exact hzW.2.1
    · rw [hy1]; exact hzW.2.2.2.2
  have hcm2_ex : ∃ c₂ > 0, c₂ ≤ c₁ ∧
      ∀ c : ℝ, 0 ≤ c → c ≤ c₂ → ∀ p ∈ ((K_1D ∩ K_supp) \ V₁), G (shiftZ c p) ∉ v6StepDKbB Qv := by
    let K_rem : Set (Euc 2) := (K_1D ∩ K_supp) \ V₁
    have hKrem_cpt : IsCompact K_rem :=
      (hK1D_cpt.inter_right hKsupp_cpt.isClosed).diff hV₁_open
    have hKrem_miss : Disjoint (f '' K_rem) (v6StepDKbB Qv) := by
      rw [Set.disjoint_left]; rintro _ ⟨p, ⟨⟨hp1D, hpKs⟩, hpV1⟩, rfl⟩ hbB
      exact hpV1 (hSbad_V₁ ⟨hp1D, (hKsupp_Uw hpKs).1.2, hbB⟩)
    obtain ⟨δ_sep, hδsep0, hδsep⟩ :=
      s32c_compact_closed_pos_dist (hKrem_cpt.image_of_continuousOn (hf_cont.mono (by exact fun _ h => hK1D_sub h.1.1)))
        (s32c_v6StepDKbB_isClosed Qv) hKrem_miss
    -- Continuity of `(p, c) ↦ G (shiftZ c p)` on compact `K_rem × Icc 0 c₁`:
    let Φ (pc : Euc 2 × ℝ) : M := G (shiftZ pc.2 pc.1)
    have hΦ_cont : ContinuousOn Φ (K_rem ×ˢ Set.Icc 0 c₁) := by
      let S_dom : Set (Euc 2 × ℝ) := K_rem ×ˢ Set.Icc 0 c₁
      have hθ1 : ContinuousOn (fun pc : Euc 2 × ℝ => θF pc.1) S_dom :=
        (hθF_cd.continuousOn.mono (t := K_rem) (fun _ h => hKsupp_Uw h.1.2)).comp continuous_fst.continuousOn (by exact fun _ h => (by exact h.1))
      have hφ1 : ContinuousOn (fun pc : Euc 2 × ℝ => φF pc.1) S_dom :=
        (hφF_cd.continuousOn.mono (t := K_rem) (fun _ h => hKsupp_Uw h.1.2)).comp continuous_fst.continuousOn (by exact fun _ h => (by exact h.1))
      have hv1 : ContinuousOn (fun pc : Euc 2 × ℝ => vF pc.1) S_dom :=
        (hvF_cd.continuousOn.mono (t := K_rem) (fun _ h => hKsupp_Uw h.1.2)).comp continuous_fst.continuousOn (by exact fun _ h => (by exact h.1))
      have hsc : ContinuousOn (fun pc : Euc 2 × ℝ => (χ₁ pc.1 * pc.2) • e0) S_dom :=
        (((hχ₁_cd.continuous.comp continuous_fst).mul continuous_snd).smul continuous_const).continuousOn
      have hv_add : ContinuousOn (fun pc : Euc 2 × ℝ => vF pc.1 + (χ₁ pc.1 * pc.2) • e0) S_dom :=
        hv1.add hsc
      have harg : ContinuousOn (fun pc : Euc 2 × ℝ => ((θF pc.1, φF pc.1), vF pc.1 + (χ₁ pc.1 * pc.2) • e0)) S_dom :=
        (hθ1.prodMk hφ1).prodMk hv_add
      have hsh_c : ContinuousOn (fun pc : Euc 2 × ℝ => shiftZ pc.2 pc.1) S_dom := by
        simpa only [Function.comp_def, shiftZ] using s32c_torusThickMap_continuous.comp_continuousOn harg
      exact ((S1.t l).htor_cd j).continuousOn.comp hsh_c fun pc hpc => hDom (hshiftZ_wing pc.2 hpc.2.1 hpc.2.2 pc.1 hpc.1.1.2)
    have hUnif : UniformContinuousOn Φ (K_rem ×ˢ Set.Icc 0 c₁) :=
      (hKrem_cpt.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ_cont
    obtain ⟨δ_u, hδu0, hδu⟩ := Metric.uniformContinuousOn_iff.mp hUnif δ_sep hδsep0
    refine ⟨min c₁ (δ_u / 2), lt_min hc₁0 (half_pos hδu0), min_le_left _ _, fun c hc0 hcle p hp hbB => ?_⟩
    have h0_eq : Φ (p, 0) = f p := by
      dsimp only [Φ, shiftZ]; rw [mul_zero, zero_smul, add_zero,
        (s32c_torusThickMap_r2bTorusUnpack (hzF_mem p (hKsupp_Uw hp.1.2)).1.1).2.2, (hzF_mem p (hKsupp_Uw hp.1.2)).2]
    have hd_lt : dist (p, c) (p, (0 : ℝ)) < δ_u := by
      rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq, sub_zero, abs_of_nonneg hc0]
      exact hcle.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδu0))
    have hdist_M : dist (Φ (p, c)) (f p) < δ_sep := by
      rw [← h0_eq]
      exact hδu (p, c) ⟨hp, hc0, hcle.trans (min_le_left _ _)⟩ (p, 0) ⟨hp, le_rfl, hc₁0.le⟩ hd_lt
    have hge := hδsep (f p) ⟨p, hp, rfl⟩ (Φ (p, c)) hbB
    rw [dist_comm] at hdist_M; linarith
  obtain ⟨c₂, hc₂0, hc₂_le, hc₂_clear⟩ := hcm2_ex
  -- Apply 1D Sard to `g_b : Euc 1 → Euc 1`, `g_b t := !₂[hB (segPt b t)]` on `U_b := (segPt b) ⁻¹' U_w`:
  let U_b (b : Fin N_seg) : Set (Euc 1) := (segPt b) ⁻¹' U_w
  have hUb_open : ∀ b : Fin N_seg, IsOpen (U_b b) := fun b => hUw_open.preimage (hsegPt_cd b).continuous
  let g_b (b : Fin N_seg) (t : Euc 1) : Euc 1 := WithLp.toLp 2 ![hB (segPt b t)]
  have hgb_cd : ∀ b : Fin N_seg, ContDiffOn ℝ ∞ (g_b b) (U_b b) := fun b => by
    refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    fin_cases i
    exact hhB_cd.comp (hsegPt_cd b).contDiffOn fun _ ht => ht
  let critVal : Set (Euc 1) :=
    ⋃ b : Fin N_seg, g_b b '' {t ∈ U_b b | LinearMap.det (fderiv ℝ (g_b b) t).toLinearMap = 0}
  have hcrit_null : volume critVal = 0 :=
    measure_iUnion_null fun b =>
      volume_image_critical_eq_zero (hUb_open b) ((hgb_cd b).differentiableOn (by simp))
  let y_ctr : Euc 1 := WithLp.toLp 2 ![-(c₂ / 2)]
  have hball_ne : volume (Metric.ball y_ctr (c₂ / 2)) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr (half_pos hc₂0))
  obtain ⟨y_reg, hy_ball, hy_not_crit⟩ : ∃ y ∈ Metric.ball y_ctr (c₂ / 2), y ∉ critVal :=
    Set.not_subset.mp fun hsub => hball_ne (measure_mono_null hsub hcrit_null)
  let c : ℝ := -(y_reg 0)
  have hc_pos : 0 < c ∧ c < c₂ := by
    have hd : |y_reg 0 - (-(c₂ / 2))| < c₂ / 2 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y_reg - y_ctr) 0).trans_lt (Metric.mem_ball.mp hy_ball)
      simpa [y_ctr, PiLp.sub_apply] using this
    exact ⟨by dsimp only [c]; linarith [(abs_lt.mp hd).2], by dsimp only [c]; linarith [(abs_lt.mp hd).1]⟩
  have hy_reg_eq : y_reg = WithLp.toLp 2 ![-c] := by ext i; fin_cases i; simp [c]
  have hReg : ∀ b : Fin N_seg, IsRegularValueOn (g_b b) (U_b b) y_reg := fun b t ht hgt hdet =>
    hy_not_crit (Set.mem_iUnion.mpr ⟨b, t, ⟨ht, hdet⟩, hgt⟩)
  -- Finite zero set `Z_zero` of `hB + c` on `K_1D ∩ K_supp`:
  let K_b (b : Fin N_seg) : Set (Euc 1) :=
    {t : Euc 1 | t 0 ∈ Set.Icc (y_lo b) (y_hi b) ∧ segPt b t ∈ K_supp}
  have hKb_cpt : ∀ b : Fin N_seg, IsCompact (K_b b) := fun b => by
    have hIcc_e1 : IsCompact {t : Euc 1 | t 0 ∈ Set.Icc (y_lo b) (y_hi b)} := by
      have hEq : {t : Euc 1 | t 0 ∈ Set.Icc (y_lo b) (y_hi b)} =
          (fun r : ℝ => WithLp.toLp 2 ![r]) '' Set.Icc (y_lo b) (y_hi b) := by
        ext t; constructor
        · intro ht; exact ⟨t 0, ht, by ext i; fin_cases i; rfl⟩
        · rintro ⟨r, hr, rfl⟩; exact hr
      rw [hEq]
      exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_id))
    exact hIcc_e1.of_isClosed_subset
      ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).inter
        (hKsupp_cpt.isClosed.preimage (hsegPt_cd b).continuous))
      fun _ ht => ht.1
  let Z_zero : Set (Euc 2) := ⋃ b : Fin N_seg, segPt b '' (g_b b ⁻¹' {y_reg} ∩ K_b b)
  have hZzero_fin : Z_zero.Finite := Set.finite_iUnion fun b =>
    (regular_preimage_finite_of_isCompact (hUb_open b) ((hgb_cd b).of_le (by simp))
      (hReg b) (hKb_cpt b) (fun _ ht => hKsupp_Uw ht.2)).image (segPt b)
  -- Define Sard-shifted map `f_c`:
  let f_c (p : Euc 2) : M := if p ∈ U_w then G (shiftZ c p) else f p
  have hfc_out_Ksupp : ∀ p : Euc 2, p ∉ K_supp → f_c p = f p := fun p hp => by
    dsimp only [f_c]; split_ifs with hU
    · have h0 := hχ₁_zero p hp
      dsimp only [shiftZ]; rw [h0, zero_mul, zero_smul, add_zero,
        (s32c_torusThickMap_r2bTorusUnpack (hzF_mem p hU).1.1).2.2, (hzF_mem p hU).2]
    · rfl
  have hfc_wing : ∀ p : Euc 2, f_c p = f p ∨ (f p ∈ W_wing ∧ f_c p ∈ W_wing) := fun p => by
    by_cases hpK : p ∈ K_supp
    · right
      have hU := hKsupp_Uw hpK
      refine ⟨hU.1.2, ?_⟩
      dsimp only [f_c]; rw [ite_eq_left hU]
      exact ⟨shiftZ c p, hshiftZ_wing c hc_pos.1.le (hc_pos.2.le.trans hc₂_le) p hpK, rfl⟩
    · left; exact hfc_out_Ksupp p hpK
  have hfc_cont : ContinuousOn f_c parabLens2D := by
    intro p hp
    by_cases hpK : p ∈ K_supp
    · have hpU : p ∈ U_w := hKsupp_Uw hpK
      have hv_shU : ContinuousOn (fun p => vF p + (χ₁ p * c) • e0) U_w :=
        hvF_cd.continuousOn.add ((hχ₁_cd.continuous.mul continuous_const).smul continuous_const).continuousOn
      have hsh_U : ContinuousOn (shiftZ c) U_w := by
        simpa only [Function.comp_def, shiftZ] using
          s32c_torusThickMap_continuous.comp_continuousOn ((hθF_cd.continuousOn.prodMk hφF_cd.continuousOn).prodMk hv_shU)
      -- `f_c` agrees with `G ∘ shiftZ c` on `U_w`, wait: is `shiftZ c p ∈ torOpenDom` on all `U_w`?
      -- On `K_suppᶜ`, `f_c = f` (continuous!), and on `K_supp`, `shiftZ c p ∈ V_wing ⊆ torOpenDom`,
      -- so `shiftZ c ⁻¹' V_wing ∩ U_w` is an OPEN neighborhood of `K_supp`!
      let U_c : Set (Euc 2) := U_w ∩ shiftZ c ⁻¹' V_wing
      have hUc_open : IsOpen U_c := hsh_U.isOpen_inter_preimage hUw_open (s32cModelWingOpen_isOpen ε_par)
      have hpUc : p ∈ U_c := ⟨hpU, hshiftZ_wing c hc_pos.1.le (hc_pos.2.le.trans hc₂_le) p hpK⟩
      have hcomp_c : ContinuousOn (fun q => G (shiftZ c q)) U_c :=
        ((S1.t l).htor_cd j).continuousOn.comp (hsh_U.mono Set.inter_subset_left) fun _ hq => hDom hq.2
      have hev : f_c =ᶠ[𝓝 p] fun q => G (shiftZ c q) :=
        Filter.mem_of_superset (hUc_open.mem_nhds hpUc) fun q hq => by
          show (if q ∈ U_w then G (shiftZ c q) else f q) = _; rw [ite_eq_left hq.1]
      exact ((hcomp_c.continuousAt (hUc_open.mem_nhds hpUc)).congr hev.symm).continuousWithinAt
    · have hev : f_c =ᶠ[𝓝 p] f :=
        Filter.mem_of_superset (hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hpK) fun q hq => hfc_out_Ksupp q hq
      exact (hf_cont p hp).congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (hfc_out_Ksupp p hpK)
  -- Every `p ∈ K_1D` with `f_c p ∈ W_wing ∩ v6StepDKbB Qv` lies in `Z_zero ∩ V₁`!
  have hfc_bad_sub : ∀ p ∈ K_1D, f_c p ∈ W_wing → f_c p ∈ v6StepDKbB Qv → p ∈ Z_zero ∧ p ∈ V₁ := by
    intro p hp1D hpW hpbB
    have hpV1 : p ∈ V₁ := by
      by_contra hnotV1
      by_cases hpK : p ∈ K_supp
      · have hU := hKsupp_Uw hpK
        dsimp only [f_c] at hpbB; rw [ite_eq_left hU] at hpbB
        exact hc₂_clear c hc_pos.1.le hc_pos.2.le p ⟨⟨hp1D, hpK⟩, hnotV1⟩ hpbB
      · rw [hfc_out_Ksupp p hpK] at hpW hpbB
        exact hnotV1 (hSbad_V₁ ⟨hp1D, hpW, hpbB⟩)
    refine ⟨?_, hpV1⟩
    have hpK : p ∈ K_supp := hV₁_Ksupp hpV1
    have hU := hKsupp_Uw hpK
    have hχ1 : χ₁ p = 1 := hχ₁_one p hpV1
    dsimp only [f_c] at hpbB; rw [ite_eq_left hU] at hpbB
    have hshW := hshiftZ_wing c hc_pos.1.le (hc_pos.2.le.trans hc₂_le) p hpK
    obtain ⟨hθn, hφn, _⟩ := s32c_torusThickMap_r2bTorusUnpack (hzF_mem p hU).1.1
    let θp : BoundaryS1 := ⟨θF p, mem_sphere_zero_iff_norm.mpr hθn⟩
    let φp : BoundaryS1 := ⟨φF p, mem_sphere_zero_iff_norm.mpr hφn⟩
    let vp : Euc 2 := vF p + (χ₁ p * c) • e0
    have hvp_mem : 1 < ‖vp‖ ∧ ‖vp‖ < 1 + 3 * ε_par := by
      dsimp only [V_wing] at hshW
      rw [s32cModelWingOpen_eq_image hε0 (by linarith)] at hshW
      rcases hshW with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨_, hv1, hv2, _⟩, hEq⟩
      have hdom := (hzF_mem p hU).1.1
      have hvn : ‖vp‖ < 2 := by
        have htri := norm_add_le (vF p) ((χ₁ p * c) • e0)
        have hns : ‖(χ₁ p * c) • e0‖ ≤ c₁ := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hχ₁_b p).1 hc_pos.1.le), he0n, mul_one]; nlinarith [(hχ₁_b p).2]
        linarith [(hc₁_b p hpK).2]
      have h0 : |vp 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vp 0).trans_lt hvn
      have h1 : |vp 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vp 1).trans_lt hvn
      have hv'n : ‖v'‖ < 2 := hv2.trans (by linarith)
      have h0' : |v' 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans_lt hv'n
      have h1' : |v' 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans_lt hv'n
      have heqv : v' = vp := by
        have h := congrArg r2bTorusUnpackV hEq
        rw [(r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ') (by linarith [(abs_lt.mp h0').1]) (by linarith [(abs_lt.mp h1').1])).2.1,
            (r2bTorusUnpack_torusThickMap (θ := θp) (φ := φp) (by linarith [(abs_lt.mp h0).1]) (by linarith [(abs_lt.mp h1).1])).2.1] at h
        exact h
      rw [← heqv]; exact ⟨hv1, hv2⟩
    have hq_mem : (θp, φp) ∈ torusPunctured2D := by
      have hQ := (hzF_mem p hU).1.2.1; unfold r2bTorusQ at hQ; change (1 / 16 : ℝ) ≤ _; linarith
    have hv0_eq := (hCap θp φp vp hq_mem hvp_mem.1 hvp_mem.2 hpbB).2.2.1
    have hhB_eq : hB p = -c := by
      have h0 : vp 0 = (vF p) 0 + c := by dsimp only [vp]; rw [hχ1, one_mul]; simp [e0]
      have h1 : vp 1 = (vF p) 1 := by dsimp only [vp]; simp [e0]
      rw [h0, h1] at hv0_eq; dsimp only [hB]; linarith
    rcases Set.mem_iUnion.mp hp1D with ⟨b, y, hyIcc, rfl⟩
    refine Set.mem_iUnion.mpr ⟨b, WithLp.toLp 2 ![y], ⟨?_, hyIcc, hpK⟩, by ext i; fin_cases i <;> rfl⟩
    change g_b b (WithLp.toLp 2 ![y]) = y_reg
    rw [hy_reg_eq]; ext i; fin_cases i; simpa [g_b, segPt] using hhB_eq
  -- Step B: Finite local `θ`-rotations at `Z_hit := {q ∈ Z_zero ∩ V₁ | f_c q ∈ W_wing ∧ f_c q ∈ v6StepDKbB Qv}`:
  let Z_hit : Set (Euc 2) := {q ∈ Z_zero ∩ V₁ | f_c q ∈ W_wing ∧ f_c q ∈ v6StepDKbB Qv}
  have hZhit_fin : Z_hit.Finite := hZzero_fin.subset (by exact fun _ h => h.1.1)
  let eZ := hZhit_fin.equivFin
  let R_hit : ℕ := Nat.card Z_hit
  let q_hit : Fin R_hit → Euc 2 := fun s => (eZ.symm s).1
  have hq_inj : Function.Injective q_hit := fun a b h => eZ.symm.injective (Subtype.ext h)
  have hq_mem : ∀ s : Fin R_hit, q_hit s ∈ Z_hit := fun s => (eZ.symm s).2
  -- Extract target angle `t_s s ∈ (7/16, 3π/2)` and `7/16 < ‖θF (q_hit s) - e₀‖` for each `q_hit s`:
  have ht_ex : ∀ s : Fin R_hit, ∃ t_s : ℝ, (7 / 16 : ℝ) < t_s ∧ t_s < 3 * Real.pi / 2 ∧
      θF (q_hit s) = rotAngle2D t_s torusBaseE0 ∧ (7 / 16 : ℝ) < ‖θF (q_hit s) - torusBaseE0‖ := fun s => by
    have hqV1 : q_hit s ∈ V₁ := (hq_mem s).1.2
    have hqK : q_hit s ∈ K_supp := hV₁_Ksupp hqV1
    have hqU : q_hit s ∈ U_w := hKsupp_Uw hqK
    have hqbB : G (shiftZ c (q_hit s)) ∈ v6StepDKbB Qv := by
      have h := (hq_mem s).2.2; dsimp only [f_c] at h; rwa [ite_eq_left hqU] at h
    obtain ⟨hθn, hφn, _⟩ := s32c_torusThickMap_r2bTorusUnpack (hzF_mem (q_hit s) hqU).1.1
    let θp : BoundaryS1 := ⟨θF (q_hit s), mem_sphere_zero_iff_norm.mpr hθn⟩
    let φp : BoundaryS1 := ⟨φF (q_hit s), mem_sphere_zero_iff_norm.mpr hφn⟩
    let vp : Euc 2 := vF (q_hit s) + (χ₁ (q_hit s) * c) • e0
    have hvp_lt : ‖vp‖ < 1 + 3 * ε_par := by
      have htri := norm_add_le (vF (q_hit s)) ((χ₁ (q_hit s) * c) • e0)
      have hns : ‖(χ₁ (q_hit s) * c) • e0‖ ≤ c₁ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hχ₁_b (q_hit s)).1 hc_pos.1.le), he0n, mul_one]; nlinarith [(hχ₁_b (q_hit s)).2]
      linarith [(hc₁_b (q_hit s) hqK).2]
    have hvp0 : |vp 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vp 0).trans_lt hvp_lt).trans (by linarith)
    have hvp1 : |vp 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vp 1).trans_lt hvp_lt).trans (by linarith)
    have hQgt : (7 / 16 : ℝ) ^ 2 < ‖(θp : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φp : Euc 2) - torusBaseE0‖ ^ 2 :=
      (hzF_mem (q_hit s) hqU).1.2.1
    have hExt_q := hExt_eq θp φp vp hQgt hvp_lt
    have hqbB' : (S1.t l).torusMap j (torusThickMap θp.1 φp.1 vp) ∈ v6StepDKbB Qv := hqbB
    have hθ_gt : (7 / 16 : ℝ) < ‖(θp : Euc 2) - torusBaseE0‖ := by
      by_contra hle; push Not at hle
      rw [hExt_q] at hqbB'
      rcases Set.mem_iUnion.mp hqbB' with ⟨k, p, hp⟩
      have hball := (v0_cliffRhoSq_swarmParTorusMap sgn hα hρ0 hρ
        (mem_sphere_zero_iff_norm.mp θp.2) (mem_sphere_zero_iff_norm.mp φp.2) hvp0 hvp1).2
      have hz4 : swarmParTorusMap sgn α ρ_par (torusThickMap θp.1 φp.1 vp) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
      have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p =
          (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
        rw [hLift.basisB_map_eq k p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
      have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
      by_cases hkm : k = m
      · subst hkm
        have hEq := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le hz4 hp4 (hp.symm.trans hp_eq)
        obtain ⟨sv, hsv, hθs, _⟩ :=
          (r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα200 hρ0 hρ8 θp φp hvp0 hvp1).mp ⟨p, hEq⟩
        have hsv_le : |sv| ≤ 1258 / 10000 := by
          have : sv ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (α + ρ_par * stripAngle ((swarmParFlipV1 sgn vp) 1))]
          exact (abs_le_of_sq_le_sq this (by norm_num)).trans (by norm_num)
        exact r2b_parTorus_theta_not_in_wall_of_near_e0 hρ0 (by linarith) hle hsv_le hθs
      · have h1 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hz4, rfl⟩
        have h2 := (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le ⟨_, hp4, rfl⟩
        rw [← hp_eq, hp] at h2
        exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hkm)) h1 h2
    have hθ_no_neg : ∀ t : ℝ, -Real.pi / 2 ≤ t → t ≤ 0 → (θp : Euc 2) ≠ rotAngle2D t torusBaseE0 := fun t ht1 ht2 hEq => by
      rw [hExt_q, hEq] at hqbB'
      exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 ht1 ht2 φp hvp0 hvp1 hqbB'
    obtain ⟨t_s, ht_lo, ht_hi, ht_eq⟩ := s32c_unit_angle_from_wall θp hθ_gt hθ_no_neg
    exact ⟨t_s, ht_lo, ht_hi, ht_eq, hθ_gt⟩
  choose t_s hts_lo hts_hi hts_eq hθ_gt_s using ht_ex
  -- Pairwise-disjoint tiny balls `closedBall (q_hit s) (δ s) ⊆ V₁`, avoiding `Z_zero \ {q_hit s}`,
  -- with `‖θF p - rotAngle2D (t_s s) e₀‖ < 1/50` and `7/16 < ‖θF p - e₀‖`:
  have hBall_s : ∀ s : Fin R_hit, ∃ r_s > 0,
      Metric.closedBall (q_hit s) r_s ⊆ V₁ ∧
      (∀ q ∈ Z_zero, q ≠ q_hit s → q ∉ Metric.closedBall (q_hit s) r_s) ∧
      (∀ p ∈ Metric.closedBall (q_hit s) r_s,
        ‖θF p - rotAngle2D (t_s s) torusBaseE0‖ < 1 / 50 ∧ (7 / 16 : ℝ) < ‖θF p - torusBaseE0‖) := fun s => by
    let U_s : Set (Euc 2) :=
      V₁ ∩ (Z_zero \ {q_hit s})ᶜ ∩
        (U_w ∩ θF ⁻¹' (Metric.ball (rotAngle2D (t_s s) torusBaseE0) (1 / 50) ∩
          {u : Euc 2 | (7 / 16 : ℝ) < ‖u - torusBaseE0‖}))
    have hUs_open : IsOpen U_s :=
      (hV₁_open.inter (hZzero_fin.subset (by exact fun _ h => h.1)).isClosed.isOpen_compl).inter
        (hθF_cd.continuousOn.isOpen_inter_preimage hUw_open
          (Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)))
    have hqs_Us : q_hit s ∈ U_s := by
      refine ⟨⟨(hq_mem s).1.2, fun h => h.2 rfl⟩, hKsupp_Uw (hV₁_Ksupp (hq_mem s).1.2), ?_, hθ_gt_s s⟩
      rw [Metric.mem_ball, hts_eq s, dist_self]; norm_num
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hUs_open (q_hit s) hqs_Us
    refine ⟨r₀ / 2, half_pos hr₀,
      fun p hp => (hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀) hp)).1.1,
      fun q hqZ hqne hqB => (hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀) hqB)).1.2 ⟨hqZ, hqne⟩,
      fun p hp => ?_⟩
    have hmem := (hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀) hp)).2.2
    exact ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hmem.1, hmem.2⟩
  choose r_s hrs0 hrs_V1 hrs_noZ hrs_θ using hBall_s
  have hδ_ex : ∀ s : Fin R_hit, ∃ δ > 0, δ ≤ r_s s ∧
      ∀ s' : Fin R_hit, s' ≠ s → 2 * δ < ‖q_hit s - q_hit s'‖ := fun s => by
    by_cases hne : (Finset.univ.erase s).Nonempty
    · let dmin : ℝ := (Finset.univ.erase s).inf' hne fun s' => ‖q_hit s - q_hit s'‖
      have hdmin0 : 0 < dmin := (Finset.lt_inf'_iff hne).mpr fun s' hs' =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hs').1 (hq_inj h.symm)))
      refine ⟨min (r_s s) (dmin / 4), lt_min (hrs0 s) (by linarith), min_le_left _ _, fun s' hs' => ?_⟩
      have hle : dmin ≤ ‖q_hit s - q_hit s'‖ := Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hs', Finset.mem_univ _⟩)
      have h1 : min (r_s s) (dmin / 4) ≤ dmin / 4 := min_le_right _ _
      linarith
    · exact ⟨r_s s, hrs0 s, le_rfl, fun s' hs' => False.elim (hne ⟨s', Finset.mem_erase.mpr ⟨hs', Finset.mem_univ _⟩⟩)⟩
  choose δ hδ0 hδ_le hδ_sep using hδ_ex
  have hδ_pw : Pairwise fun s₁ s₂ : Fin R_hit =>
      Disjoint (Metric.closedBall (q_hit s₁) (δ s₁)) (Metric.closedBall (q_hit s₂) (δ s₂)) := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]; intro p hp1 hp2
    have hd1 : ‖q_hit s₁ - p‖ ≤ δ s₁ := by
      rw [← dist_eq_norm, dist_comm]; exact Metric.mem_closedBall.mp hp1
    have hd2 : ‖p - q_hit s₂‖ ≤ δ s₂ := by
      rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hp2
    have htri : ‖q_hit s₁ - q_hit s₂‖ ≤ ‖q_hit s₁ - p‖ + ‖p - q_hit s₂‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (q_hit s₁ - p) (p - q_hit s₂)
    have h1 := hδ_sep s₁ s₂ hne.symm
    have h2 := hδ_sep s₂ s₁ hne
    rw [norm_sub_rev] at h2
    linarith
  -- Smooth local `θ`-rotation angle bump:
  let Δ_s (s : Fin R_hit) : ℝ := 7 * Real.pi / 4 - t_s s
  let χ₂ (s : Fin R_hit) (p : Euc 2) : ℝ :=
    1 - v0Bump1D ((δ s / 2) ^ 2) ((δ s) ^ 2) (‖p - q_hit s‖ ^ 2)
  have hχ₂_cont : ∀ s : Fin R_hit, Continuous (χ₂ s) := fun s =>
    continuous_const.sub ((contDiff_v0Bump1D _ _).continuous.comp
      ((contDiff_norm_sq_euc 2).continuous.comp (continuous_id.sub continuous_const)))
  have hχ₂_b : ∀ s p, 0 ≤ χ₂ s p ∧ χ₂ s p ≤ 1 := fun s p => by
    have hb := v0Bump1D_bounds (a := (δ s / 2) ^ 2) (b := (δ s) ^ 2) (‖p - q_hit s‖ ^ 2)
    exact ⟨by dsimp only [χ₂]; linarith, by dsimp only [χ₂]; linarith⟩
  have hχ₂_one : ∀ s : Fin R_hit, χ₂ s (q_hit s) = 1 := fun s => by
    have h0 : v0Bump1D ((δ s / 2) ^ 2) ((δ s) ^ 2) (‖q_hit s - q_hit s‖ ^ 2) = 0 :=
      v0Bump1D_zero (by nlinarith [hδ0 s]) (by rw [sub_self, norm_zero, zero_pow (by norm_num)]; exact sq_nonneg _)
    dsimp only [χ₂]; rw [h0, sub_zero]
  have hχ₂_zero : ∀ s p, p ∉ Metric.closedBall (q_hit s) (δ s) → χ₂ s p = 0 := fun s p hp => by
    have hgt : δ s < ‖p - q_hit s‖ := by
      rw [← dist_eq_norm]; exact not_le.mp (by simpa [Metric.mem_closedBall] using hp)
    have h1 : v0Bump1D ((δ s / 2) ^ 2) ((δ s) ^ 2) (‖p - q_hit s‖ ^ 2) = 1 :=
      v0Bump1D_one (by nlinarith [hδ0 s]) (by nlinarith [hδ0 s])
    dsimp only [χ₂]; rw [h1, sub_self]
  let rotAng (p : Euc 2) : ℝ := ∑ s : Fin R_hit, χ₂ s p * Δ_s s
  have hrotAng_cont : Continuous rotAng :=
    continuous_finsetSum _ fun s _ => (hχ₂_cont s).mul continuous_const
  have hrotAng_out : ∀ p, (∀ s : Fin R_hit, p ∉ Metric.closedBall (q_hit s) (δ s)) → rotAng p = 0 := fun p hp =>
    Finset.sum_eq_zero fun s _ => by rw [hχ₂_zero s p (hp s), zero_mul]
  have hrotAng_in : ∀ s p, p ∈ Metric.closedBall (q_hit s) (δ s) → rotAng p = χ₂ s p * Δ_s s := fun s p hp => by
    dsimp only [rotAng]
    rw [Finset.sum_eq_single s]
    · intro s' _ hs'; rw [hχ₂_zero s' p (Set.disjoint_left.mp (hδ_pw hs'.symm) hp), zero_mul]
    · intro h; exact (h (Finset.mem_univ s)).elim
  let rotShiftZ (p : Euc 2) : Euc4 :=
    torusThickMap (rotAngle2D (rotAng p) (θF p)) (φF p) (vF p + (χ₁ p * c) • e0)
  let f' (p : Euc 2) : M := if p ∈ U_w then G (rotShiftZ p) else f p
  have hf'_eq_fc_out : ∀ p, (∀ s : Fin R_hit, p ∉ Metric.closedBall (q_hit s) (δ s)) → f' p = f_c p := fun p hp => by
    dsimp only [f', f_c]; split_ifs with hU
    · congr 1; dsimp only [rotShiftZ, shiftZ]; rw [hrotAng_out p hp, rotAngle2D_zero]
    · rfl
  have hf'_out_Ksupp : ∀ p, p ∉ K_supp → f' p = f p := fun p hp => by
    rw [hf'_eq_fc_out p fun s hs => hp (hV₁_Ksupp (hrs_V1 s (Metric.closedBall_subset_closedBall (hδ_le s) hs))),
      hfc_out_Ksupp p hp]
  have hrotShiftZ_wing : ∀ p ∈ K_supp, rotShiftZ p ∈ V_wing := fun p hp => by
    by_cases hball : ∃ s : Fin R_hit, p ∈ Metric.closedBall (q_hit s) (δ s)
    · rcases hball with ⟨s, hps⟩
      have hU := hKsupp_Uw hp
      have hzW := (hzF_mem p hU).1
      obtain ⟨hθn, hφn, _⟩ := s32c_torusThickMap_r2bTorusUnpack hzW.1
      let θp : BoundaryS1 := ⟨θF p, mem_sphere_zero_iff_norm.mpr hθn⟩
      let φp : BoundaryS1 := ⟨φF p, mem_sphere_zero_iff_norm.mpr hφn⟩
      let θ' : BoundaryS1 := ⟨rotAngle2D (rotAng p) θp.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hθn]⟩
      have hθ_props := hrs_θ s p (Metric.closedBall_subset_closedBall (hδ_le s) hps)
      have hpath := s32c_theta_rot_path_props (hts_lo s) (hts_hi s) θp hθ_props.1 hθ_props.2
      have hQgt : (7 / 16 : ℝ) ^ 2 < ‖(θ' : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φp : Euc 2) - torusBaseE0‖ ^ 2 := by
        have h1 := hpath.1 (χ₂ s p) (hχ₂_b s p)
        have hEq : (θ' : Euc 2) = rotAngle2D (χ₂ s p * Δ_s s) θp.1 := by
          change rotAngle2D (rotAng p) θp.1 = _; rw [hrotAng_in s p hps]
        rw [hEq]; nlinarith [sq_nonneg ‖(φp : Euc 2) - torusBaseE0‖]
      have hχ := hχ₁_b p
      have hnorm_sh : ‖(χ₁ p * c) • e0‖ ≤ c₁ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hχ.1 hc_pos.1.le), he0n, mul_one]; nlinarith [hc_pos.2, hc₂_le]
      have hlo : 1 < ‖vF p + (χ₁ p * c) • e0‖ := by
        have htri := norm_sub_norm_le (vF p) (-((χ₁ p * c) • e0))
        rw [sub_neg_eq_add, norm_neg] at htri; linarith [(hc₁_b p hp).1]
      have hhi : ‖vF p + (χ₁ p * c) • e0‖ < 1 + 3 * ε_par := by
        have htri := norm_add_le (vF p) ((χ₁ p * c) • e0); linarith [(hc₁_b p hp).2]
      have hy1 : (vF p + (χ₁ p * c) • e0) 1 = (vF p) 1 := by simp [e0]
      dsimp only [V_wing]
      rw [s32cModelWingOpen_eq_image hε0 (by linarith)]
      exact ⟨((θ', φp), vF p + (χ₁ p * c) • e0), ⟨hQgt, hlo, hhi, by rw [hy1]; exact hzW.2.2.2.2⟩, rfl⟩
    · push Not at hball
      dsimp only [rotShiftZ]; rw [hrotAng_out p hball, rotAngle2D_zero]
      exact hshiftZ_wing c hc_pos.1.le (hc_pos.2.le.trans hc₂_le) p hp
  have hrotShiftZ_contU : ContinuousOn rotShiftZ U_w := by
    have hθ0 : ContinuousOn (fun p => θF p 0) U_w :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hθF_cd.continuousOn
    have hθ1 : ContinuousOn (fun p => θF p 1) U_w :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hθF_cd.continuousOn
    have hrot_cont : ContinuousOn (fun p => rotAngle2D (rotAng p) (θF p)) U_w := by
      unfold rotAngle2D
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact ((Real.continuous_cos.comp hrotAng_cont).continuousOn.mul hθ0).sub
          ((Real.continuous_sin.comp hrotAng_cont).continuousOn.mul hθ1)
      · exact ((Real.continuous_sin.comp hrotAng_cont).continuousOn.mul hθ0).add
          ((Real.continuous_cos.comp hrotAng_cont).continuousOn.mul hθ1)
    have hv_shU : ContinuousOn (fun p => vF p + (χ₁ p * c) • e0) U_w :=
      hvF_cd.continuousOn.add ((hχ₁_cd.continuous.mul continuous_const).smul continuous_const).continuousOn
    simpa only [Function.comp_def, rotShiftZ] using
      s32c_torusThickMap_continuous.comp_continuousOn ((hrot_cont.prodMk hφF_cd.continuousOn).prodMk hv_shU)
  refine ⟨f', ?_, ?_, ?_, ?_⟩
  · -- `ContinuousOn f' parabLens2D`:
    intro p hp
    by_cases hpK : p ∈ K_supp
    · let U_c' : Set (Euc 2) := U_w ∩ rotShiftZ ⁻¹' V_wing
      have hUc'_open : IsOpen U_c' := hrotShiftZ_contU.isOpen_inter_preimage hUw_open (s32cModelWingOpen_isOpen ε_par)
      have hpUc' : p ∈ U_c' := ⟨hKsupp_Uw hpK, hrotShiftZ_wing p hpK⟩
      have hcomp_c' : ContinuousOn (fun q => G (rotShiftZ q)) U_c' :=
        ((S1.t l).htor_cd j).continuousOn.comp (hrotShiftZ_contU.mono Set.inter_subset_left) fun _ hq => hDom hq.2
      have hev : f' =ᶠ[𝓝 p] fun q => G (rotShiftZ q) :=
        Filter.mem_of_superset (hUc'_open.mem_nhds hpUc') fun q hq => by
          show (if q ∈ U_w then G (rotShiftZ q) else f q) = _; rw [ite_eq_left hq.1]
      exact ((hcomp_c'.continuousAt (hUc'_open.mem_nhds hpUc')).congr hev.symm).continuousWithinAt
    · have hev : f' =ᶠ[𝓝 p] f :=
        Filter.mem_of_superset (hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hpK) fun q hq => hf'_out_Ksupp q hq
      exact (hf_cont p hp).congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (hf'_out_Ksupp p hpK)
  · -- `∀ p ∈ K_fix, f' p = f p`:
    intro p hp; dsimp only [f']; rw [ite_eq_right (fun hU => hU.2 hp)]
  · -- `∀ p, f' p = f p ∨ (f p ∈ W_wing ∧ f' p ∈ W_wing)`:
    intro p
    by_cases hpK : p ∈ K_supp
    · right
      have hU := hKsupp_Uw hpK
      refine ⟨hU.1.2, ?_⟩
      dsimp only [f']; rw [ite_eq_left hU]
      exact ⟨rotShiftZ p, hrotShiftZ_wing p hpK, rfl⟩
    · left; exact hf'_out_Ksupp p hpK
  · -- `∀ p ∈ K_1D, f' p ∈ W_wing → f' p ∉ v6StepDKbB Qv`:
    intro p hp1D hpW hpbB
    by_cases hball : ∃ s : Fin R_hit, p ∈ Metric.closedBall (q_hit s) (δ s)
    · rcases hball with ⟨s, hps⟩
      have hpV1 : p ∈ V₁ := hrs_V1 s (Metric.closedBall_subset_closedBall (hδ_le s) hps)
      have hpK : p ∈ K_supp := hV₁_Ksupp hpV1
      have hpU : p ∈ U_w := hKsupp_Uw hpK
      have hχ1 : χ₁ p = 1 := hχ₁_one p hpV1
      dsimp only [f'] at hpbB; rw [ite_eq_left hpU] at hpbB
      obtain ⟨hθn, hφn, _⟩ := s32c_torusThickMap_r2bTorusUnpack (hzF_mem p hpU).1.1
      let θp : BoundaryS1 := ⟨θF p, mem_sphere_zero_iff_norm.mpr hθn⟩
      let φp : BoundaryS1 := ⟨φF p, mem_sphere_zero_iff_norm.mpr hφn⟩
      let θ' : BoundaryS1 := ⟨rotAngle2D (rotAng p) θp.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hθn]⟩
      let vp : Euc 2 := vF p + (χ₁ p * c) • e0
      have hnorm_sh : ‖(χ₁ p * c) • e0‖ ≤ c₁ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hχ₁_b p).1 hc_pos.1.le), he0n, mul_one]; nlinarith [hc_pos.2, hc₂_le]
      have hvp_lo : 1 < ‖vp‖ := by
        have htri := norm_sub_norm_le (vF p) (-((χ₁ p * c) • e0))
        rw [sub_neg_eq_add, norm_neg] at htri; linarith [(hc₁_b p hpK).1]
      have hvp_hi : ‖vp‖ < 1 + 3 * ε_par := by
        have htri := norm_add_le (vF p) ((χ₁ p * c) • e0); linarith [(hc₁_b p hpK).2]
      have hθ_props := hrs_θ s p (Metric.closedBall_subset_closedBall (hδ_le s) hps)
      have hpath := s32c_theta_rot_path_props (hts_lo s) (hts_hi s) θp hθ_props.1 hθ_props.2
      have hQgt : (7 / 16 : ℝ) ^ 2 < ‖(θ' : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φp : Euc 2) - torusBaseE0‖ ^ 2 := by
        have h1 := hpath.1 (χ₂ s p) (hχ₂_b s p)
        have hEq : (θ' : Euc 2) = rotAngle2D (χ₂ s p * Δ_s s) θp.1 := by
          change rotAngle2D (rotAng p) θp.1 = _; rw [hrotAng_in s p hps]
        rw [hEq]; nlinarith [sq_nonneg ‖(φp : Euc 2) - torusBaseE0‖]
      by_cases hpeq : p = q_hit s
      · subst hpeq
        obtain ⟨t', ht'1, ht'2, ht'eq⟩ := hpath.2
        have hrot_eq : (θ' : Euc 2) = rotAngle2D t' torusBaseE0 := by
          change rotAngle2D (rotAng (q_hit s)) θp.1 = _
          rw [hrotAng_in s (q_hit s) hps, hχ₂_one s, one_mul, ht'eq]
        have hvp0 : |vp 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vp 0).trans_lt hvp_hi).trans (by linarith)
        have hvp1 : |vp 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vp 1).trans_lt hvp_hi).trans (by linarith)
        have hExt_p := hExt_eq θ' φp vp hQgt hvp_hi
        change (S1.t l).torusMap j (torusThickMap θ'.1 φp.1 vp) ∈ v6StepDKbB Qv at hpbB
        rw [hExt_p, hrot_eq] at hpbB
        exact r2b_parTorus_neg_quad_disj_v6KbB Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 ht'1 ht'2 φp hvp0 hvp1 hpbB
      · -- `p ≠ q_hit s`: then `hCap` forces `vp 0 = -(stripDeriv (vp 1))⁻¹`, so `p ∈ Z_zero \ {q_hit s}`, contradicting `hrs_noZ`!
        have hq_mem' : (θ', φp) ∈ torusPunctured2D := by change (1 / 16 : ℝ) ≤ _; linarith
        have hv0_eq := (hCap θ' φp vp hq_mem' hvp_lo hvp_hi hpbB).2.2.1
        have hhB_eq : hB p = -c := by
          have h0 : vp 0 = (vF p) 0 + c := by dsimp only [vp]; rw [hχ1, one_mul]; simp [e0]
          have h1 : vp 1 = (vF p) 1 := by dsimp only [vp]; simp [e0]
          rw [h0, h1] at hv0_eq; dsimp only [hB]; linarith
        have hpZ : p ∈ Z_zero := by
          rcases Set.mem_iUnion.mp hp1D with ⟨b, y, hyIcc, rfl⟩
          refine Set.mem_iUnion.mpr ⟨b, WithLp.toLp 2 ![y], ⟨?_, hyIcc, hpK⟩, by ext i; fin_cases i <;> rfl⟩
          change g_b b (WithLp.toLp 2 ![y]) = y_reg
          rw [hy_reg_eq]; ext i; fin_cases i; simpa [g_b, segPt] using hhB_eq
        exact hrs_noZ s p hpZ hpeq (Metric.closedBall_subset_closedBall (hδ_le s) hps)
    · push Not at hball
      rw [hf'_eq_fc_out p hball] at hpW hpbB
      have hbad := hfc_bad_sub p hp1D hpW hpbB
      have hpZhit : p ∈ Z_hit := ⟨hbad, hpW, hpbB⟩
      let s₀ : Fin R_hit := eZ ⟨p, hpZhit⟩
      have hpeq : q_hit s₀ = p := by
        dsimp only [q_hit, s₀]; exact congrArg Subtype.val (eZ.symm_apply_apply ⟨p, hpZhit⟩)
      exact hball s₀ (hpeq ▸ Metric.mem_closedBall_self (hδ0 s₀).le)

/-- **Multi-Wing 1D-Sard `K_bB` Clearance in `⋃ W_wing a` (`s32c_clear_KbB_on_compact_1D_in_Wwing`)**:
Iterates `s32c_clear_KbB_on_compact_1D_single_wing` across a finite pairwise-disjoint family of
open wing collars `W_wing a` (`a : Fin M_par`), clearing **100% of `v6StepDKbB Qv` hits** off a compact 1D
union of vertical segments `K_1D` whenever `f '' K_1D` already avoids `K_bB_out := v6StepDKbB Qv \ ⋃ W_wing a`!
Modifies points ONLY inside `⋃ W_wing a` (mapping each `W_wing a` into itself) and fixes `K_fix`! -/
theorem s32c_clear_KbB_on_compact_1D_in_Wwing
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    {M_par : ℕ} (idx : Fin M_par → Σ l : Qv.Q.S.κ, Fin (S1.C l).g)
    (hidx_par : ∀ a : Fin M_par, ∃ m sgn α ρ_par hα hρ0 hρ hA hB,
      S1.kind (idx a).1 (idx a).2 = .parallelTorus m sgn α ρ_par hα hρ0 hρ hA hB)
    (ε_par : Fin M_par → ℝ)
    (hε_b : ∀ a : Fin M_par, 0 < ε_par a ∧ 3 * ε_par a < 1 / 8)
    (hW_pw : Pairwise fun a b : Fin M_par =>
      Disjoint (s32cParTorusWingCollar S1 (idx a).1 (idx a).2 (ε_par a))
        (s32cParTorusWingCollar S1 (idx b).1 (idx b).2 (ε_par b)))
    (hW_props : ∀ a : Fin M_par,
      s32cModelWingOpen (ε_par a) ⊆ (S1.t (idx a).1).torusOpenDom (idx a).2 ∧
      Set.InjOn ((S1.t (idx a).1).torusMap (idx a).2) (s32cModelWingOpen (ε_par a)) ∧
      IsOpen (s32cParTorusWingCollar S1 (idx a).1 (idx a).2 (ε_par a)) ∧
      (∀ (m : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ) (hα hρ0 hρ hA hB),
        S1.kind (idx a).1 (idx a).2 = .parallelTorus m sgn α ρ_par hα hρ0 hρ hA hB →
        ∀ (θ φ : BoundaryS1) (v : Euc 2),
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
          ‖v‖ < 1 + 3 * ε_par a →
          (S1.t (idx a).1).torusMap (idx a).2 (torusThickMap θ.1 φ.1 v) =
            (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v))) ∧
      (∀ (θ φ : BoundaryS1) (v : Euc 2),
        (θ, φ) ∈ torusPunctured2D → 1 < ‖v‖ → ‖v‖ < 1 + 3 * ε_par a →
        (S1.t (idx a).1).torusMap (idx a).2 (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv →
          (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
          1 / 2 < |v 1| ∧ v 0 = -(stripDeriv (v 1))⁻¹ ∧
          (S1.t (idx a).1).torusMap (idx a).2 (torusThickMap θ.1 φ.1 v) ∈
            s32cParTorusWingCollar S1 (idx a).1 (idx a).2 (ε_par a)))
    {f : Euc 2 → M} {U_sm : Set (Euc 2)}
    (hf_cont : ContinuousOn f parabLens2D)
    (hUsm_open : IsOpen U_sm)
    (hf_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_sm)
    {N_seg : ℕ} (x_seg y_lo y_hi : Fin N_seg → ℝ)
    (hSeg_sub : ∀ b : Fin N_seg, (fun y : ℝ => WithLp.toLp 2 ![x_seg b, y]) '' Set.Icc (y_lo b) (y_hi b) ⊆ parabLens2D)
    {K_fix : Set (Euc 2)} (hKfix_cl : IsClosed K_fix)
    (hf_no_out : Disjoint (f '' (⋃ b : Fin N_seg, (fun y : ℝ => WithLp.toLp 2 ![x_seg b, y]) '' Set.Icc (y_lo b) (y_hi b)))
      (v6StepDKbB Qv \ ⋃ a : Fin M_par, s32cParTorusWingCollar S1 (idx a).1 (idx a).2 (ε_par a)))
    (hBad_good : ∀ p ∈ (⋃ b : Fin N_seg, (fun y : ℝ => WithLp.toLp 2 ![x_seg b, y]) '' Set.Icc (y_lo b) (y_hi b)),
      f p ∈ v6StepDKbB Qv → p ∈ U_sm ∧ p ∉ K_fix) :
    let W_wing (a : Fin M_par) := s32cParTorusWingCollar S1 (idx a).1 (idx a).2 (ε_par a)
    let K_1D := ⋃ b : Fin N_seg, (fun y : ℝ => WithLp.toLp 2 ![x_seg b, y]) '' Set.Icc (y_lo b) (y_hi b)
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ K_fix, f' p = f p) ∧
      (∀ p : Euc 2, f' p = f p ∨ ∃ a : Fin M_par, f p ∈ W_wing a ∧ f' p ∈ W_wing a) ∧
      Disjoint (f' '' K_1D) (v6StepDKbB Qv) := by
  classical
  let W_wing (a : Fin M_par) : Set M := s32cParTorusWingCollar S1 (idx a).1 (idx a).2 (ε_par a)
  let K_1D : Set (Euc 2) := ⋃ b : Fin N_seg, (fun y : ℝ => WithLp.toLp 2 ![x_seg b, y]) '' Set.Icc (y_lo b) (y_hi b)
  have hK1D_sub : K_1D ⊆ parabLens2D := Set.iUnion_subset hSeg_sub
  have hK1D_cpt : IsCompact K_1D := isCompact_iUnion fun b =>
    isCompact_Icc.image (by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i <;> [exact continuous_const; exact continuous_id])
  have hStep : ∀ k : ℕ, k ≤ M_par →
      ∃ fk : Euc 2 → M,
        ContinuousOn fk parabLens2D ∧
        (∀ p ∈ K_fix, fk p = f p) ∧
        (∀ p : Euc 2, fk p = f p ∨ ∃ a : Fin M_par, a.1 < k ∧ f p ∈ W_wing a ∧ fk p ∈ W_wing a) ∧
        (∀ a : Fin M_par, a.1 < k → ∀ p ∈ K_1D, fk p ∈ W_wing a → fk p ∉ v6StepDKbB Qv) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨f, hf_cont, fun _ _ => rfl, fun _ => Or.inl rfl, fun a ha => (Nat.not_lt_zero _ ha).elim⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨fk, hfk_cont, hfk_fix, hfk_wing, hfk_clr⟩ := ih (Nat.le_of_succ_le hk_le)
      let a : Fin M_par := ⟨k, hk_le⟩
      have hfk_eq_on_Wa : ∀ p : Euc 2, f p ∈ W_wing a → fk p = f p := fun p hp => by
        rcases hfk_wing p with h | ⟨b, hbk, hpb, _⟩
        · exact h
        · exact (Set.disjoint_left.mp (hW_pw (show b ≠ a from fun h => by subst h; exact Nat.lt_irrefl _ hbk)) hpb hp).elim
      have hfk_Wa_iff : ∀ p : Euc 2, fk p ∈ W_wing a ↔ f p ∈ W_wing a := fun p => by
        constructor
        · intro h
          rcases hfk_wing p with heq | ⟨b, hbk, _, hkb⟩
          · rwa [← heq]
          · exact (Set.disjoint_left.mp (hW_pw (show b ≠ a from fun h => by subst h; exact Nat.lt_irrefl _ hbk)) hkb h).elim
        · intro h; rwa [hfk_eq_on_Wa p h]
      let U_a : Set (Euc 2) := U_sm ∩ f ⁻¹' W_wing a
      have hUa_open : IsOpen U_a := hf_sm.continuousOn.isOpen_inter_preimage hUsm_open (hW_props a).2.2.1
      have hfk_sm_Ua : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ fk U_a :=
        (hf_sm.mono Set.inter_subset_left).congr fun p hp => hfk_eq_on_Wa p hp.2
      have hSbad_cpt : IsCompact {p ∈ K_1D | fk p ∈ W_wing a ∧ fk p ∈ v6StepDKbB Qv} := by
        let U_oth : Set M := ⋃ (b : Fin M_par) (_ : b ≠ a), W_wing b
        have hUoth_open : IsOpen U_oth := isOpen_iUnion fun b => isOpen_iUnion fun _ => (hW_props b).2.2.1
        have hEq : {p ∈ K_1D | fk p ∈ W_wing a ∧ fk p ∈ v6StepDKbB Qv} =
            K_1D ∩ f ⁻¹' (v6StepDKbB Qv ∩ U_othᶜ) := by
          ext p; constructor
          · rintro ⟨hp1D, hpWa, hpbB⟩
            have hpWa0 : f p ∈ W_wing a := (hfk_Wa_iff p).mp hpWa
            rw [hfk_eq_on_Wa p hpWa0] at hpbB
            refine ⟨hp1D, hpbB, fun h => ?_⟩
            rcases Set.mem_iUnion₂.mp h with ⟨b, hba, hpb⟩
            exact Set.disjoint_left.mp (hW_pw hba) hpb hpWa0
          · rintro ⟨hp1D, hpbB, hnot⟩
            have hpU : f p ∈ ⋃ b : Fin M_par, W_wing b := by
              by_contra hnu
              exact Set.disjoint_left.mp hf_no_out ⟨p, hp1D, rfl⟩ ⟨hpbB, hnu⟩
            rcases Set.mem_iUnion.mp hpU with ⟨b, hpb⟩
            have hba : b = a := by
              by_contra hne
              exact hnot (Set.mem_iUnion₂.mpr ⟨b, hne, hpb⟩)
            subst hba
            refine ⟨hp1D, (hfk_Wa_iff p).mpr hpb, ?_⟩
            rwa [hfk_eq_on_Wa p hpb]
        rw [hEq]
        have hcl : IsClosed (K_1D ∩ f ⁻¹' (v6StepDKbB Qv ∩ U_othᶜ)) :=
          (hf_cont.mono hK1D_sub).preimage_isClosed_of_isClosed hK1D_cpt.isClosed
            ((s32c_v6StepDKbB_isClosed Qv).inter hUoth_open.isClosed_compl)
        exact hK1D_cpt.of_isClosed_subset hcl (fun _ h => h.1)
      obtain ⟨m, sgn, α, ρ_par, hα, hρ0, hρ, hA, hB, hkind_eq⟩ := hidx_par a
      obtain ⟨fk1, hfk1_cont, hfk1_fix, hfk1_wing, hfk1_clr⟩ :=
        s32c_clear_KbB_on_compact_1D_single_wing Qv hLift hCorner_pw S1 hKind (idx a).1 (idx a).2
          m sgn α ρ_par hα hρ0 hρ hA hB hkind_eq (hε_b a).1 (hε_b a).2
          (hW_props a).1 (hW_props a).2.1 ((hW_props a).2.2.2.1 m sgn α ρ_par hα hρ0 hρ hA hB hkind_eq)
          (hW_props a).2.2.2.2 hfk_cont hUa_open hfk_sm_Ua x_seg y_lo y_hi hSeg_sub hKfix_cl
          (fun p hp1D hpWa hpbB => by
            have hpWa0 := (hfk_Wa_iff p).mp hpWa
            rw [hfk_eq_on_Wa p hpWa0] at hpbB
            exact ⟨⟨(hBad_good p hp1D hpbB).1, hpWa0⟩, (hBad_good p hp1D hpbB).2⟩)
          hSbad_cpt
      refine ⟨fk1, hfk1_cont, fun p hp => (hfk1_fix p hp).trans (hfk_fix p hp), fun p => ?_, fun b hbk p hp1D hpWb => ?_⟩
      · rcases hfk1_wing p with heq | ⟨hpWa, hp1Wa⟩
        · rw [heq]
          rcases hfk_wing p with h | ⟨b, hbk, h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨b, Nat.lt_succ_of_lt hbk, h1, h2⟩
        · exact Or.inr ⟨a, Nat.lt_succ_self k, (hfk_Wa_iff p).mp hpWa, hp1Wa⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hbk with hlt | heq
        · rcases hfk1_wing p with hfk1_eq | ⟨_, hp1Wa⟩
          · rw [hfk1_eq] at hpWb ⊢; exact hfk_clr b hlt p hp1D hpWb
          · exact (Set.disjoint_left.mp (hW_pw (show b ≠ a from fun h => by subst h; exact Nat.lt_irrefl _ hlt)) hpWb hp1Wa).elim
        · have hba : b = a := Fin.ext heq
          subst hba
          exact hfk1_clr p hp1D hpWb
  obtain ⟨f', hf'_cont, hf'_fix, hf'_wing, hf'_clr⟩ := hStep M_par le_rfl
  refine ⟨f', hf'_cont, hf'_fix, fun p => ?_, ?_⟩
  · rcases hf'_wing p with h | ⟨a, _, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, h1, h2⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp1D, rfl⟩ hpbB
    rcases hf'_wing p with heq | ⟨a, _, _, hpWa⟩
    · rw [heq] at hpbB
      have hpU : f p ∈ ⋃ a : Fin M_par, W_wing a := by
        by_contra hnu
        exact Set.disjoint_left.mp hf_no_out ⟨p, hp1D, rfl⟩ ⟨hpbB, hnu⟩
      rcases Set.mem_iUnion.mp hpU with ⟨a, hpa⟩
      exact hf'_clr a a.2 p hp1D (heq.symm ▸ hpa) (heq.symm ▸ hpbB)
    · exact hf'_clr a a.2 p hp1D hpWa hpbB

end OneDSardWallClear

#print axioms s32c_wing_collar_exists_single
#print axioms s32c_wing_collar_family_finite
#print axioms s32c_smooth_radial_pushout_torus
#print axioms s32c_distinct_x_shift_hits_off_vertSegs
#print axioms s32c_clear_KbB_on_compact_1D_single_wing
#print axioms s32c_clear_KbB_on_compact_1D_in_Wwing

end Poincare4DModern.Core

