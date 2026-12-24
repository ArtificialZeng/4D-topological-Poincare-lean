import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_CleanDpIsotopy5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_FingerIsotopy5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A7 Module 3g (Module 11): Globally Controlled Belt Duals via Disjoint Finger Moves

Constructs updated Step 2 data `A₁ : BKKPR20Step2Data5D hU Wctrl orient` (with `A₁.belt = A₀.belt`,
`A₁.att` obtained by a globally controlled smooth ambient diffeotopy) together with a locally
finite family of framed immersed geometric duals `S_dual : A₁.ι → AnnularCInfFramedSphere M_mid ∅`
for ALL belt 2-spheres `A₁.belt`, avoiding ALL `A₁.att` and all other `A₁.belt`, with bijective
framed derivatives everywhere and uniform `midBase_A7`-diameter bound.

Architecture:
1. `manifoldTransverseSign4D_stripF_const_sign_A7`: constant `±1` orientation-sign transport from
   the collar strip chart `CS.Φ_col m ∘ parabSheetF` to `annularSphereLocalCoreMap4D (F (CS.pairX m))`.
2. Open-subset helpers `isOpen_sphereLocalParamBall_A7` and `isOpen_stripF_openRect_A7`, plus
   paired-cancellation sum lemma `finset_sum_zero_pairs_A7`.
3. `exists_belt_duals_by_finger_moves_A7`:
   - rescale `A₀ := A.rescaleToTubes_A7`;
   - build parallel pushoffs `T'` of `A₀.att` inside the half-radius tubes via
     `exists_annular_pushoff_persistence_lf_A7`;
   - build globally separated `DualCollarSystem_A7` via `exists_dual_collar_system_with_avoid_A7`;
   - build `InductiveWhitneyFamily_A7` via `exists_inductive_whitney_family_A7` using
     `exists_controlled_loop_filling_compl_belt_const_5d`;
   - clean all triple points `dp(W m) ∩ A₀.att` via `exists_clean_isotopy_off_whitney_dp_A7` → `A_cl`;
   - choose pairwise-disjoint guiding arcs on every `W m` via
     `exists_disjoint_guiding_slopes_in_parabLens_A7` and separate all arcs globally via
     `step3_exists_compact_disjoint_neighborhoods`;
   - execute Fig. 15.9 finger-move isotopies `F_q` via
     `exists_fig15_9_isotopy_on_whitney_with_slope_extra_4d_A7`, paste them globally via
     `exists_paste_disjoint_isotopies_A7` → `F_T` → `A₁`, verifying exact Kronecker preservation
     and complete disjointness of `A₁.att` from every `IWF.W m` and `T'`;
   - build belt duals `S_dual` via `exists_dual_spheres_from_clean_whitney_discs_A7`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace unitInterval BigOperators
open Set Metric Filter Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop

namespace Poincare4DModern.Outer

/-! ## Part 1 — Local Sign Transport, Open Param Sets, & Paired-Sum Cancellation -/

section BeltDualsHelpers

private lemma manifoldTransverseSign4D_congr_left_A7
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {α₁ α₂ β : Euc 2 → M} {x y : Euc 2}
    (h : α₁ =ᶠ[𝓝 x] α₂) :
    manifoldTransverseSign4D orient α₁ β x y = manifoldTransverseSign4D orient α₂ β x y := by
  have hx : α₁ x = α₂ x := h.self_of_nhds
  unfold manifoldTransverseSign4D
  rw [hx]
  unfold transverseSign transverseDiffMap
  dsimp only
  have hcomp : (chartAt Euc4 (α₂ x) ∘ α₁) =ᶠ[𝓝 x] (chartAt Euc4 (α₂ x) ∘ α₂) :=
    h.fun_comp (chartAt Euc4 (α₂ x))
  rw [hcomp.fderiv_eq]

private lemma manifoldTransverseSign4D_congr_right_A7
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {α β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (h : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α β₁ x y = manifoldTransverseSign4D orient α β₂ x y := by
  unfold manifoldTransverseSign4D
  unfold transverseSign transverseDiffMap
  dsimp only
  have hcomp : (chartAt Euc4 (α x) ∘ β₁) =ᶠ[𝓝 y] (chartAt Euc4 (α x) ∘ β₂) :=
    h.fun_comp (chartAt Euc4 (α x))
  rw [hcomp.fderiv_eq]

private lemma stage3_flip_sign_A7 (b : Bool) (x : Euc 2) :
    (if 0 < LinearMap.det (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) x).toLinearMap
      then (1 : ℤ) else -1) = if b then -1 else 1 := by
  have hdet : LinearMap.det (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) x).toLinearMap =
      if b then -1 else 1 := by
    rw [(flipEuc2CLE b).hasFDerivAt.fderiv]
    let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    cases b <;> simp [B, flipEuc2CLE, flipEuc2, LinearMap.toMatrix_apply]
  rw [hdet]; cases b <;> norm_num

/-- Constant `±1` orientation-sign transport from the collar strip chart `CS.Φ_col m ∘ parabSheetF`
to the canonical stereographic core chart `annularSphereLocalCoreMap4D (F (CS.pairX m))`. -/
lemma manifoldTransverseSign4D_stripF_const_sign_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {ι κ : Type} {perm : ι ≃ κ}
    {F : ι → AnnularCInfFramedSphere M ∅} {G : κ → AnnularCInfFramedSphere M ∅}
    {Obs_avoid : Set M} {r : M → HalfLine} {C_sph : ℝ}
    (CS : DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph) (m : CS.χ) :
    ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ (β : Euc 2 → M) (q w : Euc 2),
        |q 0| < 1 + CS.ρ_c m / 4 → |q 1| < CS.ρ_c m / 4 →
        CS.Φ_col m (parabSheetF q) = β w →
        let x : SphereS2 :=
          ⟨sphereReflectTo (CS.p_F m) (sphereS2HemispherePlus (CS.φ_F m (flipEuc2 (CS.b_flip m) q))),
            sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
        manifoldTransverseSign4D orient (CS.Φ_col m ∘ parabSheetF) β q w =
          sgn * manifoldTransverseSign4D orient
            (annularSphereLocalCoreMap4D (F (CS.pairX m)) x) β (sphereLocalCoord4D x) w := by
  classical
  have hφF_bij : ∀ p, Function.Bijective (fderiv ℝ (CS.φ_F m) p) :=
    stage3_strip_base_diffeo_regular (CS.φ_F m) (CS.hφF_cd m) (CS.hφF_inv_cd m)
  obtain ⟨ε_φF, hε_φF, hφF_sgn⟩ := stage3_const_sign_of_regular_plane_map (CS.φ_F m) (CS.hφF_cd m) hφF_bij
  obtain ⟨ε_pF, hε_pF, hpF_sgn⟩ := annular_sphere_plus_constant_sign_A7 (CS.p_F m)
  let ε_fl : ℤ := if CS.b_flip m then -1 else 1
  have hε_fl : ε_fl = 1 ∨ ε_fl = -1 := by cases CS.b_flip m <;> simp [ε_fl]
  let sgn : ℤ := ε_fl * (ε_φF * ε_pF)
  have hsgn : sgn = 1 ∨ sgn = -1 := by
    rcases hε_fl with h1 | h1 <;> rcases hε_φF with h2 | h2 <;> rcases hε_pF with h3 | h3 <;>
      simp [sgn, h1, h2, h3]
  refine ⟨sgn, hsgn, fun β q w hq0 hq1 hEq => ?_⟩
  let cF0 : Euc 2 → M := fun t => (F (CS.pairX m)).extMap (sphereReflectTo (CS.p_F m) (sphereS2HemispherePlus t), 0)
  have hcF0_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ cF0 :=
    (F (CS.pairX m)).contMDiffOn_extMap.comp_contMDiff
      (((contDiff_sphereReflectTo (CS.p_F m)).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff
      (fun t => mem_annularSphereDomain_of_sphere
        ⟨_, sphereReflectTo_mem_sphere (CS.p_F m) (sphereS2HemispherePlus_mem_sphere t)⟩ 0)
  have hdiff_2d : ∀ {f : Euc 2 → M}, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f → ∀ u,
      DifferentiableAt ℝ (chartAt Euc4 (f u) ∘ f) u := fun {f} hf u =>
    (contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp u hf.contMDiffAt).differentiableAt (by simp)
  have hRect_open : IsOpen {p : Euc 2 | |p 0| < 1 + CS.ρ_c m / 4 ∧ |p 1| < CS.ρ_c m / 4} :=
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous) continuous_const)
  have hev : (CS.Φ_col m ∘ parabSheetF) =ᶠ[𝓝 q] ((cF0 ∘ CS.φ_F m) ∘ flipEuc2CLE (CS.b_flip m)) := by
    filter_upwards [hRect_open.mem_nhds ⟨hq0, hq1⟩] with p hp
    have hp_eq : p = WithLp.toLp 2 ![p 0, p 1] := by ext k; fin_cases k <;> rfl
    change CS.Φ_col m (parabSheetF p) = cF0 (CS.φ_F m (flipEuc2CLE (CS.b_flip m) p))
    conv_lhs => rw [hp_eq]
    rw [CS.hΦ_F_eq m (p 0) (p 1) hp.1.le hp.2]
    have hfl : flipEuc2 (CS.b_flip m) (WithLp.toLp 2 ![p 0, p 1]) = flipEuc2CLE (CS.b_flip m) p := by
      cases CS.b_flip m <;> (ext k; fin_cases k <;> simp [flipEuc2, flipEuc2CLE])
    rw [hfl]
  rw [manifoldTransverseSign4D_congr_left_A7 orient hev]
  have hdet_flip : LinearMap.det (fderiv ℝ (flipEuc2CLE (CS.b_flip m) : Euc 2 → Euc 2) q).toLinearMap ≠ 0 := by
    rw [(flipEuc2CLE (CS.b_flip m)).hasFDerivAt.fderiv]
    exact det_ne_zero_of_bijective_euc2 (flipEuc2CLE (CS.b_flip m)).bijective
  rw [manifoldTransverseSign4D_comp_diffeo_left orient (hdiff_2d (hcF0_sm.comp (CS.hφF_cd m).contMDiff) _)
    (flipEuc2CLE (CS.b_flip m)).differentiableAt hdet_flip, stage3_flip_sign_A7]
  have hfl_q : flipEuc2CLE (CS.b_flip m) q = flipEuc2 (CS.b_flip m) q := by
    cases CS.b_flip m <;> (ext k; fin_cases k <;> simp [flipEuc2, flipEuc2CLE])
  rw [hfl_q]
  rw [manifoldTransverseSign4D_comp_diffeo_left orient (hdiff_2d hcF0_sm _)
    ((CS.hφF_cd m).differentiable (by simp) _) (det_ne_zero_of_bijective_euc2 (hφF_bij _)), hφF_sgn]
  have hx_eq : (F (CS.pairX m)).core
      ⟨sphereReflectTo (CS.p_F m) (sphereS2HemispherePlus (CS.φ_F m (flipEuc2 (CS.b_flip m) q))),
        sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ = β w := by
    have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
    have h1 := CS.hΦ_F_eq m (q 0) (q 1) hq0.le hq1
    rw [← hq_eq] at h1
    let xS : SphereS2 := ⟨sphereReflectTo (CS.p_F m) (sphereS2HemispherePlus (CS.φ_F m (flipEuc2 (CS.b_flip m) q))),
      sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩
    have h2 : (F (CS.pairX m)).extMap (xS.1, 0) = (F (CS.pairX m)).core xS := by
      change (F (CS.pairX m)).extMap (xS.1, 0) = (F (CS.pairX m)).framing (xS, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact (F (CS.pairX m)).extMap_eq xS ⟨0, mem_closedBall_self zero_le_one⟩
    exact h2.symm.trans (h1.symm.trans hEq)
  have h3 := hpF_sgn orient (F (CS.pairX m)) β (CS.φ_F m (flipEuc2 (CS.b_flip m) q)) w hx_eq
  change ε_fl * (ε_φF * manifoldTransverseSign4D orient cF0 β (CS.φ_F m (flipEuc2 (CS.b_flip m) q)) w) = _
  rw [h3]
  dsimp only [sgn]; ring

/-- Open stereographic coordinate ball in `SphereS2` around `u₀` of radius `r`. -/
private def sphereLocalParamBall_A7 (u₀ : SphereS2) (r : ℝ) : Set SphereS2 :=
  {y : SphereS2 | ∃ u ∈ Metric.ball (sphereLocalCoord4D u₀) r, sphereLocalParam4D u₀ u = y.1}

private lemma self_mem_sphereLocalParamBall_A7 (u₀ : SphereS2) {r : ℝ} (hr : 0 < r) :
    u₀ ∈ sphereLocalParamBall_A7 u₀ r := by
  refine ⟨sphereLocalCoord4D u₀, Metric.mem_ball_self hr, ?_⟩
  unfold sphereLocalParam4D sphereLocalCoord4D
  by_cases h : 0 ≤ u₀.1 2
  · rw [ite_eq_left h, ite_eq_left h]
    exact sphereS2HemispherePlus_uPlus (by linarith)
  · rw [ite_eq_right h, ite_eq_right h]
    push Not at h
    exact sphereS2HemisphereMinusOriented_uMinus (by linarith)

private lemma isOpen_sphereLocalParamBall_A7 (u₀ : SphereS2) (r : ℝ) :
    IsOpen (sphereLocalParamBall_A7 u₀ r) := by
  by_cases h : 0 ≤ u₀.1 2
  · have heq : sphereLocalParamBall_A7 u₀ r =
        {y : SphereS2 | -1 < y.1 2} ∩ sphereUPlus ⁻¹' Metric.ball (sphereLocalCoord4D u₀) r := by
      ext y; constructor
      · rintro ⟨u, hu, huy⟩
        simp only [sphereLocalParam4D, ite_eq_left h] at huy
        have hden : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
        have hy2 : -1 < y.1 2 := by
          rw [← huy]
          simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [lt_div_iff₀ hden]; linarith
        have hu_eq : sphereUPlus y = u := by
          have hy_sub : y = ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩ :=
            Subtype.ext huy.symm
          rw [hy_sub]; exact sphereUPlus_sphereS2HemispherePlus u
        exact ⟨hy2, by simpa [hu_eq] using hu⟩
      · rintro ⟨hy2, hu⟩
        refine ⟨sphereUPlus y, hu, ?_⟩
        simp only [sphereLocalParam4D, ite_eq_left h]
        exact sphereS2HemispherePlus_uPlus hy2
    rw [heq]
    have hO1 : IsOpen {y : SphereS2 | -1 < y.1 2} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
    have hU_cont : ContinuousOn sphereUPlus {y : SphereS2 | -1 < y.1 2} := by
      have hcoord : ∀ k : Fin 3, Continuous (fun y : SphereS2 => y.1 k) := fun k =>
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
      have hden_ne : ∀ y ∈ {y : SphereS2 | -1 < y.1 2}, (1 + y.1 2 : ℝ) ≠ 0 := fun y hy => by
        change -1 < y.1 2 at hy; linarith
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact (hcoord 0).continuousOn.div (continuous_const.add (hcoord 2)).continuousOn hden_ne
      · exact (hcoord 1).continuousOn.div (continuous_const.add (hcoord 2)).continuousOn hden_ne
    exact hU_cont.isOpen_inter_preimage hO1 Metric.isOpen_ball
  · have heq : sphereLocalParamBall_A7 u₀ r =
        {y : SphereS2 | y.1 2 < 1} ∩ sphereUMinus ⁻¹' Metric.ball (sphereLocalCoord4D u₀) r := by
      ext y; constructor
      · rintro ⟨u, hu, huy⟩
        simp only [sphereLocalParam4D, ite_eq_right h] at huy
        have hden : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by positivity
        have hy2 : y.1 2 < 1 := by
          rw [← huy]
          simp only [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom,
            WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
          rw [div_lt_iff₀ hden]; linarith
        have hu_eq : sphereUMinus y = u := by
          have hy_sub : y = ⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinusOriented_mem_sphere u⟩ :=
            Subtype.ext huy.symm
          rw [hy_sub]; exact sphereUMinus_sphereS2HemisphereMinusOriented u
        exact ⟨hy2, by simpa [hu_eq] using hu⟩
      · rintro ⟨hy2, hu⟩
        refine ⟨sphereUMinus y, hu, ?_⟩
        simp only [sphereLocalParam4D, ite_eq_right h]
        exact sphereS2HemisphereMinusOriented_uMinus hy2
    rw [heq]
    have hO1 : IsOpen {y : SphereS2 | y.1 2 < 1} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
    have hU_cont : ContinuousOn sphereUMinus {y : SphereS2 | y.1 2 < 1} := by
      have hcoord : ∀ k : Fin 3, Continuous (fun y : SphereS2 => y.1 k) := fun k =>
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
      have hden_ne : ∀ y ∈ {y : SphereS2 | y.1 2 < 1}, (1 - y.1 2 : ℝ) ≠ 0 := fun y hy => by
        change y.1 2 < 1 at hy; linarith
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact (hcoord 0).continuousOn.div (continuous_const.sub (hcoord 2)).continuousOn hden_ne
      · exact ((hcoord 1).continuousOn.div (continuous_const.sub (hcoord 2)).continuousOn hden_ne).neg
    exact hU_cont.isOpen_inter_preimage hO1 Metric.isOpen_ball

/-- Strip parametrization `q ↦ sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (flipEuc2 b_flip q)))`
as a map `Euc 2 → SphereS2`. -/
private def stripFParam_A7 (p_F : SphereS2) (φ_F : Euc 2 ≃ₜ Euc 2) (b_flip : Bool) (q : Euc 2) : SphereS2 :=
  ⟨sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (flipEuc2 b_flip q))),
    sphereReflectTo_mem_sphere p_F (sphereS2HemispherePlus_mem_sphere _)⟩

private lemma stripFParam_inj_A7 (p_F : SphereS2) (φ_F : Euc 2 ≃ₜ Euc 2) (b_flip : Bool) :
    Function.Injective (stripFParam_A7 p_F φ_F b_flip) := by
  intro q₁ q₂ hEq
  have h1 : sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (flipEuc2 b_flip q₁))) =
      sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (flipEuc2 b_flip q₂))) :=
    congrArg Subtype.val hEq
  have h2 := congrArg (sphereReflectTo p_F) h1
  rw [sphereReflectTo_involutive, sphereReflectTo_involutive] at h2
  have h3 : (⟨sphereS2HemispherePlus (φ_F (flipEuc2 b_flip q₁)), sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2) =
      ⟨sphereS2HemispherePlus (φ_F (flipEuc2 b_flip q₂)), sphereS2HemispherePlus_mem_sphere _⟩ :=
    Subtype.ext h2
  have h4 := congrArg sphereUPlus h3
  rw [sphereUPlus_sphereS2HemispherePlus, sphereUPlus_sphereS2HemispherePlus] at h4
  have h5 := φ_F.injective h4
  have h6 := congrArg (flipEuc2 b_flip) h5
  rwa [flipEuc2_involutive, flipEuc2_involutive] at h6

private lemma isOpen_stripF_openRect_A7 (p_F : SphereS2) (φ_F : Euc 2 ≃ₜ Euc 2) (b_flip : Bool) (a₁ a₂ : ℝ) :
    IsOpen (stripFParam_A7 p_F φ_F b_flip '' {q : Euc 2 | |q 0| < a₁ ∧ |q 1| < a₂}) := by
  let R : Set (Euc 2) := {q : Euc 2 | |q 0| < a₁ ∧ |q 1| < a₂}
  have hR_open : IsOpen R :=
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous) continuous_const)
  let reflS2 : SphereS2 → SphereS2 := fun y => ⟨sphereReflectTo p_F y.1, sphereReflectTo_mem_sphere p_F y.2⟩
  have hrefl_cont : Continuous reflS2 :=
    ((contDiff_sphereReflectTo p_F).continuous.comp continuous_subtype_val).subtype_mk _
  let invMap : SphereS2 → Euc 2 := fun y => flipEuc2 b_flip (φ_F.symm (sphereUPlus (reflS2 y)))
  have heq : stripFParam_A7 p_F φ_F b_flip '' R =
      {y : SphereS2 | -1 < (reflS2 y).1 2} ∩ invMap ⁻¹' R := by
    ext y; constructor
    · rintro ⟨q, hqR, rfl⟩
      have href : reflS2 (stripFParam_A7 p_F φ_F b_flip q) =
          ⟨sphereS2HemispherePlus (φ_F (flipEuc2 b_flip q)), sphereS2HemispherePlus_mem_sphere _⟩ :=
        Subtype.ext (sphereReflectTo_involutive p_F _)
      have hden : 0 < 1 + (φ_F (flipEuc2 b_flip q)) 0 ^ 2 + (φ_F (flipEuc2 b_flip q)) 1 ^ 2 := by positivity
      have hy2 : -1 < (reflS2 (stripFParam_A7 p_F φ_F b_flip q)).1 2 := by
        rw [href]
        simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [lt_div_iff₀ hden]; linarith
      have hinv : invMap (stripFParam_A7 p_F φ_F b_flip q) = q := by
        dsimp only [invMap]
        rw [href, sphereUPlus_sphereS2HemispherePlus, φ_F.symm_apply_apply, flipEuc2_involutive]
      exact ⟨hy2, by simpa [hinv] using hqR⟩
    · rintro ⟨hy2, hqR⟩
      refine ⟨invMap y, hqR, ?_⟩
      apply Subtype.ext
      change sphereReflectTo p_F (sphereS2HemispherePlus (φ_F (flipEuc2 b_flip (invMap y)))) = y.1
      dsimp only [invMap]
      rw [flipEuc2_involutive, φ_F.apply_symm_apply, sphereS2HemispherePlus_uPlus hy2]
      exact sphereReflectTo_involutive p_F y.1
  rw [heq]
  have hO1 : IsOpen {y : SphereS2 | -1 < (reflS2 y).1 2} :=
    isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (continuous_subtype_val.comp hrefl_cont))
  have hU_cont : ContinuousOn (fun y : SphereS2 => sphereUPlus (reflS2 y)) {y : SphereS2 | -1 < (reflS2 y).1 2} := by
    have hcoord : ∀ k : Fin 3, Continuous (fun y : SphereS2 => (reflS2 y).1 k) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_subtype_val.comp hrefl_cont)
    have hden_ne : ∀ y ∈ {y : SphereS2 | -1 < (reflS2 y).1 2}, (1 + (reflS2 y).1 2 : ℝ) ≠ 0 := fun y hy => by
      change -1 < (reflS2 y).1 2 at hy; linarith
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]; intro i; fin_cases i
    · exact (hcoord 0).continuousOn.div (continuous_const.add (hcoord 2)).continuousOn hden_ne
    · exact (hcoord 1).continuousOn.div (continuous_const.add (hcoord 2)).continuousOn hden_ne
  have hinv_cont : ContinuousOn invMap {y : SphereS2 | -1 < (reflS2 y).1 2} :=
    (flipEuc2_contDiff b_flip).continuous.comp_continuousOn (φ_F.symm.continuous.comp_continuousOn hU_cont)
  exact hinv_cont.isOpen_inter_preimage hO1 hR_open

/-- Canceling pairwise-disjoint opposite-sign finger-move pairs in a finite intersection sum. -/
private lemma finset_sum_zero_pairs_A7
    {α β : Type*} {I_new I_old : Set α} (hnew : I_new.Finite) (hold : I_old.Finite)
    (f_new f_old : α → ℤ) {Q : Set β} (hQ : Q.Finite) (pos neg : β → α)
    (hsub : I_old ⊆ I_new)
    (hagree : ∀ a ∈ I_old, f_new a = f_old a)
    (hQ_in : ∀ q ∈ Q, pos q ∈ I_new ∧ neg q ∈ I_new ∧ pos q ∉ I_old ∧ neg q ∉ I_old ∧ pos q ≠ neg q)
    (hQ_pw : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ →
      pos q₁ ≠ pos q₂ ∧ pos q₁ ≠ neg q₂ ∧ neg q₁ ≠ pos q₂ ∧ neg q₁ ≠ neg q₂)
    (hcover : ∀ a ∈ I_new, a ∈ I_old ∨ ∃ q ∈ Q, a = pos q ∨ a = neg q)
    (hcancel : ∀ q ∈ Q, f_new (pos q) + f_new (neg q) = 0) :
    @Finset.sum _ _ _ (@Finset.univ _ hnew.fintype) (fun a : I_new => f_new a.1) =
    @Finset.sum _ _ _ (@Finset.univ _ hold.fintype) (fun a : I_old => f_old a.1) := by
  classical
  let sNew : Finset α := hnew.toFinset
  let sOld : Finset α := hold.toFinset
  let sQ : Finset β := hQ.toFinset
  have hL : @Finset.sum _ _ _ (@Finset.univ _ hnew.fintype) (fun a : I_new => f_new a.1) =
      ∑ a ∈ sNew, f_new a := by
    refine Finset.sum_bij (fun a _ => a.1) (fun a _ => hnew.mem_toFinset.mpr a.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, hnew.mem_toFinset.mp ha⟩, @Finset.mem_univ _ hnew.fintype _, rfl⟩)
      (fun _ _ => rfl)
  have hR : @Finset.sum _ _ _ (@Finset.univ _ hold.fintype) (fun a : I_old => f_old a.1) =
      ∑ a ∈ sOld, f_old a := by
    refine Finset.sum_bij (fun a _ => a.1) (fun a _ => hold.mem_toFinset.mpr a.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, hold.mem_toFinset.mp ha⟩, @Finset.mem_univ _ hold.fintype _, rfl⟩)
      (fun _ _ => rfl)
  rw [hL, hR]
  let pairSet : β → Finset α := fun q => {pos q, neg q}
  have hsNew_eq : sNew = sOld ∪ sQ.biUnion pairSet := by
    ext a
    simp only [sNew, sOld, sQ, pairSet, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton, Set.Finite.mem_toFinset]
    constructor
    · exact hcover a
    · rintro (ha | ⟨q, hq, rfl | rfl⟩)
      · exact hsub ha
      · exact (hQ_in q hq).1
      · exact (hQ_in q hq).2.1
  have hdisj_old : Disjoint sOld (sQ.biUnion pairSet) := by
    rw [Finset.disjoint_left]
    intro a ha ha2
    rw [Finset.mem_biUnion] at ha2
    rcases ha2 with ⟨q, hq, hap⟩
    have haOld : a ∈ I_old := hold.mem_toFinset.mp ha
    have hqQ : q ∈ Q := hQ.mem_toFinset.mp hq
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hap
    rcases hap with rfl | rfl
    · exact (hQ_in q hqQ).2.2.1 haOld
    · exact (hQ_in q hqQ).2.2.2.1 haOld
  have hdisj_pw : Set.PairwiseDisjoint (sQ : Set β) pairSet := by
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha₁ ha₂
    have hq₁Q : q₁ ∈ Q := hQ.mem_toFinset.mp hq₁
    have hq₂Q : q₂ ∈ Q := hQ.mem_toFinset.mp hq₂
    have hp := hQ_pw q₁ hq₁Q q₂ hq₂Q hne
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at ha₁ ha₂
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h
    · exact hp.1 h
    · exact hp.2.1 h
    · exact hp.2.2.1 h
    · exact hp.2.2.2 h
  rw [hsNew_eq, Finset.sum_union hdisj_old, Finset.sum_biUnion hdisj_pw]
  have hzero : ∑ q ∈ sQ, ∑ a ∈ pairSet q, f_new a = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqQ : q ∈ Q := hQ.mem_toFinset.mp hq
    dsimp only [pairSet]
    rw [Finset.sum_pair (hQ_in q hqQ).2.2.2.2]
    exact hcancel q hqQ
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun a ha => hagree a (hold.mem_toFinset.mp ha)

end BeltDualsHelpers

/-! ## Part 2 — Main Theorem: Belt Duals via Disjoint Finger Moves -/

section BeltDualsMain

set_option maxHeartbeats 2400000 in
/-- **W2-A7 Module 11 (`exists_belt_duals_by_finger_moves_A7`)**:
Given Step 2 data `A : BKKPR20Step2Data5D hU Wctrl orient` on `M_mid`, executes a globally
controlled smooth ambient diffeotopy moving `A.att` off the clean Whitney discs for the belt
spheres, producing updated Step 2 data `A₁` together with locally finite framed immersed
geometric duals `S_dual` for EVERY belt 2-sphere `A₁.belt i` avoiding ALL `A₁.att` and all other
`A₁.belt`, with bijective framed derivative everywhere and uniform `midBase_A7`-control! -/
theorem exists_belt_duals_by_finger_moves_A7
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ_in}
    (hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
        δ_in (Wctrl.r (cappedBottom U (L₀ (t, x)))))
    {M_mid : Type} [MetricSpace M_mid] [SecondCountableTopology M_mid] [LocallyCompactSpace M_mid]
    [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    {orient : SmoothOrientation4D M_mid}
    (A : BKKPR20Step2Data5D hU Wctrl orient) :
    ∃ (A₁ : BKKPR20Step2Data5D hU Wctrl orient)
      (S_dual : A₁.ι → AnnularCInfFramedSphere M_mid ∅)
      (s_S pole_S : A₁.ι → SphereS2) (C_belt_dual : ℝ),
      0 ≤ C_belt_dual ∧
      (∀ i, (A₁.belt i).core (s_S i) = (S_dual i).core (pole_S i)) ∧
      (∀ i, (A₁.belt i).core (s_S i) ∉
        (⋃ i' ∈ ({i' : A₁.ι | i' ≠ i} : Set A₁.ι), Set.range (A₁.belt i').core) ∪
        (⋃ j : A₁.κ, Set.range (A₁.att j).core)) ∧
      (∀ i (u : SphereS2),
        (S_dual i).core u ∈ (⋃ i', Set.range (A₁.belt i').core) ∪ (⋃ j, Set.range (A₁.att j).core) →
          u = pole_S i) ∧
      (∀ i, IsManifoldTransverseAt 4
        (fun u : Euc 2 => (A₁.belt i).extMap (sphereReflectTo (s_S i) (sphereS2HemispherePlus u), 0))
        (fun v : Euc 2 => (S_dual i).extMap (sphereReflectTo (pole_S i) (sphereS2HemispherePlus v), 0)) 0 0) ∧
      LocallyFinite (fun i => Set.range (S_dual i).framing) ∧
      (∀ i (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((S_dual i).framing (w, v)) ∘ annularSphereLocalFramedMap4D (S_dual i) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ i, ∀ z ∈ Set.range (S_dual i).framing,
        dist (A₁.midBase_A7 z) (A₁.midBase_A7 ((A₁.belt i).core (s_S i))) ≤ C_belt_dual) := by
  classical
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- =========================================================================
  -- Step (a): Rescale tubes to `A₀ := A.rescaleToTubes_A7`
  -- =========================================================================
  let A₀ := A.rescaleToTubes_A7
  let r : M_mid → HalfLine := A₀.midBase_A7
  have hr_prop : IsProperMap r := A₀.proper_midBase_A7
  have hr_cont : Continuous r := A₀.continuous_midBase_A7
  let C_sph : ℝ := 4 * (A₀.ctrl.K : ℝ)
  have hCsph_nn : 0 ≤ C_sph := by dsimp only [C_sph]; positivity
  have hbelt_frame_inj : ∀ i, Function.Injective (A₀.belt i).framing := A.rescaleToTubes_A7_belt_framing_inj
  have hatt_frame_inj : ∀ j, Function.Injective (A₀.att j).framing := A.rescaleToTubes_A7_att_framing_inj
  have hbelt_frame_disj : Pairwise (Disjoint on fun i => Set.range (A₀.belt i).framing) :=
    A.rescaleToTubes_A7_belt_framing_disj
  have hatt_frame_disj : Pairwise (Disjoint on fun j => Set.range (A₀.att j).framing) :=
    A.rescaleToTubes_A7_att_framing_disj
  have hbelt_frame_lf : LocallyFinite (fun i => Set.range (A₀.belt i).framing) :=
    (locallyFinite_sum.mp A.rescaleToTubes_A7_sph_framing_lf).1
  have hatt_frame_lf : LocallyFinite (fun j => Set.range (A₀.att j).framing) :=
    (locallyFinite_sum.mp A.rescaleToTubes_A7_sph_framing_lf).2
  have hbelt_core_sub : ∀ i, Set.range (A₀.belt i).core ⊆ Set.range (A₀.belt i).framing := fun i => by
    rintro _ ⟨θ, rfl⟩; exact ⟨(θ, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hatt_core_sub : ∀ j, Set.range (A₀.att j).core ⊆ Set.range (A₀.att j).framing := fun j => by
    rintro _ ⟨θ, rfl⟩; exact ⟨(θ, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hbelt_disj : Pairwise (Disjoint on fun i => Set.range (A₀.belt i).core) :=
    fun _ _ hne => (hbelt_frame_disj hne).mono (hbelt_core_sub _) (hbelt_core_sub _)
  have hatt_disj : Pairwise (Disjoint on fun j => Set.range (A₀.att j).core) :=
    fun _ _ hne => (hatt_frame_disj hne).mono (hatt_core_sub _) (hatt_core_sub _)
  have hbelt_lf : LocallyFinite (fun i => Set.range (A₀.belt i).core) :=
    hbelt_frame_lf.subset hbelt_core_sub
  have hatt_lf : LocallyFinite (fun j => Set.range (A₀.att j).core) :=
    hatt_frame_lf.subset hatt_core_sub
  have hbelt_diam : ∀ i u₁ u₂, dist (r ((A₀.belt i).core u₁)) (r ((A₀.belt i).core u₂)) ≤ C_sph := fun i u₁ u₂ => by
    have h1 := A.rescaleToTubes_A7_belt_half_midBase i u₁ ⟨0, mem_closedBall_self zero_le_one⟩ (by simp)
    have h2 := A.rescaleToTubes_A7_belt_half_midBase i u₂ ⟨0, mem_closedBall_self zero_le_one⟩ (by simp)
    rw [abs_le] at h1 h2
    dsimp only [r, A₀, C_sph]
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    change -(4 * (A.ctrl.K : ℝ)) ≤
      (A.midBase_A7 ((A.rescaleToTubes_A7.belt i).framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩))).1 -
      (A.midBase_A7 ((A.rescaleToTubes_A7.belt i).framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩))).1 ∧
      (A.midBase_A7 ((A.rescaleToTubes_A7.belt i).framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩))).1 -
      (A.midBase_A7 ((A.rescaleToTubes_A7.belt i).framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩))).1 ≤
      4 * (A.ctrl.K : ℝ)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- =========================================================================
  -- Step (b): Parallel pushoffs `T'` of `A₀.att` inside half-radius tubes
  -- =========================================================================
  have hpush_ex (j : A₀.κ) :=
    exists_annular_pushoff_persistence_lf_A7 orient (A₀.att j) (hatt_frame_inj j) (A₀.hatt_bij j)
      A₀.belt hbelt_lf (fun i => A₀.hfin i j)
      (fun i x y hEq => A₀.htrans i j (x, y) hEq)
  let v₀ (j : A₀.κ) : Euc 2 := Classical.choose (hpush_ex j)
  let r₀ (j : A₀.κ) : ℝ := Classical.choose (Classical.choose_spec (hpush_ex j))
  have hr₀ (j : A₀.κ) : 0 < r₀ j := Classical.choose (Classical.choose_spec (Classical.choose_spec (hpush_ex j)))
  have hb_half (j : A₀.κ) : ‖v₀ j‖ + r₀ j ≤ 1 / 2 :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpush_ex j))))
  have hpush_spec (j : A₀.κ) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpush_ex j))))
  let T' (j : A₀.κ) : AnnularCInfFramedSphere M_mid ∅ :=
    (A₀.att j).shiftFrame (v₀ j) (r₀ j) (hr₀ j) ((hb_half j).trans (by norm_num))
  have hT'_frame_sub_half : ∀ j (q : SphereS2 × ClosedD2),
      ∃ v : ClosedD2, ‖v.1‖ ≤ 1 / 2 ∧ (T' j).framing q = (A₀.att j).framing (q.1, v) := fun j ⟨θ, w⟩ => by
    have hv_le : ‖v₀ j + r₀ j • w.1‖ ≤ 1 / 2 := by
      have hw : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      calc ‖v₀ j + r₀ j • w.1‖ ≤ ‖v₀ j‖ + ‖r₀ j • w.1‖ := norm_add_le _ _
        _ = ‖v₀ j‖ + r₀ j * ‖w.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₀ j)]
        _ ≤ ‖v₀ j‖ + r₀ j * 1 := by nlinarith [hr₀ j, hw]
        _ ≤ 1 / 2 := by linarith [hb_half j]
    exact ⟨⟨v₀ j + r₀ j • w.1, mem_closedBall_zero_iff.mpr (hv_le.trans (by norm_num))⟩, hv_le, rfl⟩
  have hT'_frame_sub : ∀ j, Set.range (T' j).framing ⊆ Set.range (A₀.att j).framing := fun j => by
    rintro _ ⟨q, rfl⟩; obtain ⟨v, _, hv⟩ := hT'_frame_sub_half j q; exact ⟨(q.1, v), hv.symm⟩
  have hT'_core_sub : ∀ j, Set.range (T' j).core ⊆ Set.range (T' j).framing := fun j => by
    rintro _ ⟨θ, rfl⟩; exact ⟨(θ, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hT'_frame_inj : ∀ j, Function.Injective (T' j).framing := fun j => (hpush_spec j).2.1
  have hT'_inj : ∀ j, Function.Injective (T' j).core := fun j u₁ u₂ h =>
    congrArg Prod.fst (hT'_frame_inj j h)
  have hT'_bij : ∀ j (u : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((T' j).framing (u, v)) ∘ annularSphereLocalFramedMap4D (T' j) u)
        (euc2ProdToEuc4 (sphereLocalCoord4D u, v.1))) := fun j => (hpush_spec j).2.2.1
  have hT'_frame_lf : LocallyFinite (fun j => Set.range (T' j).framing) :=
    hatt_frame_lf.subset hT'_frame_sub
  have hT'_lf : LocallyFinite (fun j => Set.range (T' j).core) :=
    hT'_frame_lf.subset hT'_core_sub
  have hT'_disj : Pairwise (Disjoint on fun j => Set.range (T' j).core) := fun _ _ hne =>
    (hatt_frame_disj hne).mono ((hT'_core_sub _).trans (hT'_frame_sub _))
      ((hT'_core_sub _).trans (hT'_frame_sub _))
  have hT'_fin : ∀ i j, {p : SphereS2 × SphereS2 | (A₀.belt i).core p.1 = (T' j).core p.2}.Finite :=
    fun i j => ((hpush_spec j).2.2.2.2.2 i).choose
  have hT'_trans : ∀ i j (p : SphereS2 × SphereS2), (A₀.belt i).core p.1 = (T' j).core p.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₀.belt i) p.1) (annularSphereLocalCoreMap4D (T' j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0 :=
    fun i j p hEq => ((hpush_spec j).2.2.2.2.2 i).choose_spec.1 p.1 p.2 hEq
  have hT'_kronecker : ∀ i j,
      annularAlgInter orient (A₀.belt i) (T' j) (hT'_fin i j) = if A₀.perm i = j then 1 else 0 := fun i j => by
    rw [((hpush_spec j).2.2.2.2.2 i).choose_spec.2]
    exact A₀.hkronecker i j
  have hT'_frame_diam : ∀ j (q₁ q₂ : SphereS2 × ClosedD2),
      dist (r ((T' j).framing q₁)) (r ((T' j).framing q₂)) ≤ C_sph := fun j q₁ q₂ => by
    obtain ⟨v₁, hv₁, hq₁⟩ := hT'_frame_sub_half j q₁
    obtain ⟨v₂, hv₂, hq₂⟩ := hT'_frame_sub_half j q₂
    have h1 := A.rescaleToTubes_A7_att_half_midBase j q₁.1 v₁ hv₁
    have h2 := A.rescaleToTubes_A7_att_half_midBase j q₂.1 v₂ hv₂
    rw [abs_le] at h1 h2
    rw [hq₁, hq₂]
    dsimp only [r, A₀, C_sph]
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    change -(4 * (A.ctrl.K : ℝ)) ≤
      (A.midBase_A7 ((A.rescaleToTubes_A7.att j).framing (q₁.1, v₁))).1 -
      (A.midBase_A7 ((A.rescaleToTubes_A7.att j).framing (q₂.1, v₂))).1 ∧
      (A.midBase_A7 ((A.rescaleToTubes_A7.att j).framing (q₁.1, v₁))).1 -
      (A.midBase_A7 ((A.rescaleToTubes_A7.att j).framing (q₂.1, v₂))).1 ≤
      4 * (A.ctrl.K : ℝ)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hT'_diam : ∀ j v₁ v₂, dist (r ((T' j).core v₁)) (r ((T' j).core v₂)) ≤ C_sph := fun j v₁ v₂ =>
    hT'_frame_diam j (v₁, ⟨0, mem_closedBall_self zero_le_one⟩) (v₂, ⟨0, mem_closedBall_self zero_le_one⟩)
  let T0_all : Set M_mid := ⋃ j, Set.range (A₀.att j).core
  have hT0_cl : IsClosed T0_all := hatt_lf.isClosed_iUnion fun j => (isCompact_annular_core_A7 _).isClosed
  have hT'_disj_T0 : ∀ j, Disjoint (Set.range (T' j).core) T0_all := fun j => by
    rw [Set.disjoint_left]; rintro m hmT' hm0
    rcases mem_iUnion.mp hm0 with ⟨j', hj'⟩
    by_cases hjj : j = j'
    · subst hjj
      exact Set.disjoint_left.mp (hpush_spec j).2.2.2.1 (hT'_core_sub j hmT') hj'
    · exact Set.disjoint_left.mp (hatt_frame_disj hjj)
        (hT'_frame_sub j (hT'_core_sub j hmT')) (hatt_core_sub j' hj')
  have hbelt_T0_fin : ∀ i, {u : SphereS2 | (A₀.belt i).core u ∈ T0_all}.Finite := fun i => by
    have hK_cpt : IsCompact (Set.range (A₀.belt i).core) := isCompact_annular_core_A7 _
    choose U hU_nhd hU_fin using hatt_lf
    obtain ⟨s, hs_cov⟩ := hK_cpt.elim_nhds_subcover U (fun m _ => hU_nhd m)
    let J_hit : Set A₀.κ := ⋃ m ∈ s, {j : A₀.κ | (Set.range (A₀.att j).core ∩ U m).Nonempty}
    have hJ_fin : J_hit.Finite := s.finite_toSet.biUnion fun m _ => hU_fin m
    refine (hJ_fin.biUnion fun j _ => (A₀.hfin i j).image Prod.fst).subset ?_
    intro u hu
    rcases mem_iUnion.mp hu with ⟨j, v, hv⟩
    rcases mem_iUnion₂.mp (hs_cov.2 ⟨u, rfl⟩) with ⟨m, hm, hmu⟩
    exact mem_biUnion (mem_biUnion hm ⟨(A₀.belt i).core u, ⟨v, hv⟩, hmu⟩) ⟨(u, v), hv.symm, rfl⟩
  -- =========================================================================
  -- Step (c): Dual collar system `CS` on `(A₀.belt, T')` avoiding `T0_all`
  -- =========================================================================
  obtain ⟨CS, hF_G_avoid_int⟩ := exists_dual_collar_system_with_avoid_A7 orient A₀.perm A₀.belt T'
    A₀.hbelt_inj A₀.hbelt_bij hT'_inj hT'_bij hbelt_disj hT'_disj hbelt_lf hT'_lf
    hT'_fin hT'_trans hT'_kronecker hT0_cl hT'_disj_T0 hbelt_T0_fin hr_cont hCsph_nn hbelt_diam hT'_diam
  -- =========================================================================
  -- Step (d): Inductive Whitney family `IWF` via lower half-complement filling
  -- =========================================================================
  let C_fill : ℝ := 12 * (A₀.ctrl.K : ℝ) + 1
  have hCfill_nn : 0 ≤ C_fill := by dsimp only [C_fill]; positivity
  have hfill_complF : ∀ γ : C(BoundaryS1, M_mid), (∀ z : BoundaryS1, γ z ∉ ⋃ i, Set.range (A₀.belt i).core) →
      ∃ D : C(ClosedD2, M_mid),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z) ∧
        (∀ u : ClosedD2, D u ∉ ⋃ i, Set.range (A₀.belt i).core) ∧
        (∀ u : ClosedD2, ∃ z : BoundaryS1, dist (r (D u)) (r (γ z)) ≤ C_fill) := by
    intro γ hγ
    let R_re := reindexRegular23Cobordism5D A₀.R A₀.eι A₀.eκ
    have havoid : ∀ (z : BoundaryS1) (i : Σ n, Fin (A₀.c₂ n)) (θ : unitSphere 3),
        γ z ≠ R_re.loTube i (⟨0, by simp⟩, θ) := by
      intro z i θ hEq
      apply hγ z
      refine mem_iUnion.mpr ⟨A₀.eι i, θ, ?_⟩
      have h1 : A₀.R.loTube (A₀.eι i) (⟨0, by simp⟩, θ) = (A₀.belt (A₀.eι i)).core θ := by
        rw [A₀.hloTube_eq (A₀.eι i) ⟨0, by simp⟩ θ]
        change (A₀.belt (A₀.eι i)).framing (θ, _) = (A₀.belt (A₀.eι i)).framing (θ, _)
        congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _))
      exact h1.symm.trans hEq.symm
    obtain ⟨G_fill, hG_bdry, hG_avoid, hG_ctrl⟩ :=
      exists_controlled_loop_filling_compl_belt_const_5d Wctrl R_re A₀.ctrl hδ_small L₀ hL₀_track γ havoid
    refine ⟨G_fill, hG_bdry, fun u hu => ?_, fun u => ?_⟩
    · rcases mem_iUnion.mp hu with ⟨i, θ, hθ⟩
      have h1 : A₀.R.loTube i (⟨0, by simp⟩, θ) = (A₀.belt i).core θ := by
        rw [A₀.hloTube_eq i ⟨0, by simp⟩ θ]
        change (A₀.belt i).framing (θ, _) = (A₀.belt i).framing (θ, _)
        congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero _))
      have h2 : G_fill u = R_re.loTube (A₀.eι.symm i) (⟨0, by simp⟩, θ) := by
        change G_fill u = A₀.R.loTube (A₀.eι (A₀.eι.symm i)) (⟨0, by simp⟩, θ)
        rw [A₀.eι.apply_symm_apply, h1, hθ]
      exact hG_avoid u (A₀.eι.symm i) θ h2
    · obtain ⟨z, hz⟩ := hG_ctrl u
      exact ⟨z, by rw [Subtype.dist_eq, Real.dist_eq]; exact hz⟩
  obtain ⟨IWF⟩ := exists_inductive_whitney_family_A7 CS A₀.att hr_prop hCsph_nn
    hbelt_lf hT'_lf hatt_lf hT'_inj Subset.rfl hF_G_avoid_int hCfill_nn hfill_complF
  let C_W : ℝ := 8 * (8 * (2 * C_fill + (4 * C_sph + 3))) + 2 * C_sph + 1
  have hCW_nn : 0 ≤ C_W := by dsimp only [C_W]; positivity
  -- =========================================================================
  -- Step (e): Clean triple points `dp(W m) ∩ A₀.att` → `F_clean` and `A_cl`
  -- =========================================================================
  have hT'_disj_T0_union : Disjoint (⋃ j, Set.range (T' j).core) (⋃ j, Set.range (A₀.att j).core) := by
    rw [Set.disjoint_left]; rintro m hm1 hm2
    rcases mem_iUnion.mp hm1 with ⟨j, hj⟩
    exact Set.disjoint_left.mp (hT'_disj_T0 j) hj hm2
  obtain ⟨F_clean, hFc_sm, hFc_symm_sm, U_fix, hUfix_open, hFG_sub_Ufix, hUfix_fix,
      _, hFc_disp_symm, hAcl_int, hAcl_nodp, hAcl_trans, hAcl_fin, hAcl_cross, hT'_disj_Acl⟩ :=
    exists_clean_isotopy_off_whitney_dp_A7 CS A₀.att IWF hr_cont hbelt_lf hT'_lf hatt_lf
      A₀.hatt_inj hatt_disj (fun j u => A₀.hatt_bij j u ⟨0, mem_closedBall_self zero_le_one⟩)
      hT'_disj_T0_union
  have hFc_disp_A7 : ∀ (t : unitInterval) (m : M_mid),
      |(A₀.midBase_A7 (F_clean.symm.homeo t m)).1 - (A₀.midBase_A7 m).1| ≤ ((1 : ℕ) : ℝ) := fun t m => by
    simpa only [r, Subtype.dist_eq, Real.dist_eq, Nat.cast_one] using hFc_disp_symm t m
  have hAcl_hit_iff : ∀ i j (q : SphereS2 × SphereS2),
      ((A₀.belt i).core q.1 = ((A₀.att j).compDiffeo (F_clean.homeo 1) hFc_sm).core q.2) ↔
        ((A₀.belt i).core q.1 = (A₀.att j).core q.2) := fun i j q => by
    have hU : (A₀.belt i).core q.1 ∈ U_fix := hFG_sub_Ufix (Or.inl (mem_iUnion.mpr ⟨i, q.1, rfl⟩))
    constructor
    · intro hEq
      have h1 := congrArg (F_clean.homeo 1).symm hEq
      rw [(hUfix_fix 1 _ hU).2] at h1
      change (A₀.belt i).core q.1 = (F_clean.homeo 1).symm (F_clean.homeo 1 ((A₀.att j).core q.2)) at h1
      rwa [(F_clean.homeo 1).symm_apply_apply] at h1
    · intro hEq
      change (A₀.belt i).core q.1 = F_clean.homeo 1 ((A₀.att j).core q.2)
      rw [← hEq, (hUfix_fix 1 _ hU).1]
  have hAcl_sign_eq : ∀ i j (q : SphereS2 × SphereS2),
      (A₀.belt i).core q.1 = (A₀.att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₀.belt i) q.1)
        (annularSphereLocalCoreMap4D ((A₀.att j).compDiffeo (F_clean.homeo 1) hFc_sm) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₀.belt i) q.1)
        (annularSphereLocalCoreMap4D (A₀.att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) := fun i j q hEq => by
    apply manifoldTransverseSign4D_congr_right_A7 orient
    have hmem : annularSphereLocalCoreMap4D (A₀.att j) q.2 (sphereLocalCoord4D q.2) ∈ U_fix := by
      rw [annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord, ← hEq]
      exact hFG_sub_Ufix (Or.inl (mem_iUnion.mpr ⟨i, q.1, rfl⟩))
    have hcont : Continuous (annularSphereLocalCoreMap4D (A₀.att j) q.2) :=
      (contMDiff_annularSphereLocalCoreMap4D (A₀.att j) q.2).continuous
    filter_upwards [(hUfix_open.preimage hcont).mem_nhds hmem] with u hu
    change F_clean.homeo 1 (annularSphereLocalCoreMap4D (A₀.att j) q.2 u) =
      annularSphereLocalCoreMap4D (A₀.att j) q.2 u
    exact (hUfix_fix 1 _ hu).1
  have hAcl_hfin : ∀ i j, {q : SphereS2 × SphereS2 |
      (A₀.belt i).core q.1 = ((A₀.att j).compDiffeo (F_clean.homeo 1) hFc_sm).core q.2}.Finite := fun i j => by
    have heq : {q : SphereS2 × SphereS2 |
        (A₀.belt i).core q.1 = ((A₀.att j).compDiffeo (F_clean.homeo 1) hFc_sm).core q.2} =
        {q : SphereS2 × SphereS2 | (A₀.belt i).core q.1 = (A₀.att j).core q.2} := by
      ext q; exact hAcl_hit_iff i j q
    rw [heq]; exact A₀.hfin i j
  have hAcl_htrans : ∀ i j (q : SphereS2 × SphereS2),
      (A₀.belt i).core q.1 = ((A₀.att j).compDiffeo (F_clean.homeo 1) hFc_sm).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₀.belt i) q.1)
        (annularSphereLocalCoreMap4D ((A₀.att j).compDiffeo (F_clean.homeo 1) hFc_sm) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := fun i j q hEq => by
    have h0 := (hAcl_hit_iff i j q).mp hEq
    rw [hAcl_sign_eq i j q h0]
    exact A₀.htrans i j q h0
  have hAcl_hkronecker : ∀ i j,
      letI : DecidableEq A₀.κ := Classical.decEq A₀.κ
      annularAlgInter orient (A₀.belt i) ((A₀.att j).compDiffeo (F_clean.homeo 1) hFc_sm) (hAcl_hfin i j) =
        if A₀.perm i = j then 1 else 0 := fun i j => by
    rw [← A₀.hkronecker i j]
    unfold annularAlgInter
    exact Finset.sum_bij
      (fun p _ => ⟨p.1, (hAcl_hit_iff i j p.1).mp p.2⟩)
      (fun _ _ => @Finset.mem_univ _ (A₀.hfin i j).fintype _)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun b _ => ⟨⟨b.1, (hAcl_hit_iff i j b.1).mpr b.2⟩, @Finset.mem_univ _ (hAcl_hfin i j).fintype _,
        Subtype.ext rfl⟩)
      (fun p _ => hAcl_sign_eq i j p.1 ((hAcl_hit_iff i j p.1).mp p.2))
  let A_cl := A₀.applyControlledSmoothDiffeotopy_A7 F_clean hFc_sm hFc_symm_sm 1 hFc_disp_A7
    hAcl_hfin hAcl_htrans hAcl_hkronecker
  -- Basic properties of `A_cl.att`
  have hAcl_att_eq : ∀ j, A_cl.att j = (A₀.att j).compDiffeo (F_clean.homeo 1) hFc_sm :=
    fun j => A₀.applyControlledSmoothDiffeotopy_A7_att F_clean hFc_sm hFc_symm_sm 1 hFc_disp_A7
      hAcl_hfin hAcl_htrans hAcl_hkronecker j
  have hAcl_att_core_range : ∀ j, Set.range (A_cl.att j).core = F_clean.homeo 1 '' Set.range (A₀.att j).core :=
    fun j => by
      ext y; simp only [hAcl_att_eq j, Set.mem_range, Set.mem_image, exists_exists_eq_and]; rfl
  have hAcl_att_inj : ∀ j, Function.Injective (A_cl.att j).core := fun j u₁ u₂ h =>
    A₀.hatt_inj j ((F_clean.homeo 1).injective h)
  have hAcl_att_disj : Pairwise (Disjoint on fun j : A₀.κ => Set.range (A_cl.att j).core) := fun j₁ j₂ hne => by
    change Disjoint (Set.range (A_cl.att j₁).core) (Set.range (A_cl.att j₂).core)
    rw [hAcl_att_core_range j₁, hAcl_att_core_range j₂, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    exact Set.disjoint_left.mp (hatt_disj hne) hx ((F_clean.homeo 1).injective hEq ▸ hy)
  have hAcl_att_lf : LocallyFinite (fun j : A₀.κ => Set.range (A_cl.att j).core) := by
    intro y
    obtain ⟨V, hV_nhd, hV_fin⟩ := hatt_lf ((F_clean.homeo 1).symm y)
    refine ⟨(F_clean.homeo 1).symm ⁻¹' V, (F_clean.homeo 1).symm.continuous.continuousAt.preimage_mem_nhds hV_nhd, ?_⟩
    refine hV_fin.subset fun j ⟨z, hz1, hz2⟩ => ?_
    dsimp only at hz1
    rw [hAcl_att_core_range j] at hz1
    rcases hz1 with ⟨w, hw, rfl⟩
    refine ⟨w, hw, ?_⟩
    simpa only [Set.mem_preimage, Homeomorph.symm_apply_apply] using hz2
  -- =========================================================================
  -- Step (f): Enumerate all hits of `A_cl.att` with each `IWF.W m`, build
  -- disjoint guiding arcs, and separate them globally
  -- =========================================================================
  have hW_cpt : ∀ m : CS.χ, IsCompact ((IWF.W m).wCore '' parabLens2D) := fun m =>
    isCompact_parabLens2D.image_of_continuousOn
      ((IWF.W m).contMDiffOn_Ψ.continuousOn.comp
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun k => by
          fin_cases k
          · exact continuous_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          · exact continuous_const)).continuousOn
        fun p hp => Metric.self_subset_thickening (IWF.W m).hrW_pos parabLens4D
          ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩)
  have hW_core_lf : LocallyFinite (fun m => (IWF.W m).wCore '' parabLens2D) :=
    IWF.hW_lf.subset fun m _ hy => by
      rcases hy with ⟨p, hp, rfl⟩
      exact ⟨_, Metric.self_subset_thickening (IWF.W m).hrW_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, rfl⟩
  let FibSet (m : CS.χ) : Set (Euc 2 × A₀.κ × SphereS2) :=
    {t | t.1 ∈ parabLens2D ∧ (IWF.W m).wCore t.1 = (A_cl.att t.2.1).core t.2.2}
  have hFib_fin : ∀ m : CS.χ, (FibSet m).Finite := fun m => by
    choose U hU_nhd hU_fin using hAcl_att_lf
    obtain ⟨s, hs_cov⟩ := (hW_cpt m).elim_nhds_subcover U (fun y _ => hU_nhd y)
    let J_m : Set A₀.κ := ⋃ y ∈ s, {j : A₀.κ | (Set.range (A_cl.att j).core ∩ U y).Nonempty}
    have hJm_fin : J_m.Finite := s.finite_toSet.biUnion fun y _ => hU_fin y
    refine (hJm_fin.biUnion fun j _ =>
      (hAcl_fin m j).image (fun pu : Euc 2 × SphereS2 => (pu.1, j, pu.2))).subset ?_
    rintro ⟨p, j, u⟩ ⟨hpL, hEq⟩
    rcases mem_iUnion₂.mp (hs_cov.2 ⟨p, hpL, rfl⟩) with ⟨y, hy, hpy⟩
    exact mem_biUnion (mem_biUnion hy ⟨(IWF.W m).wCore p, ⟨u, hEq.symm⟩, hpy⟩)
      ⟨(p, u), ⟨hpL, hEq⟩, rfl⟩
  let eFib (m : CS.χ) : Fin (@Fintype.card _ (hFib_fin m).fintype) ≃ FibSet m :=
    (@Fintype.equivFin _ (hFib_fin m).fintype).symm
  let p_hit (m : CS.χ) (a : Fin (@Fintype.card _ (hFib_fin m).fintype)) : Euc 2 := (eFib m a).1.1
  let j_hit (m : CS.χ) (a : Fin (@Fintype.card _ (hFib_fin m).fintype)) : A₀.κ := (eFib m a).1.2.1
  let u_hit (m : CS.χ) (a : Fin (@Fintype.card _ (hFib_fin m).fintype)) : SphereS2 := (eFib m a).1.2.2
  have hphit_L : ∀ m a, p_hit m a ∈ parabLens2D := fun m a => (eFib m a).2.1
  have hphit_eq : ∀ m a, (IWF.W m).wCore (p_hit m a) = (A_cl.att (j_hit m a)).core (u_hit m a) :=
    fun m a => (eFib m a).2.2
  have hphit_int : ∀ m a, p_hit m a ∈ parabLensInt2D := fun m a =>
    hAcl_int m (j_hit m a) (p_hit m a) (u_hit m a) (hphit_L m a) (hphit_eq m a)
  have hphit_inj : ∀ m, Function.Injective (p_hit m) := fun m a₁ a₂ hEq => by
    have hcore : (A_cl.att (j_hit m a₁)).core (u_hit m a₁) = (A_cl.att (j_hit m a₂)).core (u_hit m a₂) := by
      rw [← hphit_eq m a₁, ← hphit_eq m a₂, hEq]
    have hj : j_hit m a₁ = j_hit m a₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hAcl_att_disj hne) ⟨u_hit m a₁, rfl⟩ ⟨u_hit m a₂, hcore.symm⟩
    have hu : u_hit m a₁ = u_hit m a₂ := by
      have hcore' : (A_cl.att (j_hit m a₁)).core (u_hit m a₁) = (A_cl.att (j_hit m a₁)).core (u_hit m a₂) := by
        simpa only [hj] using hcore
      exact hAcl_att_inj (j_hit m a₁) hcore'
    apply (eFib m).injective
    apply Subtype.ext
    exact Prod.ext hEq (Prod.ext hj hu)
  -- Finite bad point sets `Z m := Z_dp m ∪ Z_cross m ∪ Z_G m` in `parabLens2D`
  let Z_dp (m : CS.χ) : Set (Euc 2) :=
    Prod.fst '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
      (IWF.W m).wCore pq.1 = (IWF.W m).wCore pq.2}
  have hZdp_fin : ∀ m, (Z_dp m).Finite := fun m => (IWF.W m).core_finite_dp.image Prod.fst
  let Z_cross (m : CS.χ) : Set (Euc 2) :=
    {p : Euc 2 | p ∈ parabLens2D ∧ ∃ m' : CS.χ, m' ≠ m ∧ (IWF.W m).wCore p ∈ (IWF.W m').wCore '' parabLens2D}
  have hZcross_fin : ∀ m, (Z_cross m).Finite := fun m => by
    choose U hU_nhd hU_fin using hW_core_lf
    obtain ⟨s, hs_cov⟩ := (hW_cpt m).elim_nhds_subcover U (fun y _ => hU_nhd y)
    let M_hit : Set CS.χ := (⋃ y ∈ s, {m' : CS.χ | ((IWF.W m').wCore '' parabLens2D ∩ U y).Nonempty}) \ {m}
    have hM_fin : M_hit.Finite := (s.finite_toSet.biUnion fun y _ => hU_fin y).sdiff
    refine (hM_fin.biUnion fun m' hm' => (IWF.hW_cross_fin m m' (Ne.symm hm'.2)).image Prod.fst).subset ?_
    rintro p ⟨hpL, m', hne, q, hqL, hEq⟩
    rcases mem_iUnion₂.mp (hs_cov.2 ⟨p, hpL, rfl⟩) with ⟨y, hy, hpy⟩
    exact mem_biUnion ⟨mem_biUnion hy ⟨(IWF.W m).wCore p, ⟨q, hqL, hEq⟩, hpy⟩, hne⟩
      ⟨(p, q), ⟨hpL, hqL, hEq.symm⟩, rfl⟩
  let Z_G (m : CS.χ) : Set (Euc 2) :=
    {p : Euc 2 | p ∈ parabLens2D ∧ p 1 < 1 - p 0 ^ 2 ∧ (IWF.W m).wCore p ∈ ⋃ j', Set.range (T' j').core}
  have hZG_fin : ∀ m, (Z_G m).Finite := IWF.hW_G_below_fin
  let Z_bad (m : CS.χ) : Set (Euc 2) := Z_dp m ∪ Z_cross m ∪ Z_G m
  have hZbad_fin : ∀ m, (Z_bad m).Finite := fun m => ((hZdp_fin m).union (hZcross_fin m)).union (hZG_fin m)
  have hphit_not_Z : ∀ m a, p_hit m a ∉ Z_bad m := fun m a => by
    rintro ((hdp | hcr) | hG)
    · rcases hdp with ⟨⟨p₁, p₂⟩, ⟨_, hp₂, hne, hEq⟩, rfl⟩
      exact hAcl_nodp m (j_hit m a) (p_hit m a) (u_hit m a) (hphit_L m a) (hphit_eq m a) p₂ hp₂ hne.symm hEq.symm
    · rcases hcr with ⟨hpL, m', hne, q, hqL, hEq⟩
      exact hAcl_cross m m' (Ne.symm hne) (p_hit m a) hpL q hqL hEq.symm
        (mem_iUnion.mpr ⟨j_hit m a, u_hit m a, (hphit_eq m a).symm⟩)
    · exact Set.disjoint_left.mp hT'_disj_Acl hG.2.2
        (mem_iUnion.mpr ⟨j_hit m a, u_hit m a, (hphit_eq m a).symm⟩)
  -- Guiding slopes `c_hit m a` per `m : CS.χ`
  have hslope_ex (m : CS.χ) := exists_disjoint_guiding_slopes_in_parabLens_A7 (p_hit m)
    (hphit_int m) (hphit_inj m) (hZbad_fin m) (hphit_not_Z m)
  let c_hit (m : CS.χ) : Fin (@Fintype.card _ (hFib_fin m).fintype) → ℝ := Classical.choose (hslope_ex m)
  have hc_spec (m : CS.χ) := Classical.choose_spec (hslope_ex m)
  -- Index type of all finger-move hits `HitIdx := Σ m, Fin (card (FibSet m))`
  let HitIdx : Type := Σ m : CS.χ, Fin (@Fintype.card _ (hFib_fin m).fintype)
  let β_arc (q : HitIdx) (τ : ℝ) : Euc 2 :=
    parabGuidingArcDiffeo (p_hit q.1 q.2 0) (p_hit q.1 q.2 1) (c_hit q.1 q.2) (WithLp.toLp 2 ![(0 : ℝ), τ])
  let Arc (q : HitIdx) : Set M_mid := (IWF.W q.1).wCore '' (β_arc q '' Set.Icc (0 : ℝ) 1)
  have hβ_cont : ∀ q : HitIdx, Continuous (β_arc q) := fun q =>
    (parabGuidingArcDiffeo_contDiff _ _ _).continuous.comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k => by
        fin_cases k
        · exact continuous_const
        · exact continuous_id))
  have hArc_cpt : ∀ q : HitIdx, IsCompact (Arc q) := fun q => by
    have hcont : ContinuousOn (IWF.W q.1).wCore (β_arc q '' Set.Icc (0 : ℝ) 1) :=
      (IWF.W q.1).contMDiffOn_Ψ.continuousOn.comp
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun k => by
          fin_cases k
          · exact continuous_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          · exact continuous_const)).continuousOn
        (by
          rintro p ⟨τ, hτ, rfl⟩
          have hpL := (hc_spec q.1).2.1 q.2 τ hτ
          exact Metric.self_subset_thickening (IWF.W q.1).hrW_pos parabLens4D ⟨rfl, rfl, hpL.1, hpL.2.1, hpL.2.2⟩)
    exact (isCompact_Icc.image (hβ_cont q)).image_of_continuousOn hcont
  have hArc_ne : ∀ q : HitIdx, (Arc q).Nonempty := fun q =>
    ⟨(IWF.W q.1).wCore (β_arc q 0), β_arc q 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩
  have hArc_pw : Pairwise (Disjoint on Arc) := by
    intro q₁ q₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨p₁, ⟨τ₁, hτ₁, rfl⟩, rfl⟩ ⟨p₂, ⟨τ₂, hτ₂, rfl⟩, hEq⟩
    by_cases hm : q₁.1 = q₂.1
    · rcases q₁ with ⟨m, a₁⟩; rcases q₂ with ⟨m₂, a₂⟩
      dsimp only at hm; subst hm
      have ha_ne : a₁ ≠ a₂ := fun h => hne (by subst h; rfl)
      have hβ_ne : β_arc ⟨m, a₁⟩ τ₁ ≠ β_arc ⟨m, a₂⟩ τ₂ :=
        (hc_spec m).2.2.2.2 a₁ a₂ ha_ne τ₁ hτ₁ τ₂ hτ₂
      exact (hc_spec m).2.2.2.1 a₁ τ₁ hτ₁
        (Or.inl (Or.inl ⟨(β_arc ⟨m, a₁⟩ τ₁, β_arc ⟨m, a₂⟩ τ₂),
          ⟨(hc_spec m).2.1 a₁ τ₁ hτ₁, (hc_spec m).2.1 a₂ τ₂ hτ₂, hβ_ne, hEq.symm⟩, rfl⟩))
    · exact (hc_spec q₁.1).2.2.2.1 q₁.2 τ₁ hτ₁
        (Or.inl (Or.inr ⟨(hc_spec q₁.1).2.1 q₁.2 τ₁ hτ₁, q₂.1, Ne.symm hm,
          β_arc q₂ τ₂, (hc_spec q₂.1).2.1 q₂.2 τ₂ hτ₂, hEq⟩))
  have hArc_sub_W : ∀ q : HitIdx, Arc q ⊆ (IWF.W q.1).wCore '' parabLens2D := fun q => by
    rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨β_arc q τ, (hc_spec q.1).2.1 q.2 τ hτ, rfl⟩
  have hArc_lf : LocallyFinite Arc := by
    intro y
    obtain ⟨V, hV_nhd, hV_fin⟩ := hW_core_lf y
    refine ⟨V, hV_nhd, ?_⟩
    let S_m : Set CS.χ := {m : CS.χ | ((IWF.W m).wCore '' parabLens2D ∩ V).Nonempty}
    have hSm_fin : S_m.Finite := hV_fin
    have hfin_tot : (⋃ m ∈ S_m, (fun a => (⟨m, a⟩ : HitIdx)) '' (Set.univ : Set _)).Finite :=
      hSm_fin.biUnion fun m _ => Set.finite_univ.image _
    refine hfin_tot.subset fun q ⟨z, hzA, hzV⟩ => ?_
    exact mem_biUnion ⟨z, hArc_sub_W q hzA, hzV⟩ ⟨q.2, Set.mem_univ _, by cases q; rfl⟩
  -- Separate all guiding arcs `Arc q` into pairwise-disjoint LF open neighborhoods `U_q`!
  obtain ⟨U_q, hUq_open, hArc_sub_Uq, _, _, hUq_cl_pw, hUq_cl_lf⟩ :=
    step3_exists_compact_disjoint_neighborhoods Arc (fun _ => Set.univ) hArc_cpt hArc_ne hArc_pw hArc_lf
      (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
  -- =========================================================================
  -- Step (g): Per-hit Fig. 15.9 finger-move isotopy `F_q` & global pasting `F_T`
  -- =========================================================================
  let T'_all : Set M_mid := ⋃ j, Set.range (T' j).core
  have hT'all_cl : IsClosed T'_all := hT'_lf.isClosed_iUnion fun j => (isCompact_annular_core_A7 _).isClosed
  let Belt_all : Set M_mid := ⋃ i, Set.range (A₀.belt i).core
  let Acl_all : Set M_mid := ⋃ j, Set.range (A_cl.att j).core
  have hBelt_all_cl : IsClosed Belt_all := hbelt_lf.isClosed_iUnion fun i => (isCompact_annular_core_A7 _).isClosed
  have hAcl_all_cl : IsClosed Acl_all := hAcl_att_lf.isClosed_iUnion fun j => (isCompact_annular_core_A7 _).isClosed
  let OrigHits : Set M_mid := Belt_all ∩ Acl_all
  have hOrigHits_cl : IsClosed OrigHits := hBelt_all_cl.inter hAcl_all_cl
  let R_open (m : CS.χ) : Set (Euc 2) :=
    {p : Euc 2 | |p 0| < 1 + (IWF.W m).r_top / 8 ∧ |p 1| < (IWF.W m).r_top / 8}
  let S_belt_rest (m : CS.χ) : Set M_mid :=
    (A₀.belt (CS.pairX m)).core '' (stripFParam_A7 (CS.p_F m) (CS.φ_F m) (CS.b_flip m) '' R_open m)ᶜ
  have hSbelt_rest_cl : ∀ m, IsClosed (S_belt_rest m) := fun m => by
    have hO := isOpen_stripF_openRect_A7 (CS.p_F m) (CS.φ_F m) (CS.b_flip m)
      (1 + (IWF.W m).r_top / 8) ((IWF.W m).r_top / 8)
    exact (hO.isClosed_compl.isCompact.image (A₀.belt (CS.pairX m)).core.continuous).isClosed
  let K_avoid (q : HitIdx) : Set M_mid :=
    T'_all ∪
    (⋃ j' : {j' : A₀.κ // j' ≠ j_hit q.1 q.2}, Set.range (A_cl.att j'.1).core) ∪
    (⋃ i' : {i' : A₀.ι // i' ≠ CS.pairX q.1}, Set.range (A₀.belt i'.1).core) ∪
    (⋃ m' : {m' : CS.χ // m' ≠ q.1}, (IWF.W m'.1).wCore '' parabLens2D) ∪
    S_belt_rest q.1 ∪
    OrigHits
  have hKavoid_cl : ∀ q : HitIdx, IsClosed (K_avoid q) := fun q => by
    refine (((((hT'all_cl.union ?_).union ?_).union ?_).union (hSbelt_rest_cl q.1)).union hOrigHits_cl)
    · exact (hAcl_att_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun _ => (isCompact_annular_core_A7 _).isClosed
    · exact (hbelt_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun _ => (isCompact_annular_core_A7 _).isClosed
    · exact (hW_core_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun m' => (hW_cpt m'.1).isClosed
  let extraAvoid (q : HitIdx) (r_u : ℝ) : Set M_mid :=
    (A_cl.att (j_hit q.1 q.2)).core '' (sphereLocalParamBall_A7 (u_hit q.1 q.2) r_u)ᶜ
  have hExtra_cl : ∀ q : HitIdx, ∀ r_u > 0, IsClosed (extraAvoid q r_u) := fun q r_u _ =>
    ((isOpen_sphereLocalParamBall_A7 (u_hit q.1 q.2) r_u).isClosed_compl.isCompact.image
      (A_cl.att (j_hit q.1 q.2)).core.continuous).isClosed
  have hβ_zero_F : ∀ q : HitIdx,
      (IWF.W q.1).wCore (β_arc q 0) =
        CS.Φ_col q.1 (parabSheetF (WithLp.toLp 2 ![p_hit q.1 q.2 0 + c_hit q.1 q.2, (0 : ℝ)])) := fun q => by
    have h0_eq : WithLp.toLp 2 ![(0 : ℝ), (β_arc q 0) 0, (β_arc q 0) 1, 0] =
        parabSheetF (WithLp.toLp 2 ![p_hit q.1 q.2 0 + c_hit q.1 q.2, (0 : ℝ)]) := by
      ext k; fin_cases k <;> simp [β_arc, parabGuidingArcDiffeo, parabSheetF]
    change (IWF.W q.1).Ψ_W _ = _
    rw [h0_eq]
    have hsc : |p_hit q.1 q.2 0 + c_hit q.1 q.2| < 1 := (hc_spec q.1).1 q.2
    have hmem : parabSheetF (WithLp.toLp 2 ![p_hit q.1 q.2 0 + c_hit q.1 q.2, (0 : ℝ)]) ∈
        Metric.thickening (IWF.W q.1).r_top parabLensBdry4D :=
      Metric.self_subset_thickening (IWF.W q.1).hrtop_pos parabLensBdry4D
        ⟨rfl, rfl, hsc.le, Or.inl (by simp [parabSheetF])⟩
    rw [(IWF.W q.1).eq_topTwist_near_bdry _ hmem, topTwistDiffeo_fixes_parabSheetF]
  have hβ_one_eq : ∀ q : HitIdx, β_arc q 1 = p_hit q.1 q.2 := fun q => by
    ext k; fin_cases k <;> simp [β_arc, parabGuidingArcDiffeo]
  have hrtop_lt_col : ∀ m : CS.χ, (IWF.W m).r_top / 8 < CS.ρ_c m / 4 := fun m => by
    have h1 := (IWF.W m).hrtop_le
    have h2 := (IWF.W m).hrW_lt
    have h3 := IWF.hρc'_le m
    have h4 := IWF.hρc'_pos m
    linarith
  -- Construct per-hit Fig. 15.9 finger-move isotopy `F_q`!
  have hfig_ex (q : HitIdx) :=
    exists_fig15_9_isotopy_on_whitney_with_slope_extra_4d_A7
      (WhitneyDiscCore_A7.ofFramed (IWF.W q.1))
      (IWF.hρc'_pos q.1) ((IWF.hρc'_le q.1).trans_lt (CS.hρc_lt q.1))
      ((CS.hΦ_inj q.1).mono (Metric.thickening_mono (IWF.hρc'_le q.1) parabLensBdry4D))
      orient
      (hphit_int q.1 q.2)
      (fun p hpL hne => hAcl_nodp q.1 (j_hit q.1 q.2) (p_hit q.1 q.2) (u_hit q.1 q.2)
        (hphit_L q.1 q.2) (hphit_eq q.1 q.2) p hpL hne)
      (contMDiff_annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2))
      (by
        change (IWF.W q.1).wCore (p_hit q.1 q.2) =
          annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2)
            (sphereLocalCoord4D (u_hit q.1 q.2))
        rw [annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord]
        exact hphit_eq q.1 q.2)
      (hAcl_trans q.1 (j_hit q.1 q.2) (p_hit q.1 q.2) (u_hit q.1 q.2) (hphit_L q.1 q.2) (hphit_eq q.1 q.2))
      (c_hit q.1 q.2) ((hc_spec q.1).1 q.2)
      ((hc_spec q.1).2.1 q.2) ((hc_spec q.1).2.2.1 q.2)
      (fun τ hτ p hpL hne hEq =>
        (hc_spec q.1).2.2.2.1 q.2 τ hτ
          (Or.inl (Or.inl ⟨(β_arc q τ, p), ⟨(hc_spec q.1).2.1 q.2 τ hτ, hpL, hne.symm, hEq.symm⟩, rfl⟩)))
      (hKavoid_cl q)
      (fun τ hτ hmem => by
        rcases hmem with (((((hT' | hOAtt) | hOBelt) | hOW) | hRest) | hOrig)
        · -- `z ∈ T'_all`: show `β_arc q τ 1 < 1 - (β_arc q τ 0) ^ 2` for all `τ ∈ [0, 1]`
          have hlt : (β_arc q τ) 1 < 1 - (β_arc q τ) 0 ^ 2 := by
            rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
            · have hsc := (hc_spec q.1).1 q.2
              have hsq : (p_hit q.1 q.2 0 + c_hit q.1 q.2) ^ 2 < 1 := by
                rw [← sq_abs]; nlinarith [abs_nonneg (p_hit q.1 q.2 0 + c_hit q.1 q.2)]
              simp only [β_arc, parabGuidingArcDiffeo, WithLp.ofLp_toLp,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              linarith
            · exact ((hc_spec q.1).2.2.1 q.2 τ ⟨hτ_pos, hτ.2⟩).2.2
          exact (hc_spec q.1).2.2.2.1 q.2 τ hτ
            (Or.inr ⟨(hc_spec q.1).2.1 q.2 τ hτ, hlt, hT'⟩)
        · -- `z ∈ OtherAtt q`
          rcases mem_iUnion.mp hOAtt with ⟨⟨j', hj'ne⟩, u', hu'⟩
          let hit : FibSet q.1 := ⟨(β_arc q τ, j', u'), ⟨(hc_spec q.1).2.1 q.2 τ hτ, hu'.symm⟩⟩
          let a' := (eFib q.1).symm hit
          have ha'_eq : eFib q.1 a' = hit := (eFib q.1).apply_symm_apply hit
          have hp_eq : p_hit q.1 a' = β_arc q τ := congrArg (fun x => x.1.1) ha'_eq
          have hj_eq : j_hit q.1 a' = j' := congrArg (fun x => x.1.2.1) ha'_eq
          have ha_ne : a' ≠ q.2 := fun h => hj'ne (by rw [← hj_eq, h])
          have h1 : β_arc q τ = β_arc ⟨q.1, a'⟩ 1 := by rw [hβ_one_eq, hp_eq]
          exact (hc_spec q.1).2.2.2.2 q.2 a' ha_ne.symm τ hτ 1 ⟨zero_le_one, le_rfl⟩ h1
        · -- `z ∈ OtherBelt q`
          rcases mem_iUnion.mp hOBelt with ⟨⟨i', hi'ne⟩, hi'⟩
          rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
          · have h0 := hβ_zero_F q
            have hsc := (hc_spec q.1).1 q.2
            have hF_in : CS.Φ_col q.1 (parabSheetF (WithLp.toLp 2 ![p_hit q.1 q.2 0 + c_hit q.1 q.2, (0 : ℝ)])) ∈
                Set.range (A₀.belt (CS.pairX q.1)).core :=
              CS.hΦ_F_in_F q.1 (p_hit q.1 q.2 0 + c_hit q.1 q.2) 0
                (by linarith [CS.hρc_pos q.1]) (by rw [abs_zero]; exact div_pos (CS.hρc_pos q.1) (by norm_num))
            change (IWF.W q.1).wCore (β_arc q 0) ∈ _ at hi'
            rw [h0] at hi'
            exact Set.disjoint_left.mp (hbelt_disj hi'ne) hi' hF_in
          · exact Set.disjoint_left.mp (IWF.hW_int_disj_F q.1 i')
              ⟨β_arc q τ, (hc_spec q.1).2.2.1 q.2 τ ⟨hτ_pos, hτ.2⟩, rfl⟩ hi'
        · -- `z ∈ OtherW q`
          rcases mem_iUnion.mp hOW with ⟨⟨m', hm'ne⟩, hm'⟩
          exact (hc_spec q.1).2.2.2.1 q.2 τ hτ
            (Or.inl (Or.inr ⟨(hc_spec q.1).2.1 q.2 τ hτ, m', hm'ne, hm'⟩))
        · -- `z ∈ S_belt_rest q.1`
          rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
          · rcases hRest with ⟨x, hxNot, hxEq⟩
            have h0 := hβ_zero_F q
            have hsc := (hc_spec q.1).1 q.2
            have h1 := CS.hΦ_F_eq q.1 (p_hit q.1 q.2 0 + c_hit q.1 q.2) 0
              (by linarith [CS.hρc_pos q.1]) (by rw [abs_zero]; exact div_pos (CS.hρc_pos q.1) (by norm_num))
            have hfl0 : flipEuc2 (CS.b_flip q.1) (WithLp.toLp 2 ![p_hit q.1 q.2 0 + c_hit q.1 q.2, (0 : ℝ)]) =
                WithLp.toLp 2 ![p_hit q.1 q.2 0 + c_hit q.1 q.2, (0 : ℝ)] := by
              cases CS.b_flip q.1 <;> (ext k; fin_cases k <;> simp [flipEuc2])
            let q0 : Euc 2 := WithLp.toLp 2 ![p_hit q.1 q.2 0 + c_hit q.1 q.2, (0 : ℝ)]
            have hcore : CS.Φ_col q.1 (parabSheetF q0) =
                (A₀.belt (CS.pairX q.1)).core (stripFParam_A7 (CS.p_F q.1) (CS.φ_F q.1) (CS.b_flip q.1) q0) := by
              rw [h1]
              change (A₀.belt (CS.pairX q.1)).extMap _ =
                (A₀.belt (CS.pairX q.1)).framing (stripFParam_A7 (CS.p_F q.1) (CS.φ_F q.1) (CS.b_flip q.1) q0,
                  ⟨0, mem_closedBall_self zero_le_one⟩)
              exact (A₀.belt (CS.pairX q.1)).extMap_eq
                (stripFParam_A7 (CS.p_F q.1) (CS.φ_F q.1) (CS.b_flip q.1) q0) ⟨0, mem_closedBall_self zero_le_one⟩
            change (A₀.belt (CS.pairX q.1)).core x = (IWF.W q.1).wCore (β_arc q 0) at hxEq
            rw [h0, hcore] at hxEq
            have hx_eq : x = stripFParam_A7 (CS.p_F q.1) (CS.φ_F q.1) (CS.b_flip q.1) q0 :=
              A₀.hbelt_inj (CS.pairX q.1) hxEq
            apply hxNot
            rw [hx_eq]
            refine ⟨q0, ⟨?_, ?_⟩, rfl⟩
            · simp only [q0, Matrix.cons_val_zero]; linarith [(IWF.W q.1).hrtop_pos]
            · change |(0 : ℝ)| < (IWF.W q.1).r_top / 8
              rw [abs_zero]
              exact div_pos (IWF.W q.1).hrtop_pos (by norm_num)
          · rcases hRest with ⟨x, _, hxEq⟩
            exact Set.disjoint_left.mp (IWF.hW_int_disj_F q.1 (CS.pairX q.1))
              ⟨β_arc q τ, (hc_spec q.1).2.2.1 q.2 τ ⟨hτ_pos, hτ.2⟩, rfl⟩ ⟨x, hxEq⟩
        · -- `z ∈ OrigHits`
          rcases hOrig with ⟨hB, hA⟩
          rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
          · rcases mem_iUnion.mp hA with ⟨j, u, hu⟩
            have hint := hAcl_int q.1 j (β_arc q 0) u ((hc_spec q.1).2.1 q.2 0 hτ) hu.symm
            have h01 : (β_arc q 0) 1 = (β_arc q 0) 0 ^ 2 - 1 := by
              simp [β_arc, parabGuidingArcDiffeo]
            linarith [hint.2.1]
          · rcases mem_iUnion.mp hB with ⟨i, hi⟩
            exact Set.disjoint_left.mp (IWF.hW_int_disj_F q.1 i)
              ⟨β_arc q τ, (hc_spec q.1).2.2.1 q.2 τ ⟨hτ_pos, hτ.2⟩, rfl⟩ hi)
      (fun τ hτ q' hq'0 hq'1 hEq => by
        have hq'0' : |q' 0| ≤ 1 + (IWF.W q.1).r_top / 8 := hq'0
        have hq'1' : |q' 1| ≤ (IWF.W q.1).r_top / 8 := hq'1
        have hEq' : (IWF.W q.1).wCore (β_arc q τ) = CS.Φ_col q.1 (parabSheetF q') := hEq
        have hF_in : CS.Φ_col q.1 (parabSheetF q') ∈ Set.range (A₀.belt (CS.pairX q.1)).core := by
          have hq'_eq : q' = WithLp.toLp 2 ![q' 0, q' 1] := by ext k; fin_cases k <;> rfl
          rw [hq'_eq]
          exact CS.hΦ_F_in_F q.1 (q' 0) (q' 1)
            (hq'0'.trans (by linarith [hrtop_lt_col q.1]))
            (hq'1'.trans_lt (hrtop_lt_col q.1))
        exact Set.disjoint_left.mp (IWF.hW_int_disj_F q.1 (CS.pairX q.1))
          ⟨β_arc q τ, (hc_spec q.1).2.2.1 q.2 τ hτ, rfl⟩ (hEq'.symm ▸ hF_in))
      (hUq_open q)
      (fun τ hτ => hArc_sub_Uq q ⟨β_arc q τ, ⟨τ, hτ, rfl⟩, rfl⟩)
      zero_lt_one
      (extraAvoid q) (hExtra_cl q)
      (fun r_u hru_pos τ hτ hmem => by
        rcases hmem with ⟨y, hyNot, hyEq⟩
        have hy_ne : y ≠ u_hit q.1 q.2 := fun h => hyNot (h ▸ self_mem_sphereLocalParamBall_A7 _ hru_pos)
        let hit : FibSet q.1 := ⟨(β_arc q τ, j_hit q.1 q.2, y), ⟨(hc_spec q.1).2.1 q.2 τ hτ, hyEq.symm⟩⟩
        let a' := (eFib q.1).symm hit
        have ha'_eq : eFib q.1 a' = hit := (eFib q.1).apply_symm_apply hit
        have hp_eq : p_hit q.1 a' = β_arc q τ := congrArg (fun x => x.1.1) ha'_eq
        have hu_eq : u_hit q.1 a' = y := congrArg (fun x => x.1.2.2) ha'_eq
        have ha_ne : a' ≠ q.2 := fun h => hy_ne (by rw [← hu_eq, h])
        have h1 : β_arc q τ = β_arc ⟨q.1, a'⟩ 1 := by rw [hβ_one_eq, hp_eq]
        exact (hc_spec q.1).2.2.2.2 q.2 a' ha_ne.symm τ hτ 1 ⟨zero_le_one, le_rfl⟩ h1)
  let r_u (q : HitIdx) : ℝ := Classical.choose (hfig_ex q)
  let F_q (q : HitIdx) : GlobalIsotopy M_mid := Classical.choose (Classical.choose_spec (hfig_ex q))
  let K_supp (q : HitIdx) : Set M_mid := Classical.choose (Classical.choose_spec (Classical.choose_spec (hfig_ex q)))
  let u_pos (q : HitIdx) : Euc 2 := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfig_ex q))))
  let u_neg (q : HitIdx) : Euc 2 := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfig_ex q)))))
  let q_pos (q : HitIdx) : Euc 2 := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfig_ex q))))))
  let q_neg (q : HitIdx) : Euc 2 := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfig_ex q)))))))
  have hfig (q : HitIdx) := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hfig_ex q)))))))
  have hru_pos (q : HitIdx) : 0 < r_u q := (hfig q).1
  have hFq_fix (q : HitIdx) : ∀ (t : unitInterval) (y : M_mid), y ∉ K_supp q →
      (F_q q).homeo t y = y ∧ ((F_q q).homeo t).symm y = y := (hfig q).2.2.1
  have hFq_sm (q : HitIdx) : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((F_q q).homeo 1) := (hfig q).2.2.2.1
  have hFq_symm_sm (q : HitIdx) : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((F_q q).homeo 1).symm := (hfig q).2.2.2.2.1
  have hK_cpt (q : HitIdx) : IsCompact (K_supp q) := (hfig q).2.2.2.2.2.1
  have hK_sub_U (q : HitIdx) : K_supp q ⊆ U_q q := (hfig q).2.2.2.2.2.2.1
  have hK_disj (q : HitIdx) : Disjoint (K_supp q) (K_avoid q) := (hfig q).2.2.2.2.2.2.2.1
  have hK_extra (q : HitIdx) : Disjoint (K_supp q) (extraAvoid q (r_u q)) := (hfig q).2.2.2.2.2.2.2.2.1
  have hK_sub_W (q : HitIdx) : K_supp q ⊆
      (IWF.W q.1).Ψ_W '' Metric.thickening (IWF.W q.1).r_W parabLens4D := (hfig q).2.2.2.2.2.2.2.2.2.1
  have hΨ_noW (q : HitIdx) : ∀ u ∈ Metric.closedBall (sphereLocalCoord4D (u_hit q.1 q.2)) (r_u q),
      ∀ p ∈ parabLens2D,
        (F_q q).homeo 1 (annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) u) ≠
          (IWF.W q.1).wCore p := (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqpos0 (q : HitIdx) : |(q_pos q) 0| < 1 := (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqneg0 (q : HitIdx) : |(q_neg q) 0| < 1 := (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqpos1 (q : HitIdx) : |(q_pos q) 1| < (IWF.W q.1).r_top / 16 :=
    (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqneg1 (q : HitIdx) : |(q_neg q) 1| < (IWF.W q.1).r_top / 16 :=
    (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqpos_ne (q : HitIdx) : q_pos q ≠ q_neg q :=
    (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΨ_pos (q : HitIdx) :
      (F_q q).homeo 1 (annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) (u_pos q)) =
        CS.Φ_col q.1 (parabSheetF (q_pos q)) :=
    (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hΨ_neg (q : HitIdx) :
      (F_q q).homeo 1 (annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) (u_neg q)) =
        CS.Φ_col q.1 (parabSheetF (q_neg q)) :=
    (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpos_K (q : HitIdx) :
      (F_q q).homeo 1 (annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) (u_pos q)) ∈
        K_supp q :=
    (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hneg_K (q : HitIdx) :
      (F_q q).homeo 1 (annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) (u_neg q)) ∈
        K_supp q :=
    (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsgn_pos_ne (q : HitIdx) :
      manifoldTransverseSign4D orient
        ((F_q q).homeo 1 ∘ annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2))
        (CS.Φ_col q.1 ∘ parabSheetF) (u_pos q) (q_pos q) ≠ 0 :=
    (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsgn_opp (q : HitIdx) :
      manifoldTransverseSign4D orient
        ((F_q q).homeo 1 ∘ annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2))
        (CS.Φ_col q.1 ∘ parabSheetF) (u_pos q) (q_pos q) =
      -manifoldTransverseSign4D orient
        ((F_q q).homeo 1 ∘ annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2))
        (CS.Φ_col q.1 ∘ parabSheetF) (u_neg q) (q_neg q) :=
    (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have huniq_F (q : HitIdx) :
      ∀ u ∈ Metric.closedBall (sphereLocalCoord4D (u_hit q.1 q.2)) (r_u q),
      ∀ q' : Euc 2, |q' 0| ≤ 1 + (IWF.W q.1).r_top / 8 → |q' 1| ≤ (IWF.W q.1).r_top / 8 →
        (F_q q).homeo 1 (annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) u) =
          CS.Φ_col q.1 (parabSheetF q') →
        (F_q q).homeo 1 (annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) u) ∈ K_supp q →
        (u = u_pos q ∧ q' = q_pos q) ∨ (u = u_neg q ∧ q' = q_neg q) :=
    (hfig q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- Paste ALL `F_q` into ONE global `F_T : GlobalIsotopy M_mid`!
  obtain ⟨F_T, hFT_U, hFT_symm_U, hFT_out, hFT_sm, hFT_symm_sm, hFT_disp⟩ :=
    exists_paste_disjoint_isotopies_A7 F_q K_supp U_q
      hK_sub_U hUq_open (fun q => (hK_cpt q).isClosed)
      (fun _ _ hne => (hUq_cl_pw hne).mono subset_closure subset_closure)
      (hUq_cl_lf.subset fun _ => subset_closure)
      (fun q t y hy => (hFq_fix q t y hy).1)
      hFq_sm hFq_symm_sm
  have hKsupp_diam : ∀ q : HitIdx, ∀ a ∈ K_supp q, ∀ b ∈ K_supp q, dist (r a) (r b) ≤ 2 * C_W := fun q a ha b hb => by
    have h1 := IWF.hW_diam q.1 a (hK_sub_W q ha)
    have h2 := IWF.hW_diam q.1 b (hK_sub_W q hb)
    have htri := dist_triangle (r a) (r ((A₀.belt (CS.pairX q.1)).core (CS.x q.1 true))) (r b)
    rw [dist_comm (r ((A₀.belt (CS.pairX q.1)).core (CS.x q.1 true)))] at htri
    linarith
  let L_T : ℕ := Nat.ceil (2 * C_W)
  have hFT_disp_fwd : ∀ (t : unitInterval) (y : M_mid), dist (r (F_T.homeo t y)) (r y) ≤ (L_T : ℝ) := fun t y =>
    (hFT_disp r (by linarith) hKsupp_diam t y).trans (Nat.le_ceil _)
  have hFT_disp_symm : ∀ (t : unitInterval) (y : M_mid),
      |(A_cl.midBase_A7 (F_T.symm.homeo t y)).1 - (A_cl.midBase_A7 y).1| ≤ (L_T : ℝ) := fun t y => by
    have h1 := hFT_disp_fwd t (F_T.symm.homeo t y)
    change dist (r ((F_T.homeo t) ((F_T.homeo t).symm y))) (r ((F_T.homeo t).symm y)) ≤ (L_T : ℝ) at h1
    rw [(F_T.homeo t).apply_symm_apply, dist_comm, Subtype.dist_eq, Real.dist_eq] at h1
    exact h1
  -- =========================================================================
  -- Step (h): Exact intersection analysis, signs, and Kronecker preservation for `A₁`
  -- =========================================================================
  let K_all : Set M_mid := ⋃ q : HitIdx, K_supp q
  have hKall_cl : IsClosed K_all :=
    (hUq_cl_lf.subset fun q => (hK_sub_U q).trans subset_closure).isClosed_iUnion
      fun q => (hK_cpt q).isClosed
  have hFT_mem_Kq : ∀ (q : HitIdx) (y : M_mid), F_T.homeo 1 y ∈ K_supp q ↔ y ∈ K_supp q := fun q y => by
    have hFq_mem : ∀ z, (F_q q).homeo 1 z ∈ K_supp q ↔ z ∈ K_supp q :=
      fun z => (F_q q).mem_support_iff (fun t w hw => (hFq_fix q t w hw).1) 1 z
    constructor
    · intro h1
      by_cases hyU : y ∈ U_q q
      · rw [hFT_U 1 q hyU] at h1; exact (hFq_mem y).mp h1
      · exfalso
        have hEq : (F_T.homeo 1).symm (F_T.homeo 1 y) = ((F_q q).homeo 1).symm (F_T.homeo 1 y) :=
          hFT_symm_U 1 q (hK_sub_U q h1)
        rw [(F_T.homeo 1).symm_apply_apply] at hEq
        have hyK : y ∈ K_supp q := by
          rw [hEq]
          exact (hFq_mem _).mp (by rwa [(F_q q).homeo 1 |>.apply_symm_apply])
        exact hyU (hK_sub_U q hyK)
    · intro hyK
      rw [hFT_U 1 q (hK_sub_U q hyK)]
      exact (hFq_mem y).mpr hyK
  -- Define the new pair of points `(x_pos q, y_pos q)` and `(x_neg q, y_neg q)` for each hit `q : HitIdx`
  let x_pos (q : HitIdx) : SphereS2 := stripFParam_A7 (CS.p_F q.1) (CS.φ_F q.1) (CS.b_flip q.1) (q_pos q)
  let x_neg (q : HitIdx) : SphereS2 := stripFParam_A7 (CS.p_F q.1) (CS.φ_F q.1) (CS.b_flip q.1) (q_neg q)
  let y_pos (q : HitIdx) : SphereS2 :=
    ⟨sphereLocalParam4D (u_hit q.1 q.2) (u_pos q), by
      unfold sphereLocalParam4D; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere _
      · exact sphereS2HemisphereMinusOriented_mem_sphere _⟩
  let y_neg (q : HitIdx) : SphereS2 :=
    ⟨sphereLocalParam4D (u_hit q.1 q.2) (u_neg q), by
      unfold sphereLocalParam4D; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere _
      · exact sphereS2HemisphereMinusOriented_mem_sphere _⟩
  let att1 (j : A₀.κ) : AnnularCInfFramedSphere M_mid ∅ := (A_cl.att j).compDiffeo (F_T.homeo 1) hFT_sm
  have hPhi_eq_belt : ∀ (m : CS.χ) (q' : Euc 2), |q' 0| ≤ 1 + (IWF.W m).r_top / 8 → |q' 1| ≤ (IWF.W m).r_top / 8 →
      CS.Φ_col m (parabSheetF q') =
        (A₀.belt (CS.pairX m)).core (stripFParam_A7 (CS.p_F m) (CS.φ_F m) (CS.b_flip m) q') := fun m q' hq0 hq1 => by
    have hq_eq : q' = WithLp.toLp 2 ![q' 0, q' 1] := by ext k; fin_cases k <;> rfl
    conv_lhs => rw [hq_eq]
    rw [CS.hΦ_F_eq m (q' 0) (q' 1) (hq0.trans (by linarith [hrtop_lt_col m])) (hq1.trans_lt (hrtop_lt_col m)), ← hq_eq]
    change (A₀.belt (CS.pairX m)).extMap _ =
      (A₀.belt (CS.pairX m)).framing (stripFParam_A7 (CS.p_F m) (CS.φ_F m) (CS.b_flip m) q',
        ⟨0, mem_closedBall_self zero_le_one⟩)
    exact (A₀.belt (CS.pairX m)).extMap_eq
      (stripFParam_A7 (CS.p_F m) (CS.φ_F m) (CS.b_flip m) q') ⟨0, mem_closedBall_self zero_le_one⟩
  have hFT_fS_eq_att1 : ∀ (q : HitIdx) (u : Euc 2),
      let y : SphereS2 := ⟨sphereLocalParam4D (u_hit q.1 q.2) u, by
        unfold sphereLocalParam4D; split_ifs
        · exact sphereS2HemispherePlus_mem_sphere _
        · exact sphereS2HemisphereMinusOriented_mem_sphere _⟩
      F_T.homeo 1 (annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) u) =
        (att1 (j_hit q.1 q.2)).core y := fun q u => by
    let y : SphereS2 := ⟨sphereLocalParam4D (u_hit q.1 q.2) u, by
      unfold sphereLocalParam4D; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere _
      · exact sphereS2HemisphereMinusOriented_mem_sphere _⟩
    change F_T.homeo 1 ((A_cl.att (j_hit q.1 q.2)).extMap (y.1, 0)) =
      F_T.homeo 1 ((A_cl.att (j_hit q.1 q.2)).framing (y, ⟨0, mem_closedBall_self zero_le_one⟩))
    congr 1
    exact (A_cl.att (j_hit q.1 q.2)).extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
  have hpos_hit : ∀ q : HitIdx, (A₀.belt (CS.pairX q.1)).core (x_pos q) = (att1 (j_hit q.1 q.2)).core (y_pos q) :=
    fun q => by
      have hU : annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) (u_pos q) ∈ U_q q := by
        have hK0 : annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) (u_pos q) ∈ K_supp q :=
          ((F_q q).mem_support_iff (fun t w hw => (hFq_fix q t w hw).1) 1 _).mp (hpos_K q)
        exact hK_sub_U q hK0
      rw [← hFT_fS_eq_att1 q (u_pos q), hFT_U 1 q hU, hΨ_pos q]
      exact (hPhi_eq_belt q.1 (q_pos q)
        ((hqpos0 q).le.trans (by linarith [(IWF.W q.1).hrtop_pos]))
        ((hqpos1 q).le.trans (by linarith [(IWF.W q.1).hrtop_pos]))).symm
  have hneg_hit : ∀ q : HitIdx, (A₀.belt (CS.pairX q.1)).core (x_neg q) = (att1 (j_hit q.1 q.2)).core (y_neg q) :=
    fun q => by
      have hU : annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) (u_neg q) ∈ U_q q := by
        have hK0 : annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) (u_neg q) ∈ K_supp q :=
          ((F_q q).mem_support_iff (fun t w hw => (hFq_fix q t w hw).1) 1 _).mp (hneg_K q)
        exact hK_sub_U q hK0
      rw [← hFT_fS_eq_att1 q (u_neg q), hFT_U 1 q hU, hΨ_neg q]
      exact (hPhi_eq_belt q.1 (q_neg q)
        ((hqneg0 q).le.trans (by linarith [(IWF.W q.1).hrtop_pos]))
        ((hqneg1 q).le.trans (by linarith [(IWF.W q.1).hrtop_pos]))).symm
  have hpos_in_K : ∀ q : HitIdx, (A₀.belt (CS.pairX q.1)).core (x_pos q) ∈ K_supp q := fun q => by
    rw [← hPhi_eq_belt q.1 (q_pos q)
      ((hqpos0 q).le.trans (by linarith [(IWF.W q.1).hrtop_pos]))
      ((hqpos1 q).le.trans (by linarith [(IWF.W q.1).hrtop_pos])), ← hΨ_pos q]
    exact hpos_K q
  have hneg_in_K : ∀ q : HitIdx, (A₀.belt (CS.pairX q.1)).core (x_neg q) ∈ K_supp q := fun q => by
    rw [← hPhi_eq_belt q.1 (q_neg q)
      ((hqneg0 q).le.trans (by linarith [(IWF.W q.1).hrtop_pos]))
      ((hqneg1 q).le.trans (by linarith [(IWF.W q.1).hrtop_pos])), ← hΨ_neg q]
    exact hneg_K q
  -- Exact set decomposition of `I_new i j`!
  let I_old (i : A₀.ι) (j : A₀.κ) : Set (SphereS2 × SphereS2) :=
    {p : SphereS2 × SphereS2 | (A₀.belt i).core p.1 = (A_cl.att j).core p.2}
  let I_new (i : A₀.ι) (j : A₀.κ) : Set (SphereS2 × SphereS2) :=
    {p : SphereS2 × SphereS2 | (A₀.belt i).core p.1 = (att1 j).core p.2}
  let Q_ij (i : A₀.ι) (j : A₀.κ) : Set HitIdx := {q : HitIdx | CS.pairX q.1 = i ∧ j_hit q.1 q.2 = j}
  have hQij_fin : ∀ i j, (Q_ij i j).Finite := fun i j => by
    have hfin_tot : (⋃ m ∈ {m : CS.χ | CS.pairX m = i},
        (fun a => (⟨m, a⟩ : HitIdx)) '' (Set.univ : Set _)).Finite :=
      (CS.hfinX i).biUnion fun m _ => Set.finite_univ.image _
    exact hfin_tot.subset fun q hq => mem_biUnion hq.1 ⟨q.2, Set.mem_univ _, by cases q; rfl⟩
  have hIold_sub : ∀ i j, I_old i j ⊆ I_new i j := fun i j p hp => by
    have hnotK : (A_cl.att j).core p.2 ∉ K_all := by
      intro hK
      rcases mem_iUnion.mp hK with ⟨q, hq⟩
      have hOrig : (A_cl.att j).core p.2 ∈ OrigHits :=
        ⟨mem_iUnion.mpr ⟨i, p.1, hp⟩, mem_iUnion.mpr ⟨j, p.2, rfl⟩⟩
      exact Set.disjoint_left.mp (hK_disj q) hq (Or.inr hOrig)
    change (A₀.belt i).core p.1 = F_T.homeo 1 ((A_cl.att j).core p.2)
    rw [(hFT_out 1 hnotK).1]; exact hp
  have hInew_cover : ∀ i j p, p ∈ I_new i j →
      p ∈ I_old i j ∨ ∃ q ∈ Q_ij i j, p = (x_pos q, y_pos q) ∨ p = (x_neg q, y_neg q) := by
    intro i j ⟨x, y⟩ hxy
    change (A₀.belt i).core x = F_T.homeo 1 ((A_cl.att j).core y) at hxy
    by_cases hK : (A₀.belt i).core x ∈ K_all
    · right
      rcases mem_iUnion.mp hK with ⟨q, hqK⟩
      have hi_eq : CS.pairX q.1 = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hK_disj q) hqK
          (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, Ne.symm hne⟩, x, rfl⟩)))))
      have hAcl_in_K : (A_cl.att j).core y ∈ K_supp q :=
        (hFT_mem_Kq q ((A_cl.att j).core y)).mp (hxy ▸ hqK)
      have hj_eq : j_hit q.1 q.2 = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hK_disj q) hAcl_in_K
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, Ne.symm hne⟩, y, rfl⟩))))))
      -- `y` lies in `sphereLocalParamBall_A7 (u_hit q.1 q.2) (r_u q)`!
      have hy_ball : y ∈ sphereLocalParamBall_A7 (u_hit q.1 q.2) (r_u q) := by
        by_contra hnot
        have hmem : (A_cl.att (j_hit q.1 q.2)).core y ∈ extraAvoid q (r_u q) := ⟨y, hnot, rfl⟩
        rw [hj_eq] at hmem
        exact Set.disjoint_left.mp (hK_extra q) hAcl_in_K hmem
      rcases hy_ball with ⟨u, hu_ball, hu_param⟩
      -- `x` lies in `stripFParam_A7 ... '' R_open q.1`!
      have hx_strip : x ∈ stripFParam_A7 (CS.p_F q.1) (CS.φ_F q.1) (CS.b_flip q.1) '' R_open q.1 := by
        by_contra hnot
        have hmem : (A₀.belt (CS.pairX q.1)).core x ∈ S_belt_rest q.1 := ⟨x, hnot, rfl⟩
        rw [hi_eq] at hmem
        exact Set.disjoint_left.mp (hK_disj q) hqK (Or.inl (Or.inr hmem))
      rcases hx_strip with ⟨q', ⟨hq'0, hq'1⟩, hx_eq⟩
      -- Match `Ψ_q (f_S u) = CS.Φ_col q.1 (parabSheetF q')` inside `K_supp q`!
      have hfS_eq : annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) u =
          (A_cl.att j).core y := by
        subst hj_eq
        change (A_cl.att (j_hit q.1 q.2)).extMap (sphereLocalParam4D (u_hit q.1 q.2) u, 0) = _
        rw [hu_param]
        exact (A_cl.att (j_hit q.1 q.2)).extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
      have hΨ_eq : (F_q q).homeo 1 (annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) u) =
          CS.Φ_col q.1 (parabSheetF q') := by
        have hU : annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) u ∈ U_q q := by
          rw [hfS_eq]; exact hK_sub_U q hAcl_in_K
        rw [← hFT_U 1 q hU, hfS_eq, ← hxy, ← hi_eq, ← hx_eq]
        exact (hPhi_eq_belt q.1 q' hq'0.le hq'1.le).symm
      have hΨ_in_K : (F_q q).homeo 1 (annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) u) ∈
          K_supp q := by
        rw [hΨ_eq, hPhi_eq_belt q.1 q' hq'0.le hq'1.le, hx_eq, hi_eq]; exact hqK
      have huniq := huniq_F q u (Metric.ball_subset_closedBall hu_ball) q' hq'0.le hq'1.le hΨ_eq hΨ_in_K
      refine ⟨q, ⟨hi_eq, hj_eq⟩, ?_⟩
      rcases huniq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact Prod.ext hx_eq.symm (Subtype.ext hu_param.symm)
      · right; exact Prod.ext hx_eq.symm (Subtype.ext hu_param.symm)
    · left
      have hAcl_notK : (A_cl.att j).core y ∉ K_all := by
        intro h1; rcases mem_iUnion.mp h1 with ⟨q, hq⟩
        exact hK (mem_iUnion.mpr ⟨q, hxy.symm ▸ (hFT_mem_Kq q _).mpr hq⟩)
      rw [(hFT_out 1 hAcl_notK).1] at hxy
      exact hxy
  -- Finiteness of `I_new i j`!
  have hA1_hfin : ∀ i j, (I_new i j).Finite := fun i j => by
    refine ((A_cl.hfin i j).union ((hQij_fin i j).biUnion fun q _ =>
      (Set.finite_singleton (x_pos q, y_pos q)).union (Set.finite_singleton (x_neg q, y_neg q)))).subset ?_
    intro p hp
    rcases hInew_cover i j p hp with hOld | ⟨q, hq, rfl | rfl⟩
    · exact Or.inl hOld
    · exact Or.inr (mem_biUnion hq (Or.inl rfl))
    · exact Or.inr (mem_biUnion hq (Or.inr rfl))
  -- Exact sign transport on `I_old` and on each finger-move pair `{(x_pos q, y_pos q), (x_neg q, y_neg q)}`!
  have hsign_old : ∀ i j (p : SphereS2 × SphereS2), p ∈ I_old i j →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₀.belt i) p.1) (annularSphereLocalCoreMap4D (att1 j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) =
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₀.belt i) p.1) (annularSphereLocalCoreMap4D (A_cl.att j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) := fun i j p hp => by
    apply manifoldTransverseSign4D_congr_right_A7 orient
    have hnotK : annularSphereLocalCoreMap4D (A_cl.att j) p.2 (sphereLocalCoord4D p.2) ∈ K_allᶜ := by
      rw [annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord]
      intro hK
      rcases mem_iUnion.mp hK with ⟨q, hq⟩
      exact Set.disjoint_left.mp (hK_disj q) hq
        (Or.inr ⟨mem_iUnion.mpr ⟨i, p.1, hp⟩, mem_iUnion.mpr ⟨j, p.2, rfl⟩⟩)
    have hcont : Continuous (annularSphereLocalCoreMap4D (A_cl.att j) p.2) :=
      (contMDiff_annularSphereLocalCoreMap4D (A_cl.att j) p.2).continuous
    filter_upwards [(hKall_cl.isOpen_compl.preimage hcont).mem_nhds hnotK] with u hu
    change F_T.homeo 1 (annularSphereLocalCoreMap4D (A_cl.att j) p.2 u) =
      annularSphereLocalCoreMap4D (A_cl.att j) p.2 u
    exact (hFT_out 1 hu).1
  have hsign_pair : ∀ q : HitIdx,
      let i := CS.pairX q.1
      let j := j_hit q.1 q.2
      let sPos := manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₀.belt i) (x_pos q)) (annularSphereLocalCoreMap4D (att1 j) (y_pos q))
        (sphereLocalCoord4D (x_pos q)) (sphereLocalCoord4D (y_pos q))
      let sNeg := manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₀.belt i) (x_neg q)) (annularSphereLocalCoreMap4D (att1 j) (y_neg q))
        (sphereLocalCoord4D (x_neg q)) (sphereLocalCoord4D (y_neg q))
      sPos ≠ 0 ∧ sNeg ≠ 0 ∧ sPos + sNeg = 0 := by
    intro q
    obtain ⟨sgn, hsgn, hstrip⟩ := manifoldTransverseSign4D_stripF_const_sign_A7 CS q.1
    let f_S := annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2)
    have hrel : ∀ (u_pt q_pt : Euc 2) (hq0 : |q_pt 0| < 1) (hq1 : |q_pt 1| < (IWF.W q.1).r_top / 16)
        (hEq : (F_q q).homeo 1 (f_S u_pt) = CS.Φ_col q.1 (parabSheetF q_pt))
        (hInK : (F_q q).homeo 1 (f_S u_pt) ∈ K_supp q),
        let x_pt : SphereS2 := stripFParam_A7 (CS.p_F q.1) (CS.φ_F q.1) (CS.b_flip q.1) q_pt
        let y_pt : SphereS2 := ⟨sphereLocalParam4D (u_hit q.1 q.2) u_pt, by
          unfold sphereLocalParam4D; split_ifs
          · exact sphereS2HemispherePlus_mem_sphere _
          · exact sphereS2HemisphereMinusOriented_mem_sphere _⟩
        manifoldTransverseSign4D orient ((F_q q).homeo 1 ∘ f_S) (CS.Φ_col q.1 ∘ parabSheetF) u_pt q_pt =
          sgn * manifoldTransverseSign4D orient
            (annularSphereLocalCoreMap4D (A₀.belt (CS.pairX q.1)) x_pt)
            (annularSphereLocalCoreMap4D (att1 (j_hit q.1 q.2)) y_pt)
            (sphereLocalCoord4D x_pt) (sphereLocalCoord4D y_pt) := by
      intro u_pt q_pt hq0 hq1 hEq hInK x_pt y_pt
      rw [← manifoldTransverseSign4D_swap orient hEq]
      have hfu_in_U : f_S u_pt ∈ U_q q :=
        hK_sub_U q (((F_q q).mem_support_iff (fun t w hw => (hFq_fix q t w hw).1) 1 _).mp hInK)
      have hcongr_R : ((F_q q).homeo 1 ∘ f_S) =ᶠ[𝓝 u_pt]
          annularSphereLocalCoreMap4D (att1 (j_hit q.1 q.2)) (u_hit q.1 q.2) := by
        have hcont : Continuous f_S := (contMDiff_annularSphereLocalCoreMap4D _ _).continuous
        filter_upwards [((hUq_open q).preimage hcont).mem_nhds hfu_in_U] with u hu
        change (F_q q).homeo 1 (f_S u) = F_T.homeo 1 (f_S u)
        exact (hFT_U 1 q hu).symm
      rw [manifoldTransverseSign4D_congr_right_A7 orient hcongr_R]
      rw [manifoldTransverseSign4D_annular_invariant_right orient (att1 (j_hit q.1 q.2))
        (y₀ := u_hit q.1 q.2) (y := y_pt) (u := u_pt) rfl]
      have hEq_strip : CS.Φ_col q.1 (parabSheetF q_pt) =
          annularSphereLocalCoreMap4D (att1 (j_hit q.1 q.2)) y_pt (sphereLocalCoord4D y_pt) := by
        rw [annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord, ← hFT_fS_eq_att1 q u_pt,
          hFT_U 1 q hfu_in_U]
        exact hEq.symm
      exact hstrip (annularSphereLocalCoreMap4D (att1 (j_hit q.1 q.2)) y_pt) q_pt (sphereLocalCoord4D y_pt)
        (by linarith [CS.hρc_pos q.1]) (hq1.trans (by linarith [hrtop_lt_col q.1, (IWF.W q.1).hrtop_pos]))
        hEq_strip
    have hRpos := hrel (u_pos q) (q_pos q) (hqpos0 q) (hqpos1 q) (hΨ_pos q) (hpos_K q)
    have hRneg := hrel (u_neg q) (q_neg q) (hqneg0 q) (hqneg1 q) (hΨ_neg q) (hneg_K q)
    have hne_pos := hsgn_pos_ne q
    have hopp := hsgn_opp q
    rw [hRpos] at hne_pos hopp
    rw [hRneg] at hopp
    rcases hsgn with rfl | rfl
    · refine ⟨by simpa using hne_pos, ?_, by linarith⟩
      intro h0; rw [h0, mul_zero, neg_zero, one_mul] at hopp; exact hne_pos (by simp [hopp])
    · refine ⟨by intro h0; rw [h0, mul_zero] at hne_pos; exact hne_pos rfl, ?_, by linarith⟩
      intro h0; rw [h0, mul_zero, neg_zero] at hopp; exact hne_pos hopp
  have hA1_htrans : ∀ i j (p : SphereS2 × SphereS2),
      (A₀.belt i).core p.1 = (att1 j).core p.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A₀.belt i) p.1) (annularSphereLocalCoreMap4D (att1 j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0 := fun i j p hp => by
    rcases hInew_cover i j p hp with hOld | ⟨q, ⟨rfl, rfl⟩, rfl | rfl⟩
    · rw [hsign_old i j p hOld]; exact A_cl.htrans i j p hOld
    · exact (hsign_pair q).1
    · exact (hsign_pair q).2.1
  have hA1_hkronecker : ∀ i j,
      letI : DecidableEq A₀.κ := Classical.decEq A₀.κ
      annularAlgInter orient (A₀.belt i) (att1 j) (hA1_hfin i j) =
        if A₀.perm i = j then 1 else 0 := fun i j => by
    change annularAlgInter orient (A_cl.belt i) (att1 j) (hA1_hfin i j) =
      if A_cl.perm i = j then 1 else 0
    rw [← A_cl.hkronecker i j]
    unfold annularAlgInter
    refine finset_sum_zero_pairs_A7 (hA1_hfin i j) (A_cl.hfin i j)
      (fun p => manifoldTransverseSign4D orient (annularLocalCoreMap4D (A₀.belt i) p.1)
        (annularLocalCoreMap4D (att1 j) p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2))
      (fun p => manifoldTransverseSign4D orient (annularLocalCoreMap4D (A₀.belt i) p.1)
        (annularLocalCoreMap4D (A_cl.att j) p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2))
      (hQij_fin i j) (fun q => (x_pos q, y_pos q)) (fun q => (x_neg q, y_neg q))
      (hIold_sub i j) (fun p hp => hsign_old i j p hp)
      (fun q ⟨rfl, rfl⟩ => by
        refine ⟨hpos_hit q, hneg_hit q, ?_, ?_, ?_⟩
        · intro hOld
          exact Set.disjoint_left.mp (hK_disj q) (hpos_in_K q)
            (Or.inr ⟨mem_iUnion.mpr ⟨CS.pairX q.1, x_pos q, rfl⟩,
              mem_iUnion.mpr ⟨j_hit q.1 q.2, y_pos q, hOld.symm⟩⟩)
        · intro hOld
          exact Set.disjoint_left.mp (hK_disj q) (hneg_in_K q)
            (Or.inr ⟨mem_iUnion.mpr ⟨CS.pairX q.1, x_neg q, rfl⟩,
              mem_iUnion.mpr ⟨j_hit q.1 q.2, y_neg q, hOld.symm⟩⟩)
        · intro hEq
          exact hqpos_ne q
            (stripFParam_inj_A7 (CS.p_F q.1) (CS.φ_F q.1) (CS.b_flip q.1) (congrArg Prod.fst hEq)))
      (fun q₁ ⟨h1i, _⟩ q₂ ⟨h2i, _⟩ hne => by
        have hKpw : Disjoint (K_supp q₁) (K_supp q₂) :=
          (hUq_cl_pw hne).mono ((hK_sub_U q₁).trans subset_closure)
            ((hK_sub_U q₂).trans subset_closure)
        have hdisj_pt : ∀ {a b : SphereS2},
            (A₀.belt (CS.pairX q₁.1)).core a ∈ K_supp q₁ →
            (A₀.belt (CS.pairX q₂.1)).core b ∈ K_supp q₂ → a ≠ b := fun {a b} ha hb hab => by
          subst hab; rw [h1i] at ha; rw [h2i] at hb
          exact Set.disjoint_left.mp hKpw ha hb
        exact ⟨fun h => hdisj_pt (hpos_in_K q₁) (hpos_in_K q₂) (congrArg Prod.fst h),
          fun h => hdisj_pt (hpos_in_K q₁) (hneg_in_K q₂) (congrArg Prod.fst h),
          fun h => hdisj_pt (hneg_in_K q₁) (hpos_in_K q₂) (congrArg Prod.fst h),
          fun h => hdisj_pt (hneg_in_K q₁) (hneg_in_K q₂) (congrArg Prod.fst h)⟩)
      (hInew_cover i j)
      (fun q ⟨rfl, rfl⟩ => (hsign_pair q).2.2)
  let A₁ := A_cl.applyControlledSmoothDiffeotopy_A7 F_T hFT_sm hFT_symm_sm L_T hFT_disp_symm
    hA1_hfin hA1_htrans hA1_hkronecker
  -- =========================================================================
  -- Step (i): Verify `A₁.att` avoids every `IWF.W m` and `T'`, and build belt duals!
  -- =========================================================================
  let A1_att_all : Set M_mid := ⋃ j, Set.range (A₁.att j).core
  have hA1_att_lf : LocallyFinite (fun j => Set.range (A₁.att j).core) := by
    intro y
    obtain ⟨V, hV_nhd, hV_fin⟩ := hAcl_att_lf ((F_T.homeo 1).symm y)
    refine ⟨(F_T.homeo 1).symm ⁻¹' V, (F_T.homeo 1).symm.continuous.continuousAt.preimage_mem_nhds hV_nhd, ?_⟩
    refine hV_fin.subset (fun j hj => ?_)
    rcases hj with ⟨z, ⟨u, hu⟩, hz2⟩
    refine ⟨(A_cl.att j).core u, ⟨u, rfl⟩, ?_⟩
    have hEq_att : (A₁.att j).core u = F_T.homeo 1 ((A_cl.att j).core u) := rfl
    rw [← hu, hEq_att] at hz2
    simpa only [Set.mem_preimage, Homeomorph.symm_apply_apply] using hz2
  have hA1_att_all_cl : IsClosed A1_att_all :=
    hA1_att_lf.isClosed_iUnion fun j => (isCompact_annular_core_A7 _).isClosed
  have hT'_disj_A1_att : ∀ j, Disjoint (Set.range (T' j).core) A1_att_all := fun j => by
    rw [Set.disjoint_left]
    rintro z hzT' hzA1
    rcases mem_iUnion.mp hzA1 with ⟨j', u, hu⟩
    have hz_notK : z ∉ K_all := by
      intro hK; rcases mem_iUnion.mp hK with ⟨q, hq⟩
      exact Set.disjoint_left.mp (hK_disj q) hq
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨j, hzT'⟩))))))
    have hu' : (A_cl.att j').core u = z := by
      have h1 := congrArg (F_T.homeo 1).symm hu
      change (F_T.homeo 1).symm (F_T.homeo 1 ((A_cl.att j').core u)) = (F_T.homeo 1).symm z at h1
      rw [(F_T.homeo 1).symm_apply_apply, (hFT_out 1 hz_notK).2] at h1
      exact h1
    exact Set.disjoint_left.mp hT'_disj_Acl (mem_iUnion.mpr ⟨j, hzT'⟩) (mem_iUnion.mpr ⟨j', u, hu'⟩)
  have hW_disj_A1_att : ∀ m : CS.χ, Disjoint ((IWF.W m).wCore '' parabLens2D) A1_att_all := fun m => by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpL, rfl⟩ hzA1
    rcases mem_iUnion.mp hzA1 with ⟨j, y, hy⟩
    change F_T.homeo 1 ((A_cl.att j).core y) = (IWF.W m).wCore p at hy
    by_cases hK : (A_cl.att j).core y ∈ K_all
    · rcases mem_iUnion.mp hK with ⟨q, hqK⟩
      have hW_in_K : (IWF.W m).wCore p ∈ K_supp q := hy ▸ (hFT_mem_Kq q _).mpr hqK
      have hm_eq : q.1 = m := by
        by_contra hne
        exact Set.disjoint_left.mp (hK_disj q) hW_in_K
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, Ne.symm hne⟩, p, hpL, rfl⟩))))
      have hj_eq : j_hit q.1 q.2 = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hK_disj q) hqK
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, Ne.symm hne⟩, y, rfl⟩))))))
      have hy_ball : y ∈ sphereLocalParamBall_A7 (u_hit q.1 q.2) (r_u q) := by
        by_contra hnot
        have hmem : (A_cl.att (j_hit q.1 q.2)).core y ∈ extraAvoid q (r_u q) := ⟨y, hnot, rfl⟩
        rw [hj_eq] at hmem
        exact Set.disjoint_left.mp (hK_extra q) hqK hmem
      rcases hy_ball with ⟨u, hu_ball, hu_param⟩
      have hfS_eq : annularSphereLocalCoreMap4D (A_cl.att (j_hit q.1 q.2)) (u_hit q.1 q.2) u =
          (A_cl.att j).core y := by
        subst hj_eq
        change (A_cl.att (j_hit q.1 q.2)).extMap (sphereLocalParam4D (u_hit q.1 q.2) u, 0) = _
        rw [hu_param]
        exact (A_cl.att (j_hit q.1 q.2)).extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
      have hU : (A_cl.att j).core y ∈ U_q q := hK_sub_U q hqK
      rw [hFT_U 1 q hU, ← hfS_eq, ← hm_eq] at hy
      exact hΨ_noW q u (Metric.ball_subset_closedBall hu_ball) p hpL hy
    · rw [(hFT_out 1 hK).1] at hy
      let hit : FibSet m := ⟨(p, j, y), ⟨hpL, hy.symm⟩⟩
      let a := (eFib m).symm hit
      have ha_eq : eFib m a = hit := (eFib m).apply_symm_apply hit
      let q : HitIdx := ⟨m, a⟩
      have hp_eq : p_hit m a = p := congrArg (fun x => x.1.1) ha_eq
      have hj_eq : j_hit m a = j := congrArg (fun x => x.1.2.1) ha_eq
      have hu_eq : u_hit m a = y := congrArg (fun x => x.1.2.2) ha_eq
      have hz_in_U : (A_cl.att j).core y ∈ U_q q := by
        have hmemA : (IWF.W m).wCore (β_arc q 1) ∈ Arc q := ⟨β_arc q 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩
        rw [hβ_one_eq q, hp_eq, ← hy] at hmemA
        exact hArc_sub_Uq q hmemA
      have havoid := hΨ_noW q (sphereLocalCoord4D (u_hit m a))
        (Metric.mem_closedBall_self (hru_pos q).le) p hpL
      have hfS_self : annularSphereLocalCoreMap4D (A_cl.att (j_hit m a)) (u_hit m a)
          (sphereLocalCoord4D (u_hit m a)) = (A_cl.att j).core y := by
        rw [annularSphereLocalCoreMap4D, annularLocalCoreMap4D_apply_coord, hj_eq, hu_eq]
      rw [hfS_self, ← hFT_U 1 q hz_in_U, (hFT_out 1 hK).1] at havoid
      exact havoid hy
  -- Build belt duals `S_dual` from the clean Whitney discs `IWF.W` avoiding `A1_att_all`!
  obtain ⟨S_dual, hS_hit, hS_uniq, hS_trans, hS_diam, hS_lf, hS_bij⟩ :=
    exists_dual_spheres_from_clean_whitney_discs_A7 CS hT'_bij hT'_frame_lf hbelt_lf hr_prop
      hCsph_nn hT'_frame_diam hA1_att_all_cl hT'_disj_A1_att
      IWF.ρ_c' IWF.hρc'_pos IWF.hρc'_le (fun m => WhitneyDiscCore_A7.ofFramed (IWF.W m))
      IWF.hW_int_disj_F hW_disj_A1_att hCW_nn IWF.hW_diam
  refine ⟨A₁, S_dual, CS.θ_F, CS.θ_G, C_sph + C_W, add_nonneg hCsph_nn hCW_nn,
    hS_hit, ?_, hS_uniq, hS_trans, hS_lf, hS_bij, ?_⟩
  · intro i hmem
    rcases hmem with hOther | hAtt
    · rcases mem_iUnion₂.mp hOther with ⟨i', hi'ne, hi'⟩
      exact Set.disjoint_left.mp (hbelt_disj hi'ne) hi' ⟨CS.θ_F i, rfl⟩
    · have hEqT' : (A₀.belt i).core (CS.θ_F i) = (T' (A₀.perm i)).core (CS.θ_G i) := CS.hθ_eq i
      exact Set.disjoint_left.mp (hT'_disj_A1_att (A₀.perm i)) ⟨CS.θ_G i, hEqT'.symm⟩ hAtt
  · intro i z hz
    have h1 := hS_diam i z hz
    rw [← CS.hθ_eq i] at h1
    exact h1

#print axioms manifoldTransverseSign4D_stripF_const_sign_A7
#print axioms exists_belt_duals_by_finger_moves_A7

end BeltDualsMain

end Poincare4DModern.Outer
