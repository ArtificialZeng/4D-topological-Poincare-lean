import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03B2b_BodyDiscCore4D

/-!
# Swarm V5 Seal — Module 03B3: Global M3 Piping, Whitney Clearance & Cap Transversality (M3.1–M3.3)

Unconditionally proves **M3.1** (global framed cap piping along pairwise-disjoint Whitney arcs into
constant-offset symmetric contraction spheres, strictly confined inside `{‖x‖ < 1/2}`), **M3.2**
(literal `cap_whitney_clear` via central smooth normal-fiber thinning), and **M3.3** (literal
`cap_transverse` across all `3 × 3` zone combinations: `outer`, `tube`, `inner`) on `#66`'s
consolidated specification (`SwarmV5FinalBase`, `SwarmV5FinalM1Pre`, `SwarmV5FinalM2`, where
`(fb, pre)` is unconditionally inhabited by `swarmV5Final_exists_base_and_m1`).

## Main Declarations
- `swarmV5Seal_sphereCoreAt_transverseSign_ne_zero_iff`: transfers `manifoldTransverseSign4D ≠ 0`
  between `swarmV5SphereCoreAt G u` at `0` and `sphereLocalCoreMap4D G u` at `sphereLocalCoord4D u`.
- `swarmV5Seal_inner_cap_transverseSign_factor_at`: translated constant-sign factor for inner caps
  `z ↦ G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • (z - y_D)))).1, v)`.
- `swarmV5SealInnerCapInv`, `swarmV5Seal_innerCapInv_norm_lt_gen`, `swarmV5Seal_innerCap_seam_dist_lt_gen`:
  general-scale inner-cap stereographic inverse and pole-clearance bounds.
- `swarmV5Seal_confined_pipe_step`: local fiber-thinned, sub-disc-confined single clean pipe step
  keeping all modified framing strictly inside `(D.framing '' {q | ‖q.1 - y_D‖ < r_loc}) ∪
  pipeImg ∪ Set.range g.framing` and fixing `{r_loc ≤ ‖p.1 - y_D‖}` verbatim.
- `SwarmV5SealPipedCapsData` & `swarmV5Seal_exists_clean_piped_caps`: unconditional M3.1 + M3.2
  engine with arbitrary closed segment-avoidance sets `K_seg`, offset bounds `δ_off`, pole bounds
  `δ_pole`, and inner-cap radius bounds `δ_ρ`.
- `swarmV5Seal_piped_caps_transverse` & `swarmV5Seal_exists_m3_piped_transverse_caps`: unconditional
  M3.1 + M3.2 + M3.3 theorem producing piped caps satisfying literal `cap_whitney_clear` and literal
  `cap_transverse` on `#66`'s frozen `SwarmV5FinalM2`.

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Sphere Core Sign Transfer, General Inner-Cap Inverse & `SwarmV5FinalM2` Helpers -/

private lemma manifoldTransverseSign4D_congr_nhds
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {α₁ α₂ β₁ β₂ : Euc 2 → M} {x y : Euc 2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α₁ β₁ x y = manifoldTransverseSign4D orient α₂ β₂ x y := by
  unfold manifoldTransverseSign4D
  have hx : α₁ x = α₂ x := hα.eq_of_nhds
  rw [hx]
  unfold transverseSign
  have hfd1 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  have hfd2 : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ β₁) y = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ β₂) y :=
    (hβ.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  simp only [transverseDiffMap, hfd1, hfd2]
  rfl

private lemma swarmV5Seal_fold_min_pos_val {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ)
    (hinit : 0 < init) (hf : ∀ a ∈ s, 0 < f a) : 0 < s.fold min init f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hinit
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact lt_min (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma swarmV5Seal_fold_min_le_init {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ) :
    s.fold min init f ≤ init := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact (min_le_right _ _).trans ih

private lemma swarmV5Seal_fold_min_le_mem {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ)
    {a : α} (ha : a ∈ s) : s.fold min init f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.notMem_empty _ ha).elim
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hs)

private def swarmV5SealWeakenDisc {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K L : Set M} {b : FramedDiskBoundary M L} (hKL : K ⊆ L)
    (D : CInfFramedDisc b) : CInfFramedDisc (preparedWeakenBoundary b hKL) where
  framing := D.framing
  disjoint_K := D.disjoint_K.mono_right hKL
  agrees_boundary := D.agrees_boundary
  locally_injective := D.locally_injective
  extMap := D.extMap
  contMDiff_extMap := D.contMDiff_extMap
  extMap_eq := D.extMap_eq

private lemma swarmV5SealWeakenDisc_core {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K L : Set M} {b : FramedDiskBoundary M L} (hKL : K ⊆ L)
    (D : CInfFramedDisc b) (x : ClosedD2) :
    (swarmV5SealWeakenDisc hKL D).core x = D.core x := rfl

section BasicHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma swarmV5Seal_bij_euc4_inv {f g : Euc4 → Euc4}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hinv : ∀ z, g (f z) = z) (z : Euc4) :
    Function.Bijective (fderiv ℝ f z) := by
  have hd1 : DifferentiableAt ℝ f z := hf.differentiable (by simp) z
  have hd2 : DifferentiableAt ℝ g (f z) := hg.differentiable (by simp) (f z)
  have hcomp : (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ Euc4 := by
    have h := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
    have hid : g ∘ f = id := funext hinv
    rw [hid, fderiv_id] at h; exact h.symm
  have hinj : Function.Injective (fderiv ℝ f z) := fun u v huv => by
    have := congrArg (fderiv ℝ g (f z)) huv
    simpa only [← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply] using this
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma swarmV5Seal_contDiff_sphereLocalParam (u : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D u) := by
  unfold sphereLocalParam4D
  by_cases hz : 0 ≤ u.1 2
  · simpa [hz] using contDiff_sphereS2HemispherePlus
  · simp only [hz, ↓reduceIte]; unfold sphereS2HemisphereMinusOriented
    refine contDiff_sphereS2HemisphereMinus.comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_))
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

omit [SecondCountableTopology M] in
lemma swarmV5Seal_sphereCoreAt_eq_core (G : CInfFramedSphere M K) (u : SphereS2) :
    swarmV5SphereCoreAt G u 0 = G.core u := by
  dsimp only [swarmV5SphereCoreAt]
  have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  rw [hnp, sphereReflectTo_northPole u, G.extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩]; rfl

omit [SecondCountableTopology M] in
lemma swarmV5Seal_sphereLocalCoreMap_eq_core (G : CInfFramedSphere M K) (u : SphereS2) :
    sphereLocalCoreMap4D G u (sphereLocalCoord4D u) = G.core u := by
  dsimp only [sphereLocalCoreMap4D]
  rw [swarmW12_sphereLocalParam4D_coord u, G.extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩]; rfl

omit [SecondCountableTopology M] in
/-- Transfers `manifoldTransverseSign4D ≠ 0` between `swarmV5SphereCoreAt G u` (at `0`) and
`sphereLocalCoreMap4D G u` (at `sphereLocalCoord4D u`). -/
theorem swarmV5Seal_sphereCoreAt_transverseSign_ne_zero_iff
    (orient : SmoothOrientation4D M) (G : CInfFramedSphere M K) (u : SphereS2)
    (β : Euc 2 → M) (y : Euc 2) :
    manifoldTransverseSign4D orient (swarmV5SphereCoreAt G u) β 0 y ≠ 0 ↔
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G u) β (sphereLocalCoord4D u) y ≠ 0 := by
  obtain ⟨hh0_x, hh0_cd, hh0_bij, hh0_ev⟩ := sphereHemispherePlus_bijective_coord u false 0
  have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
  have hy0_eq : (⟨sphereReflectTo u (sphereS2HemispherePlus (flipEuc2 false 0)),
      sphereReflectTo_mem_sphere u (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) = u := by
    apply Subtype.ext; change sphereReflectTo u (sphereS2HemispherePlus 0) = u.1
    rw [hnp, sphereReflectTo_northPole u]
  have hy0_val : sphereReflectTo u (sphereS2HemispherePlus 0) = u.1 := congrArg Subtype.val hy0_eq
  let h0 : Euc 2 → Euc 2 := fun v =>
    if 0 ≤ u.1 2 then
      WithLp.toLp 2 ![sphereReflectTo u (sphereS2HemispherePlus v) 0 /
          (1 + sphereReflectTo u (sphereS2HemispherePlus v) 2),
        sphereReflectTo u (sphereS2HemispherePlus v) 1 /
          (1 + sphereReflectTo u (sphereS2HemispherePlus v) 2)]
    else
      WithLp.toLp 2 ![sphereReflectTo u (sphereS2HemispherePlus v) 0 /
          (1 - sphereReflectTo u (sphereS2HemispherePlus v) 2),
        -(sphereReflectTo u (sphereS2HemispherePlus v) 1 /
          (1 - sphereReflectTo u (sphereS2HemispherePlus v) 2))]
  have hh0_x' : h0 0 = sphereLocalCoord4D u := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_x
  have hh0_cd' : ContDiffAt ℝ ∞ h0 0 := by simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_cd
  have hh0_bij' : Function.Bijective (fderiv ℝ h0 0) := by
    simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_bij
  have hev : swarmV5SphereCoreAt G u =ᶠ[𝓝 0] sphereLocalCoreMap4D G u ∘ h0 := by
    have hh0_ev' : ∀ᶠ v in 𝓝 0, sphereLocalParam4D u (h0 v) =
        sphereReflectTo u (sphereS2HemispherePlus v) := by
      simpa [h0, hy0_eq, hy0_val, flipEuc2] using hh0_ev
    filter_upwards [hh0_ev'] with v hv
    dsimp only [swarmV5SphereCoreAt, Function.comp_apply, sphereLocalCoreMap4D]; rw [hv]
  have hg_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D G u) :=
    G.contMDiff_extMap.comp ((swarmV5Seal_contDiff_sphereLocalParam u).prodMk contDiff_const).contMDiff
  have hg_diff : DifferentiableAt ℝ
      (chartAt Euc4 (sphereLocalCoreMap4D G u (h0 0)) ∘ sphereLocalCoreMap4D G u) (h0 0) := by
    let c := chartAt Euc4 (sphereLocalCoreMap4D G u (h0 0))
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp (h0 0) hg_sm.contMDiffAt)).differentiableAt
      (by simp)
  rw [manifoldTransverseSign4D_congr_nhds orient hev Filter.EventuallyEq.rfl,
    manifoldTransverseSign4D_comp_diffeo_left orient hg_diff (hh0_cd'.differentiableAt (by simp))
      (det_ne_zero_of_bijective_euc2 hh0_bij'), hh0_x']
  have hsgn_ne : (if 0 < LinearMap.det (fderiv ℝ h0 0).toLinearMap then (1 : ℤ) else -1) ≠ 0 := by
    split_ifs <;> decide
  exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero hsgn_ne h⟩

omit [SecondCountableTopology M] in
/-- Translated constant orientation-sign factor for an inner dual-sphere cap parametrization
centered at `y_D : Euc 2`. -/
theorem swarmV5Seal_inner_cap_transverseSign_factor_at
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ (G : CInfFramedSphere M K) (v y_D : Euc 2) {c : ℝ}, 0 < c →
        ∀ (fMap β : Euc 2 → M) (x y : Euc 2),
        (∀ᶠ z in 𝓝 x, fMap z =
          G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b
            (swarmW10StereoAtInv u₀ (c • (z - y_D)))).1, v)) →
        let p : SphereS2 :=
          swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • (x - y_D)))
        manifoldTransverseSign4D orient fMap β x y =
          σ * manifoldTransverseSign4D orient
            (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
            (sphereLocalCoord4D p) y := by
  obtain ⟨σ, hσ, hspec⟩ := swarmW12_inner_cap_transverseSign_factor (M := M) (K := K) orient u₀ flip_b
  refine ⟨σ, hσ, fun G v y_D c hc fMap β x y hev => ?_⟩
  let f₀ : Euc 2 → M := fun w => fMap (w + y_D)
  let tr : Euc 2 → Euc 2 := fun z => z - y_D
  have hcomp : fMap = f₀ ∘ tr := by funext z; simp [f₀, tr]
  have hev₀ : ∀ᶠ w in 𝓝 (x - y_D), f₀ w =
      G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1, v) := by
    have hcont : ContinuousAt (fun w : Euc 2 => w + y_D) (x - y_D) :=
      (continuous_id.add continuous_const).continuousAt
    have h1 : ∀ᶠ w in 𝓝 (x - y_D), fMap (w + y_D) =
        G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • ((w + y_D) - y_D)))).1, v) :=
      hcont.tendsto.eventually (by rwa [sub_add_cancel])
    filter_upwards [h1] with w hw
    simpa [f₀, add_sub_cancel_right] using hw
  let rhs : Euc 2 → M := fun w =>
    G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1, v)
  have hrhs_cd : ContDiff ℝ ∞ (fun w : Euc 2 =>
      (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1) := by
    have heq : (fun w : Euc 2 =>
        (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1) =
        fun w : Euc 2 => sphereReflectTo u₀ (sphereS2HemisphereMinus (flipEuc2 flip_b (c • w))) := by
      funext w
      rw [swarmW12_sphereFlipHomeo_stereoAtInv]; rfl
    rw [heq]
    exact (contDiff_sphereReflectTo u₀).comp
      (contDiff_sphereS2HemisphereMinus.comp ((flipEuc2_contDiff flip_b).comp
        (contDiff_id.const_smul c)))
  have hrhs_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ rhs :=
    G.contMDiff_extMap.comp (hrhs_cd.prodMk contDiff_const).contMDiff
  have hf₀_diff : DifferentiableAt ℝ (chartAt Euc4 (f₀ (x - y_D)) ∘ f₀) (x - y_D) := by
    have heq_pt : f₀ (x - y_D) = rhs (x - y_D) := hev₀.self_of_nhds
    let ch := chartAt Euc4 (rhs (x - y_D))
    have hch_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (ch ∘ rhs) (x - y_D) :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds (mem_chart_source _ _))).comp (x - y_D) hrhs_sm.contMDiffAt
    have hev_eq : (ch ∘ f₀) =ᶠ[𝓝 (x - y_D)] (ch ∘ rhs) := by
      filter_upwards [hev₀] with w hw; exact congrArg ch hw
    rw [heq_pt]
    exact ((contMDiffAt_iff_contDiffAt.mp hch_sm).differentiableAt (by simp)).congr_of_eventuallyEq hev_eq
  have htr_hfd : HasFDerivAt tr (ContinuousLinearMap.id ℝ (Euc 2)) x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) y_D x)
    rwa [sub_zero] at h
  have hdet : LinearMap.det (fderiv ℝ tr x).toLinearMap = 1 := by
    rw [htr_hfd.fderiv]; simp
  have hcomp_sign := manifoldTransverseSign4D_comp_diffeo_left orient (α := f₀) (h := tr) (β := β)
    (x := x) (y := y) hf₀_diff htr_hfd.differentiableAt (by rw [hdet]; norm_num)
  rw [hcomp, hcomp_sign]
  simp only [hdet, zero_lt_one, ↓reduceIte, one_mul, tr]
  exact hspec G v hc f₀ β (x - y_D) y hev₀

/-- General-scale closed-form inverse of
`v ↦ swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • v))`. -/
def swarmV5SealInnerCapInv (u₀ : SphereS2) (flip_b : Bool) (c : ℝ) (y : SphereS2) : Euc 2 :=
  c⁻¹ • flipEuc2 flip_b (swarmW10StereoAt u₀ y)

lemma swarmV5Seal_innerCap_right_inv_gen (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c)
    {y : SphereS2} (hy : y ≠ u₀) :
    swarmW12SphereFlipHomeo u₀ flip_b
      (swarmW10StereoAtInv u₀ (c • swarmV5SealInnerCapInv u₀ flip_b c y)) = y := by
  rw [swarmW12_sphereFlipHomeo_stereoAtInv]
  dsimp only [swarmV5SealInnerCapInv]
  rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, flipEuc2_involutive]
  exact swarmW10_stereoAt_right_inv u₀ hy

lemma swarmV5Seal_innerCap_left_inv_gen (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c)
    (v : Euc 2) :
    swarmV5SealInnerCapInv u₀ flip_b c
      (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • v))) = v := by
  rw [swarmW12_sphereFlipHomeo_stereoAtInv]
  dsimp only [swarmV5SealInnerCapInv]
  rw [swarmW10_stereoAt_left_inv, flipEuc2_involutive, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

lemma swarmV5Seal_innerCapInv_norm_lt_gen {u₀ : SphereS2} {flip_b : Bool} {c ρ₀ δ_pole : ℝ}
    (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ_pole) (hsmall : 4 / (c * ρ₀) < δ_pole)
    {y : SphereS2} (hy : δ_pole ≤ dist y u₀) :
    ‖swarmV5SealInnerCapInv u₀ flip_b c y‖ < 1 / 2 * ρ₀ := by
  dsimp only [swarmV5SealInnerCapInv]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), flipEuc2_norm]
  have hst : ‖swarmW10StereoAt u₀ y‖ ≤ 2 / δ_pole := swarmW12_stereoAt_norm_le_of_dist_ge hδ hy
  have hlt : 2 / δ_pole < c * (1 / 2 * ρ₀) := by
    rw [div_lt_iff₀ hδ]
    have h4 : 4 < δ_pole * (c * ρ₀) := (div_lt_iff₀ (mul_pos hc hρ₀)).mp hsmall
    linarith
  calc c⁻¹ * ‖swarmW10StereoAt u₀ y‖
      ≤ c⁻¹ * (2 / δ_pole) := mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hc.le)
    _ < c⁻¹ * (c * (1 / 2 * ρ₀)) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc)
    _ = 1 / 2 * ρ₀ := by field_simp [hc.ne']

lemma swarmV5Seal_innerCap_seam_dist_lt_gen {u₀ : SphereS2} {flip_b : Bool} {c ρ₀ δ_pole : ℝ}
    (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ_pole) (hsmall : 4 / (c * ρ₀) < δ_pole)
    {v : Euc 2} (hv : ‖v‖ = 1 / 2 * ρ₀) :
    dist (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • v))) u₀ < δ_pole := by
  by_contra hge; push Not at hge
  have hlt := swarmV5Seal_innerCapInv_norm_lt_gen (flip_b := flip_b) hc hρ₀ hδ hsmall hge
  rw [swarmV5Seal_innerCap_left_inv_gen u₀ flip_b hc v, hv] at hlt
  exact lt_irrefl _ hlt

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swarmV5Seal_lf_finite_inter_compact {α : Type*}
    {f : α → Set M} (hf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : α | (C ∩ f i).Nonempty}.Finite := by
  classical
  have hcov : ∀ x ∈ C, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {i : α | (U ∩ f i).Nonempty}.Finite := by
    intro x _
    obtain ⟨U, hU_nhds, hU_fin⟩ := hf x
    obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    exact ⟨V, hVo, hxV, hU_fin.subset fun i hi => hi.mono fun z hz => ⟨hz.2, hVU hz.1⟩⟩
  choose U hVo hxU hUfin using fun x : C => hcov x.1 x.2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => U x) (fun x => hVo x)
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  refine (s.finite_toSet.biUnion fun x _ => hUfin x).subset ?_
  rintro i ⟨y, hyC, hyf⟩
  obtain ⟨x, hxs, hyU⟩ := Set.mem_iUnion₂.mp (hs hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hxs, y, hyU, hyf⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swarmV5Seal_lf_reindex {α β : Type*} {f : α → Set M} (hf : LocallyFinite f)
    (g : β → α) (hg_fin : ∀ a, (g ⁻¹' {a}).Finite) :
    LocallyFinite (fun b => f (g b)) := fun x => by
  obtain ⟨U, hU, hfin⟩ := hf x
  refine ⟨U, hU, (hfin.biUnion fun a _ => hg_fin a).subset ?_⟩
  rintro b hb
  exact Set.mem_iUnion₂.mpr ⟨g b, hb, rfl⟩

section FinalM2Helpers

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

lemma swarmV5Seal_xsym_lt_band
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2Core fb pre) (l : fb.B.S3.S.κ)
    {x : ClosedD2} (hx : (m2.W' l).core x = pre.sym_q l) :
    ‖(x : Euc 2)‖ < 7 / 16 := by
  rw [← fb.bandStart_eq l]
  by_contra hge; push Not at hge
  have hband : (m2.W' l).core x = (fb.B.S3.S.whitney l).core x :=
    m2.hW'_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
  have hW0 : (fb.B.S3.S.whitney l).core x = (fb.B.S3.S.whitney l).core (pre.x_sym l) := by
    rw [← hband, hx]; exact (pre.x_sym_hit l).symm
  have hxeq : x = pre.x_sym l := by
    by_contra hne
    exact pre.x_sym_not_dp l l x (fun h => hne (congrArg Prod.snd h)) hW0
  subst hxeq
  exact not_lt_of_ge hge (pre.x_sym_lt_band l)

lemma swarmV5Seal_W'_inner_disj_collar
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2Core fb pre) (l m : fb.B.S3.S.κ) :
    Disjoint ((m2.W' l).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 7 / 16})
      (Set.range (fb.B.S3.S.outerCollar m).collarMap) := by
  by_cases hlm : l = m
  · subst hlm
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx_lt, rfl⟩ ⟨p, hp_eq⟩
    change ‖(x : Euc 2)‖ < 7 / 16 at hx_lt
    by_cases hp_half : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖
    · exact m2.hW'_central_collar l x (by linarith) ⟨p, hp_half, hp_eq⟩
    · push Not at hp_half
      have hm := fb.B.S3.inner_match l p hp_half.le
      have hge_band : fb.B.S3.bandStart l ≤ ‖((preparedInnerHandle p hp_half.le).1 : Euc 2)‖ := by
        rw [fb.bandStart_eq l]
        change (7 / 16 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hp14 : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
        linarith
      exact m2.hW'_band_self_avoid l x (by rw [fb.bandStart_eq l]; exact hx_lt)
        ⟨preparedInnerHandle p hp_half.le, hge_band, hm.symm.trans hp_eq⟩
  · exact (m2.hW'_foreign_collar l m hlm).mono_left (Set.image_subset_range _ _)

lemma swarmV5Seal_bW_subset_collar
    (fb : SwarmV5FinalBase η_fill P A) (l : fb.B.S3.S.κ) :
    Set.range (fb.B.S3.S.b_W l).map ⊆ Set.range (fb.B.S3.S.outerCollar l).collarMap := by
  rintro _ ⟨q, rfl⟩
  have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hnorm_half : ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hq1, mul_one]
  let p : outerCollarAnnulus :=
    ⟨(⟨(1 / 2 : ℝ) • (q.1.1 : Euc 2), mem_closedBall_zero_iff.mpr (by linarith)⟩, q.1.2),
      show (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖ by linarith⟩
  refine ⟨p, ?_⟩
  rw [fb.B.S3.inner_match l p (by change ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖ ≤ 1 / 2; linarith)]
  have hprep : preparedInnerHandle p (by change ‖(1 / 2 : ℝ) • (q.1.1 : Euc 2)‖ ≤ 1 / 2; linarith) = q.1 := by
    apply Prod.ext
    · apply Subtype.ext; change (2 : ℝ) • ((1 / 2 : ℝ) • (q.1.1 : Euc 2)) = q.1.1
      rw [smul_smul]; norm_num
    · rfl
  rw [hprep]
  exact (fb.B.S3.S.whitney l).agrees_boundary q

lemma swarmV5Seal_finalU_dp_mem_segSet
    (fb : SwarmV5FinalBase η_fill P A)
    {k l : fb.B.S3.S.κ} {b b' : Bool} {x y : ClosedD2}
    (hne : (k, b, x) ≠ (l, b', y))
    (hHit : swarmV5FinalUCore fb k b x = swarmV5FinalUCore fb l b' y) :
    x ∈ swarmV5FinalUSegSet fb k b := by
  by_cases hkb : (k, b) = (l, b')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
    have hxy : x ≠ y := fun h => hne (by subst h; rfl)
    right
    exact Set.mem_iUnion.mpr ⟨⟨(x, y), hxy, hHit⟩, Or.inl (swarmV5Seal_mem_closedSeg_left _ _)⟩
  · left; left
    exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨b', Set.mem_iUnion.mpr ⟨hkb,
      Set.mem_iUnion.mpr ⟨⟨(x, y), hHit⟩, swarmV5Seal_mem_closedSeg_left _ _⟩⟩⟩⟩

lemma swarmV5Seal_cap_avoid_sym_W'_inter
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2Core fb pre) {k l m : fb.B.S3.S.κ} {b : Bool}
    {x y : ClosedD2} {u : SphereS2}
    (hUW : swarmV5FinalUCore fb k b x = (m2.W' l).core y)
    (hUS : swarmV5FinalUCore fb k b x = (m2.sym m).sphere.core u) : False := by
  by_cases hml : m = l
  · subst hml
    obtain ⟨x₀, hx₀_eq, _, hx₀_uniq⟩ := m2.sym_hit_unique m
    obtain ⟨_, rfl⟩ := hx₀_uniq u y (hUS.symm.trans hUW)
    exact pre.U_cap_avoid_sym_q k m b x (hUW.trans hx₀_eq)
  · exact Set.disjoint_left.mp (m2.sym_off_diag m l hml)
      ((m2.sym m).sphere.range_core_subset ⟨u, rfl⟩) ⟨y, hUW.symm.trans hUS⟩

lemma swarmV5Seal_W'_dp_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2Core fb pre) (l : fb.B.S3.S.κ) :
    ({y : Euc 2 | ∃ (y' : ClosedD2), y'.1 = y ∧
      ∃ (l' : fb.B.S3.S.κ) (z : ClosedD2),
        (l, y') ≠ (l', z) ∧ (m2.W' l).core y' = (m2.W' l').core z}).Finite := by
  classical
  let L_hit : Set fb.B.S3.S.κ :=
    {l' | (Set.range (m2.W' l).core ∩ Set.range (m2.W' l').framing).Nonempty}
  have hL_fin : L_hit.Finite :=
    swarmV5Seal_lf_finite_inter_compact m2.hW'_lf (isCompact_range (m2.W' l).core.continuous)
  have hpair_fin : ∀ l' : fb.B.S3.S.κ,
      ({p : ClosedD2 × ClosedD2 | (l, p.1) ≠ (l', p.2) ∧
        (m2.W' l).core p.1 = (m2.W' l').core p.2}).Finite := fun l' => by
    by_cases hll : l = l'
    · subst hll
      exact (m2.hW'_finite_dp l).subset fun p hp => ⟨fun h => hp.1 (Prod.ext rfl h), hp.2⟩
    · have hint : ∀ x y : ClosedD2, (m2.W' l).core x = (m2.W' l').core y →
          ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1 := fun x y hEq => by
        have hone : ∀ (a c : fb.B.S3.S.κ) (u v : ClosedD2), a ≠ c →
            (m2.W' a).core u = (m2.W' c).core v → ‖(u : Euc 2)‖ < 1 := fun a c u v hac huv => by
          by_contra hge; push Not at hge
          have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) hge
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_sphere_zero_iff_norm.mpr hu1⟩
          have hmem : (m2.W' a).core u ∈ Set.range (fb.B.S3.S.outerCollar a).collarMap :=
            swarmV5Seal_bW_subset_collar fb a ⟨q, ((m2.W' a).agrees_boundary q).symm⟩
          exact Set.disjoint_left.mp (m2.hW'_foreign_collar c a hac.symm) ⟨v, huv.symm⟩ hmem
        exact ⟨hone l l' x y hll hEq, hone l' l y x (Ne.symm hll) hEq.symm⟩
      have hres := disc_pert_transverse_stability_disc P.orient P.orient.chartSign_locallyConstant
        (m2.W' l) (m2.hW'_bij l) (m2.W' l') hint fun x y hEq =>
          (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
            (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
            (m2.hW'_transverse l l' x y fun h => hll (congrArg Prod.fst h))
      exact hres.1.subset fun p hp => hp.2
  refine (hL_fin.biUnion fun l' _ =>
    (hpair_fin l').image (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2))).subset ?_
  rintro y ⟨y', rfl, l', z, hne, hEq⟩
  exact Set.mem_iUnion₂.mpr ⟨l', ⟨(m2.W' l).core y', ⟨y', rfl⟩,
    (m2.W' l').range_core_subset ⟨z, hEq.symm⟩⟩, ⟨(y', z), ⟨hne, hEq⟩, rfl⟩⟩

def swarmV5SealUCapDisc (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    CInfFramedDisc (preparedWeakenBoundary
      (if b then (fb.B.S3.pkg.lift k).model.toThickened.basisB
          ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)
       else (fb.B.S3.pkg.lift k).model.toThickened.basisA
          ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)) := by
  cases b
  · exact fb.U.meridianA_tubed k
  · exact fb.U.meridianB_tubed k

lemma swarmV5SealUCapDisc_core (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    (swarmV5SealUCapDisc fb k b).core = swarmV5FinalUCore fb k b := by
  cases b <;> rfl

lemma swarmV5SealUCapDisc_map (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) :
    discCoreMap4D (swarmV5SealUCapDisc fb k b) =
      if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k) := by
  cases b <;> rfl

lemma swarmV5SealUCapDisc_bij (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool)
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmV5SealUCapDisc fb k b).extMap (handleToEuc4 p)) ∘
        (swarmV5SealUCapDisc fb k b).extMap) (handleToEuc4 p)) := by
  cases b
  · exact fb.U.meridianA_tubed_bij k p
  · exact fb.U.meridianB_tubed_bij k p

lemma swarmV5Seal_cap_W'_hits_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2Core fb pre) (k l : fb.B.S3.S.κ) (b : Bool) :
    ({p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = (m2.W' l).core p.2}).Finite := by
  let Wk := swarmV5SealWeakenDisc (swarmW05_K_subset_obstacle fb.B.S3.S) (m2.W' l)
  have hres := disc_pert_transverse_stability_disc P.orient P.orient.chartSign_locallyConstant
    (swarmV5SealUCapDisc fb k b) (swarmV5SealUCapDisc_bij fb k b) Wk
    (fun x y hEq => by
      rw [swarmV5SealUCapDisc_core, swarmV5SealWeakenDisc_core] at hEq
      have hx := m2.cap_whitney_hit_lt_half k l b x y hEq
      have hy := m2.cap_whitney_hit_lt_band k l b x y hEq
      rw [fb.bandStart_eq l] at hy
      exact ⟨by linarith, by linarith⟩)
    (fun x y hEq => by
      refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr ?_
      rw [swarmV5SealUCapDisc_map]
      exact m2.cap_whitney_transverse k l b x y)
  dsimp only [Wk] at hres
  simpa only [swarmV5SealUCapDisc_core, swarmV5SealWeakenDisc_core] using hres.1

lemma swarmV5Seal_sym_disj_U_bdy
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2Core fb pre) (l k : fb.B.S3.S.κ) (b : Bool) :
    Disjoint (Set.range (m2.sym l).sphere.framing)
      (Set.range (preparedWeakenBoundary
        (if b then (fb.B.S3.pkg.lift k).model.toThickened.basisB
            ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)
         else (fb.B.S3.pkg.lift k).model.toThickened.basisA
            ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
        (swarmW05_K_subset_obstacle fb.B.S3.S)).map) := by
  rw [Set.disjoint_left]; rintro y hyS ⟨q, rfl⟩
  have hq1 : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := by
    have := mem_sphere_zero_iff_norm.mp q.2; linarith
  have hraw : fb.B.S3.pkg.rawMeridianFraming k b q.1 =
      (preparedWeakenBoundary
        (if b then (fb.B.S3.pkg.lift k).model.toThickened.basisB
            ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)
         else (fb.B.S3.pkg.lift k).model.toThickened.basisA
            ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
        (swarmW05_K_subset_obstacle fb.B.S3.S)).map q := by
    cases b
    · exact (fb.B.S3.pkg.lift k).meridianA.agrees_boundary q
    · exact (fb.B.S3.pkg.lift k).meridianB.agrees_boundary q
  exact Set.disjoint_left.mp (m2.sym_avoid_outer_meridian l k b) hyS ⟨q.1, hq1, hraw⟩

end FinalM2Helpers

end BasicHelpers

/-! ## Section 2: Local Fiber-Thinned, Sub-Disc-Confined Clean Pipe Step -/

section ConfinedPipeStep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 2400000 in
/-- **Sub-Disc-Confined Single Clean Pipe Step**:
First thins `D`'s normal fiber smoothly inside `ball y_D r_loc` (`0 < r_loc < min 1 r_loc_max`)
so `D_th.framing` is globally injective on `closedBall y_D (r_loc / 2) × ClosedD2`, runs
`swarmW12_exists_clean_pipeData_along_arc` on the embedded local sub-disc `D_loc` and the
pre-chosen Whitney ellipse sub-disc `F_sub`, glues `D_m_loc` smoothly back into `D_th`, rescales
`T_loc` to `T_sc` centered at `y_D`, and applies 1-element `swarmW04CMultiTube`.

Crucially, **every** modified framing point inside `{‖p.1 - y_D‖ < r_loc}` stays strictly inside
`(D.framing '' {q | ‖q.1 - y_D‖ < r_loc}) ∪ pipeImg ∪ Set.range g.framing` (never leaking out to
`{1/2 ≤ ‖q.1‖}`!), while `{r_loc ≤ ‖p.1 - y_D‖}` is preserved **verbatim**! -/
theorem swarmV5Seal_confined_pipe_step
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : CInfFramedDisc b_D)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (g : CInfFramedSphere M K)
    (hg_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (y, v)) ∘ sphereLocalFramedMap4D g y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    (Φ_sub : Euc 2 ≃ₜ Euc 2) (hΦ_cd : ContDiff ℝ ∞ Φ_sub) (hΦinv_cd : ContDiff ℝ ∞ Φ_sub.symm)
    (hΦ_open : Φ_sub '' ClosedD2 ⊆ OpenD2)
    (hF_no_dp : ∀ x₁ ∈ Φ_sub '' ClosedD2, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    {xs' xe' : Euc 2} (hxs'_open : xs' ∈ OpenD2) (hxe'_open : xe' ∈ OpenD2) (hxse'_ne : xs' ≠ xe')
    {y_D : ClosedD2} {r_loc_max : ℝ} (hr_max_pos : 0 < r_loc_max)
    (hball_max : ‖(y_D : Euc 2)‖ + r_loc_max < 1)
    (hDF_eq : D.core y_D = discCoreMap4D F (Φ_sub xs'))
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D F) y_D.1 (Φ_sub xs') ≠ 0)
    (u_g : SphereS2)
    (hgF_eq : g.core u_g = discCoreMap4D F (Φ_sub xe'))
    (hgF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D g u_g)
      (Φ_sub xe') (sphereLocalCoord4D u_g) ≠ 0)
    (hD_only : ∀ x : ClosedD2, D.core x ∈ discCoreMap4D F '' (Φ_sub '' OpenD2) → x = y_D)
    (hg_only : ∀ w : SphereS2, g.core w ∈ discCoreMap4D F '' (Φ_sub '' OpenD2) → w = u_g)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (Φ_sub '' OpenD2)) C_avoid)
    {δ_ρ : ℝ} (hδ_ρ : 0 < δ_ρ) :
    ∃ (D_new : CInfFramedDisc b_D) (pipeImg : Set M) (ρ₀ r_loc c_in : ℝ) (flip_b : Bool),
      0 < ρ₀ ∧ ρ₀ < r_loc ∧ r_loc < r_loc_max ∧ 0 < c_in ∧
      4 / (c_in * ρ₀) < δ_ρ ∧ ρ₀ < δ_ρ ∧
      pipeImg ⊆ Set.range F.framing ∧
      Disjoint pipeImg C_avoid ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_new.extMap (handleToEuc4 p)) ∘ D_new.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, r_loc ≤ ‖(p.1 : Euc 2) - y_D.1‖ → D_new.framing p = D.framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2) - y_D.1‖ < r_loc →
        D_new.framing p ∈ (D.framing '' {q : StandardHandle | ‖(q.1 : Euc 2) - y_D.1‖ < r_loc}) ∪
          pipeImg ∪ Set.range g.framing) ∧
      (∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - y_D.1‖ → D_new.core x = D.core x) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < 1 → ρ₀ < ‖(x : Euc 2) - y_D.1‖ →
        discCoreMap4D D_new =ᶠ[𝓝 x.1] discCoreMap4D D) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - y_D.1‖ ≤ 1 / 2 * ρ₀ →
        D_new.core x = g.core (swarmW12SphereFlipHomeo u_g flip_b
          (swarmW10StereoAtInv u_g (c_in • ((x : Euc 2) - y_D.1))))) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - y_D.1‖ < 1 / 2 * ρ₀ →
        discCoreMap4D D_new =ᶠ[𝓝 x.1] fun z : Euc 2 =>
          g.core (swarmW12SphereFlipHomeo u_g flip_b
            (swarmW10StereoAtInv u_g (c_in • (z - y_D.1))))) ∧
      (∀ x : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D.1‖ → ‖(x : Euc 2) - y_D.1‖ < ρ₀ →
        D_new.core x ∈ pipeImg ∧ D_new.core x ∉ Set.range F.core) ∧
      Set.InjOn D_new.core
        {x : ClosedD2 | 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D.1‖ ∧ ‖(x : Euc 2) - y_D.1‖ < ρ₀} ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * ρ₀ ≤ ‖(x₁ : Euc 2) - y_D.1‖ → ‖(x₁ : Euc 2) - y_D.1‖ < ρ₀ →
        (ρ₀ ≤ ‖(x₂ : Euc 2) - y_D.1‖ ∨ ‖(x₂ : Euc 2) - y_D.1‖ < 1 / 2 * ρ₀) →
        D_new.core x₁ ≠ D_new.core x₂) := by
  classical
  -- Step 1: Local injectivity box around `(y_D, 0)` in `D.framing`.
  let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨U_inj, hU_nhds, hU_inj⟩ := D.locally_injective (y_D, z0)
  obtain ⟨δ_inj, hδ_inj_pos, hδ_inj_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let r_1 : ℝ := min (min (1 / 4) (r_loc_max / 3)) (δ_inj / 2)
  have hr1_pos : 0 < r_1 := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hr1_le_q : r_1 ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hr1_lt_rmax : 2 * r_1 < r_loc_max := by
    have : r_1 ≤ r_loc_max / 3 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hr1_lt_δ : r_1 < δ_inj := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_inj_pos)
  let r_loc : ℝ := 2 * r_1
  have hrloc_pos : 0 < r_loc := by positivity
  have hrloc_lt1 : ‖(y_D : Euc 2)‖ + r_loc < 1 := by linarith
  let ε_loc : ℝ := min 1 (δ_inj / 2)
  have hεl_pos : 0 < ε_loc := lt_min zero_lt_one (by positivity)
  have hεl_le1 : ε_loc ≤ 1 := min_le_left _ _
  have hεl_lt_δ : ε_loc < δ_inj := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_inj_pos)
  have hD_box_inj : Set.InjOn D.framing
      {q : StandardHandle | ‖(q.1 : Euc 2) - y_D.1‖ ≤ r_1 ∧ ‖(q.2 : Euc 2)‖ ≤ ε_loc} := by
    intro q₁ hq₁ q₂ hq₂ hEq
    refine hU_inj (hδ_inj_sub ?_) (hδ_inj_sub ?_) hEq
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Subtype.dist_eq, dist_eq_norm] using lt_of_le_of_lt hq₁.1 hr1_lt_δ,
             by simpa [Subtype.dist_eq, dist_eq_norm, z0] using lt_of_le_of_lt hq₁.2 hεl_lt_δ⟩
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Subtype.dist_eq, dist_eq_norm] using lt_of_le_of_lt hq₂.1 hr1_lt_δ,
             by simpa [Subtype.dist_eq, dist_eq_norm, z0] using lt_of_le_of_lt hq₂.2 hεl_lt_δ⟩
  -- Step 2: Smoothly thin `D`'s normal fiber inside `ball y_D r_loc` down to `ε_loc` on `closedBall y_D r_1`.
  have hden_pos : 0 < r_loc ^ 2 - r_1 ^ 2 := by dsimp only [r_loc]; nlinarith
  let arg : Euc 2 → ℝ := fun x => (‖x - y_D.1‖ ^ 2 - r_1 ^ 2) / (r_loc ^ 2 - r_1 ^ 2)
  let μ : Euc 2 → ℝ := fun x => ε_loc + (1 - ε_loc) * Real.smoothTransition (arg x)
  have harg_cd : ContDiff ℝ ∞ arg :=
    ((((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)).sub contDiff_const).div_const _)
  have hμ_cd : ContDiff ℝ ∞ μ :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp harg_cd))
  have hμ_bounds : ∀ x, ε_loc ≤ μ x ∧ μ x ≤ 1 := fun x => by
    have h0 := Real.smoothTransition.nonneg (arg x)
    have h1 := Real.smoothTransition.le_one (arg x)
    dsimp only [μ]; constructor <;> nlinarith
  have hμ_pos : ∀ x, 0 < μ x := fun x => lt_of_lt_of_le hεl_pos (hμ_bounds x).1
  have hμ_in : ∀ x, ‖x - y_D.1‖ ≤ r_1 → μ x = ε_loc := fun x hx => by
    have ha : arg x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - y_D.1)]) hden_pos.le
    simp [μ, Real.smoothTransition.zero_of_nonpos ha]
  have hμ_out : ∀ x, r_loc ≤ ‖x - y_D.1‖ → μ x = 1 := fun x hx => by
    have ha : 1 ≤ arg x := by
      rw [one_le_div hden_pos]; nlinarith [norm_nonneg (x - y_D.1)]
    simp [μ, Real.smoothTransition.one_of_one_le ha]
  let Θ : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, μ (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let Θ_inv : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (μ (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hΘ_cd : ContDiff ℝ ∞ Θ :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((hμ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘinv_cd : ContDiff ℝ ∞ Θ_inv :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      (((hμ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).inv fun z => (hμ_pos _).ne').smul
        (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘ_linv : ∀ z, Θ_inv (Θ z) = z := fun z => by
    dsimp only [Θ, Θ_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, inv_mul_cancel₀ (hμ_pos _).ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  let hMap : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨μ p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (hμ_pos p.1.1).le]
      nlinarith [(hμ_bounds p.1.1).2, (hμ_pos p.1.1).le, norm_le_one_of_closedD2 p.2, norm_nonneg p.2.1]⟩)
  have hhMap_cont : Continuous hMap :=
    continuous_fst.prodMk (((hμ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hhMap_inj : Function.Injective hMap := fun p₁ p₂ hEq => by
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hEq).1
    have h2 : μ p₁.1.1 • p₁.2.1 = μ p₂.1.1 • p₂.2.1 := congrArg Subtype.val (Prod.mk.inj hEq).2
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) (hμ_pos p₂.1.1).ne' h2))
  have hΘ_h : ∀ p : StandardHandle, Θ (handleToEuc4 p) = handleToEuc4 (hMap p) := fun p => by
    dsimp only [Θ, hMap, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let D_th : CInfFramedDisc b_D :=
    { framing := D.framing.comp ⟨hMap, hhMap_cont⟩
      agrees_boundary := fun p => by
        have hge : r_loc ≤ ‖(p.1.1 : Euc 2) - y_D.1‖ := by
          have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          have htri : ‖(p.1.1 : Euc 2)‖ ≤ ‖(p.1.1 : Euc 2) - y_D.1‖ + ‖y_D.1‖ := by
            simpa [sub_add_cancel] using norm_add_le ((p.1.1 : Euc 2) - y_D.1) y_D.1
          linarith
        have hp : hMap p.1 = p.1 :=
          Prod.ext rfl (Subtype.ext (by change μ _ • _ = _; rw [hμ_out _ hge, one_smul]))
        change D.framing (hMap p.1) = b_D.map p
        rw [hp]; exact D.agrees_boundary p
      disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hInj⟩ := D.locally_injective (hMap p)
        exact ⟨hMap ⁻¹' U, hhMap_cont.continuousAt.preimage_mem_nhds hU,
          fun q₁ hq₁ q₂ hq₂ hEq => hhMap_inj (hInj hq₁ hq₂ hEq)⟩
      extMap := D.extMap ∘ Θ
      contMDiff_extMap := D.contMDiff_extMap.comp hΘ_cd.contMDiff
      extMap_eq := fun p => by
        change D.extMap (Θ (handleToEuc4 p)) = D.framing (hMap p)
        rw [hΘ_h p]; exact D.extMap_eq (hMap p) }
  have hDth_core : D_th.core = D.core := by
    ext x; change D.framing (x, _) = D.framing (x, z0)
    congr 1; exact Prod.ext rfl (Subtype.ext (by change μ x.1 • (0 : Euc 2) = 0; exact smul_zero _))
  have hDth_map : discCoreMap4D D_th = discCoreMap4D D := by
    funext x; change D.extMap (Θ (euc2ProdToEuc4 (x, 0))) = D.extMap (euc2ProdToEuc4 (x, 0))
    dsimp only [Θ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp
  have hDth_out : ∀ p : StandardHandle, r_loc ≤ ‖(p.1 : Euc 2) - y_D.1‖ → D_th.framing p = D.framing p := by
    intro p hp; change D.framing (hMap p) = D.framing p
    congr 1; exact Prod.ext rfl (Subtype.ext (by change μ _ • _ = _; rw [hμ_out _ hp, one_smul]))
  have hDth_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_th.extMap (handleToEuc4 p)) ∘ D_th.extMap) (handleToEuc4 p)) := fun p =>
    swarmW04D_bij_comp D.contMDiff_extMap.contMDiffAt (by rw [hΘ_h p]; exact hD_bij (hMap p))
      (hΘ_cd.differentiable (by simp) _) (swarmV5Seal_bij_euc4_inv hΘ_cd hΘinv_cd hΘ_linv _)
  -- Step 3: Embedded local sub-disc `D_loc` on `closedBall y_D r_1 × ClosedD2`.
  have hsub_D2 : ∀ u : ClosedD2, y_D.1 + r_1 • u.1 ∈ ClosedD2 := fun u => by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hr1_pos.le]
    nlinarith [norm_le_one_of_closedD2 u, hrloc_lt1]
  let liftD : StandardHandle → StandardHandle := fun p => (⟨y_D.1 + r_1 • p.1.1, hsub_D2 p.1⟩, p.2)
  have hliftD_cont : Continuous liftD :=
    ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).const_smul r_1)).subtype_mk _).prodMk
      continuous_snd
  have hliftD_inj : Function.Injective liftD := fun p₁ p₂ hEq =>
    Prod.ext (Subtype.ext (smul_right_injective (Euc 2) hr1_pos.ne'
      (add_left_cancel (congrArg (fun q : StandardHandle => q.1.1) hEq))))
      (Prod.mk.inj hEq).2
  have hDth_lift_inj : Function.Injective (fun p : StandardHandle => D_th.framing (liftD p)) := by
    intro p₁ p₂ hEq
    have hmem : ∀ p : StandardHandle,
        ‖((hMap (liftD p)).1 : Euc 2) - y_D.1‖ ≤ r_1 ∧ ‖((hMap (liftD p)).2 : Euc 2)‖ ≤ ε_loc := by
      intro p
      have hdx : ‖y_D.1 + r_1 • p.1.1 - y_D.1‖ ≤ r_1 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr1_pos.le]
        nlinarith [norm_le_one_of_closedD2 p.1]
      refine ⟨hdx, ?_⟩
      change ‖μ (y_D.1 + r_1 • p.1.1) • p.2.1‖ ≤ ε_loc
      rw [hμ_in _ hdx, norm_smul, Real.norm_of_nonneg hεl_pos.le]
      nlinarith [norm_le_one_of_closedD2 p.2]
    exact hliftD_inj (hhMap_inj (hD_box_inj (hmem p₁) (hmem p₂) hEq))
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_loc : FramedDiskBoundary M K :=
    { map := fun p => D_th.framing (liftD p.1)
      isEmbedding := ((D_th.framing.continuous.comp (hliftD_cont.comp continuous_subtype_val)).isClosedEmbedding
        fun p₁ p₂ h => Subtype.ext (hDth_lift_inj h)).isEmbedding
      disjoint_obstacle := D_th.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftD p.1, rfl⟩) }
  let L_d : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (y_D.1 + r_1 • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let L_di : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (r_1⁻¹ • ((euc4ToEuc2Prod z).1 - y_D.1), (euc4ToEuc2Prod z).2)
  have hLd_cd : ContDiff ℝ ∞ L_d :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_const.add
      ((contDiff_fst.comp euc4ProdCLE.contDiff).const_smul r_1)).prodMk
      (contDiff_snd.comp euc4ProdCLE.contDiff))
  have hLdi_cd : ContDiff ℝ ∞ L_di :=
    euc4ProdCLE.symm.contDiff.comp ((((contDiff_fst.comp euc4ProdCLE.contDiff).sub
      contDiff_const).const_smul r_1⁻¹).prodMk (contDiff_snd.comp euc4ProdCLE.contDiff))
  have hLd_linv : ∀ z, L_di (L_d z) = z := fun z => by
    dsimp only [L_d, L_di]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr1_pos.ne', one_smul, Prod.mk.eta,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  have hLd_rinv : ∀ z, L_d (L_di z) = z := fun z => by
    dsimp only [L_d, L_di]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, mul_inv_cancel₀ hr1_pos.ne', one_smul, add_sub_cancel, Prod.mk.eta,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  let D_loc : CInfFramedDisc b_loc :=
    { framing := D_th.framing.comp ⟨liftD, hliftD_cont⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := D_th.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftD p, rfl⟩)
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p₁ _ p₂ _ h => hDth_lift_inj h⟩
      extMap := D_th.extMap ∘ L_d
      contMDiff_extMap := D_th.contMDiff_extMap.comp hLd_cd.contMDiff
      extMap_eq := fun p => by
        change D_th.extMap (L_d (handleToEuc4 p)) = D_th.framing (liftD p)
        have hLp : L_d (handleToEuc4 p) = handleToEuc4 (liftD p) := by
          dsimp only [L_d, liftD, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hLp]; exact D_th.extMap_eq (liftD p) }
  have hDloc_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_loc.extMap (handleToEuc4 p)) ∘ D_loc.extMap) (handleToEuc4 p)) := fun p => by
    have hLp : L_d (handleToEuc4 p) = handleToEuc4 (liftD p) := by
      dsimp only [L_d, liftD, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact swarmW04D_bij_comp D_th.contMDiff_extMap.contMDiffAt (by rw [hLp]; exact hDth_bij (liftD p))
      (hLd_cd.differentiable (by simp) _) (swarmV5Seal_bij_euc4_inv hLd_cd hLdi_cd hLd_linv _)
  have hDloc_map : discCoreMap4D D_loc = fun u => discCoreMap4D D (y_D.1 + r_1 • u) := by
    funext u; rw [← hDth_map]
    change D_th.extMap (L_d (euc2ProdToEuc4 (u, 0))) = D_th.extMap (euc2ProdToEuc4 (y_D.1 + r_1 • u, 0))
    dsimp only [L_d]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hDloc_core : ∀ u : ClosedD2, D_loc.core u = D.core ⟨y_D.1 + r_1 • u.1, hsub_D2 u⟩ := fun u => by
    rw [← hDth_core]; rfl
  -- Step 4: Embedded Whitney ellipse sub-disc `F_sub` on `Φ_sub '' ClosedD2`.
  let C_sub : Set ClosedD2 := {x : ClosedD2 | x.1 ∈ Φ_sub '' ClosedD2}
  have hCsub_cpt : IsCompact C_sub :=
    (Topology.IsClosedEmbedding.subtypeVal (isClosed_closedBall (x := (0 : Euc 2)) (ε := 1))).isCompact_preimage
      ((isCompact_closedBall _ _).image hΦ_cd.continuous)
  have hCsub_inj : Set.InjOn F.core C_sub := fun x₁ hx₁ x₂ hx₂ hEq =>
    Subtype.ext (hF_no_dp x₁.1 hx₁ x₂ (hEq.symm.trans (discCoreMap4D_eq_core F x₁).symm)).symm
  obtain ⟨ε_emb, hεe_pos, hεe_le1, hεe_inj⟩ :=
    swarmW10_disc_framing_injOn_compact_of_core_inj F hCsub_cpt hCsub_inj
  have hΦ_D2 : ∀ u : ClosedD2, Φ_sub u.1 ∈ ClosedD2 := fun u =>
    Metric.ball_subset_closedBall (hΦ_open ⟨u.1, u.2, rfl⟩)
  have hw_D2 : ∀ w : ClosedD2, ε_emb • w.1 ∈ ClosedD2 := fun w => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hεe_pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg w.1) hεe_le1).trans (norm_le_one_of_closedD2 w)
  let liftF : StandardHandle → StandardHandle := fun p => (⟨Φ_sub p.1.1, hΦ_D2 p.1⟩, ⟨ε_emb • p.2.1, hw_D2 p.2⟩)
  have hliftF_cont : Continuous liftF :=
    ((hΦ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul ε_emb).subtype_mk _)
  have hliftF_inj : Function.Injective liftF := fun p₁ p₂ hEq =>
    Prod.ext (Subtype.ext (Φ_sub.injective (congrArg (fun q : StandardHandle => q.1.1) hEq)))
      (Subtype.ext (smul_right_injective (Euc 2) hεe_pos.ne' (congrArg (fun q : StandardHandle => q.2.1) hEq)))
  have hF_lift_inj : Function.Injective (fun p : StandardHandle => F.framing (liftF p)) := fun p₁ p₂ hEq =>
    hliftF_inj (hεe_inj (liftF p₁) (liftF p₂) ⟨p₁.1.1, p₁.1.2, rfl⟩ ⟨p₂.1.1, p₂.1.2, rfl⟩
      (by change ‖ε_emb • p₁.2.1‖ ≤ ε_emb; rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]; nlinarith [norm_le_one_of_closedD2 p₁.2])
      (by change ‖ε_emb • p₂.2.1‖ ≤ ε_emb; rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]; nlinarith [norm_le_one_of_closedD2 p₂.2])
      hEq)
  let b_Fsub : FramedDiskBoundary M K :=
    { map := fun p => F.framing (liftF p.1)
      isEmbedding := ((F.framing.continuous.comp (hliftF_cont.comp continuous_subtype_val)).isClosedEmbedding
        fun p₁ p₂ h => Subtype.ext (hF_lift_inj h)).isEmbedding
      disjoint_obstacle := F.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftF p.1, rfl⟩) }
  let S4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_sub (euc4ToEuc2Prod z).1, ε_emb • (euc4ToEuc2Prod z).2)
  let S4i : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ_sub.symm (euc4ToEuc2Prod z).1, ε_emb⁻¹ • (euc4ToEuc2Prod z).2)
  have hS4_cd : ContDiff ℝ ∞ S4 :=
    euc4ProdCLE.symm.contDiff.comp ((hΦ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul ε_emb))
  have hS4i_cd : ContDiff ℝ ∞ S4i :=
    euc4ProdCLE.symm.contDiff.comp ((hΦinv_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
      ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul ε_emb⁻¹))
  have hS4_linv : ∀ z, S4i (S4 z) = z := fun z => by
    dsimp only [S4, S4i]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [Φ_sub.symm_apply_apply, smul_smul, inv_mul_cancel₀ hεe_pos.ne', one_smul, Prod.mk.eta,
      euc2ProdToEuc4_euc4ToEuc2Prod]
  let F_sub : CInfFramedDisc b_Fsub :=
    { framing := F.framing.comp ⟨liftF, hliftF_cont⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := F.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftF p, rfl⟩)
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p₁ _ p₂ _ h => hF_lift_inj h⟩
      extMap := F.extMap ∘ S4
      contMDiff_extMap := F.contMDiff_extMap.comp hS4_cd.contMDiff
      extMap_eq := fun p => by
        change F.extMap (S4 (handleToEuc4 p)) = F.framing (liftF p)
        have hSp : S4 (handleToEuc4 p) = handleToEuc4 (liftF p) := by
          dsimp only [S4, liftF, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hSp]; exact F.extMap_eq (liftF p) }
  have hFsub_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_sub.extMap (handleToEuc4 p)) ∘ F_sub.extMap) (handleToEuc4 p)) := fun p => by
    have hSp : S4 (handleToEuc4 p) = handleToEuc4 (liftF p) := by
      dsimp only [S4, liftF, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact swarmW04D_bij_comp F.contMDiff_extMap.contMDiffAt (by rw [hSp]; exact hF_bij (liftF p))
      (hS4_cd.differentiable (by simp) _) (swarmV5Seal_bij_euc4_inv hS4_cd hS4i_cd hS4_linv _)
  have hFsub_map : discCoreMap4D F_sub = discCoreMap4D F ∘ Φ_sub := by
    funext u; change F.extMap (S4 (euc2ProdToEuc4 (u, 0))) = F.extMap (euc2ProdToEuc4 (Φ_sub u, 0))
    dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp
  -- Step 5: Run `swarmW12_exists_clean_pipeData_along_arc` on `(F_sub, D_loc, g)` avoiding
  -- `C_avoid ∪ F_out ∪ D_out`.
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let F_out : Set M := F.core '' {x : ClosedD2 | x.1 ∉ Φ_sub '' OpenD2}
  let D_out : Set M := D.core '' {x : ClosedD2 | r_1 ≤ ‖(x : Euc 2) - y_D.1‖}
  have hFout_cpt : IsCompact F_out :=
    ((Φ_sub.isOpenMap _ isOpen_ball).isClosed_compl.preimage continuous_subtype_val).isCompact.image
      F.core.continuous
  have hDout_cpt : IsCompact D_out :=
    (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
      D.core.continuous
  have hCext_disj : Disjoint (discCoreMap4D F_sub '' (OpenD2 \ ∅))
      (C_avoid ∪ F_out ∪ D_out) := by
    have himg : discCoreMap4D F_sub '' (OpenD2 \ ∅) =
        discCoreMap4D F '' (Φ_sub '' OpenD2) := by
      simp [hFsub_map, Set.image_image]
    rw [himg, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨hC_disj, Set.disjoint_left.mpr ?_⟩, Set.disjoint_left.mpr ?_⟩
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨x, hx_not, hEq⟩
      have hxu := hF_no_dp (Φ_sub u) ⟨u, Metric.ball_subset_closedBall hu, rfl⟩ x hEq
      exact hx_not ⟨u, hu, hxu.symm⟩
    · rintro _ ⟨y, hy, rfl⟩ ⟨x, hx_ge, hEq⟩
      have hxy := hD_only x ⟨y, hy, hEq.symm⟩
      subst hxy; simp at hx_ge; linarith
  have hΦ_bij_2 : ∀ u : Euc 2, Function.Bijective (fderiv ℝ Φ_sub u) := fun u => by
    have hd1 := hΦ_cd.differentiable (by simp) u
    have hd2 := hΦinv_cd.differentiable (by simp) (Φ_sub u)
    have hc : (fderiv ℝ Φ_sub.symm (Φ_sub u)).comp (fderiv ℝ Φ_sub u) = ContinuousLinearMap.id ℝ (Euc 2) := by
      have h := (hd2.hasFDerivAt.comp u hd1.hasFDerivAt).fderiv
      have hid : Φ_sub.symm ∘ Φ_sub = id := funext Φ_sub.symm_apply_apply
      rw [hid, fderiv_id] at h; exact h.symm
    have hinj : Function.Injective (fderiv ℝ Φ_sub u) := fun a b hab => by
      have := congrArg (fderiv ℝ Φ_sub.symm (Φ_sub u)) hab
      simpa only [← ContinuousLinearMap.comp_apply, hc, ContinuousLinearMap.id_apply] using this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hF_diff : ∀ x, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D F x) ∘ discCoreMap4D F) x := fun x =>
    ((contMDiffAt_iff.mp ((swarmW03_contMDiff_discCoreMap4D F).contMDiffAt (x := x))).2.contDiffAt
      (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
  have hD_diff : ∀ x, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D x) ∘ discCoreMap4D D) x := fun x =>
    ((contMDiffAt_iff.mp ((swarmW03_contMDiff_discCoreMap4D D).contMDiffAt (x := x))).2.contDiffAt
      (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
  have hDF_loc_eq : discCoreMap4D D_loc 0 = discCoreMap4D F_sub xs' := by
    rw [hDloc_map]; dsimp only
    rw [smul_zero, add_zero, discCoreMap4D_eq_core D y_D, hFsub_map, Function.comp_apply]
    exact hDF_eq
  have hDF_loc_tr : manifoldTransverseSign4D orient (discCoreMap4D D_loc) (discCoreMap4D F_sub) 0 xs' ≠ 0 := by
    let aff : Euc 2 → Euc 2 := fun u => y_D.1 + r_1 • u
    have haff_hfd : HasFDerivAt aff (r_1 • ContinuousLinearMap.id ℝ (Euc 2)) 0 := by
      have h := (hasFDerivAt_const (𝕜 := ℝ) y_D.1 (0 : Euc 2)).add
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).const_smul r_1)
      rwa [zero_add] at h
    have haff_bij : Function.Bijective (fderiv ℝ aff 0) := by
      rw [haff_hfd.fderiv]
      exact ⟨fun a b h => smul_right_injective (Euc 2) hr1_pos.ne' h,
        fun b => ⟨r_1⁻¹ • b, by simp [smul_smul, inv_mul_cancel₀ hr1_pos.ne']⟩⟩
    have h0 : aff 0 = y_D.1 := by simp [aff]
    rw [show discCoreMap4D D_loc = discCoreMap4D D ∘ aff from hDloc_map,
      manifoldTransverseSign4D_comp_diffeo_left orient (h0 ▸ hD_diff y_D.1)
        haff_hfd.differentiableAt (det_ne_zero_of_bijective_euc2 haff_bij), h0]
    have h1_ne : (if 0 < LinearMap.det (fderiv ℝ aff 0).toLinearMap then (1 : ℤ) else -1) ≠ 0 := by
      split_ifs <;> decide
    refine mul_ne_zero h1_ne ?_
    have hEq' : discCoreMap4D D y_D.1 = discCoreMap4D F_sub xs' := by
      rw [discCoreMap4D_eq_core D y_D, hFsub_map, Function.comp_apply]; exact hDF_eq
    rw [← manifoldTransverseSign4D_swap orient hEq', hFsub_map,
      manifoldTransverseSign4D_comp_diffeo_left orient (hF_diff (Φ_sub xs'))
        (hΦ_cd.differentiable (by simp) xs') (det_ne_zero_of_bijective_euc2 (hΦ_bij_2 xs'))]
    have h2_ne : (if 0 < LinearMap.det (fderiv ℝ Φ_sub xs').toLinearMap then (1 : ℤ) else -1) ≠ 0 := by
      split_ifs <;> decide
    refine mul_ne_zero h2_ne ?_
    rw [manifoldTransverseSign4D_swap orient (by rw [discCoreMap4D_eq_core D y_D]; exact hDF_eq)]
    exact hDF_transv
  have hgF_loc_eq : g.core u_g = discCoreMap4D F_sub xe' := by
    rw [hFsub_map, Function.comp_apply]; exact hgF_eq
  have hgF_loc_tr : manifoldTransverseSign4D orient (discCoreMap4D F_sub) (sphereLocalCoreMap4D g u_g)
      xe' (sphereLocalCoord4D u_g) ≠ 0 := by
    rw [hFsub_map, manifoldTransverseSign4D_comp_diffeo_left orient (hF_diff (Φ_sub xe'))
      (hΦ_cd.differentiable (by simp) xe') (det_ne_zero_of_bijective_euc2 (hΦ_bij_2 xe'))]
    have hne : (if 0 < LinearMap.det (fderiv ℝ Φ_sub xe').toLinearMap then (1 : ℤ) else -1) ≠ 0 := by
      split_ifs <;> decide
    exact mul_ne_zero hne hgF_transv
  let ρ_cap' : ℝ := min (1 / 2) (δ_ρ / 2)
  have hρcap'_pos : 0 < ρ_cap' := lt_min (by norm_num) (by positivity)
  have hFsub_no_dp : ∀ x₁ ∈ OpenD2 \ ∅, ∀ x₂ : ClosedD2, F_sub.core x₂ = discCoreMap4D F_sub x₁ → x₂.1 = x₁ := by
    intro x₁ hx₁ x₂ hEq
    have h2 : F.core ⟨Φ_sub x₂.1, hΦ_D2 x₂⟩ = discCoreMap4D F (Φ_sub x₁) := by
      rw [hFsub_map, Function.comp_apply] at hEq
      have hc : F_sub.core x₂ = F.core ⟨Φ_sub x₂.1, hΦ_D2 x₂⟩ := by
        rw [← discCoreMap4D_eq_core F_sub x₂, hFsub_map, Function.comp_apply,
          discCoreMap4D_eq_core F ⟨Φ_sub x₂.1, hΦ_D2 x₂⟩]
      rwa [hc] at hEq
    exact Φ_sub.injective (hF_no_dp (Φ_sub x₁) ⟨x₁, Metric.ball_subset_closedBall hx₁.1, rfl⟩ _ h2)
  have hFsub_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ ∅ → x₂ ∈ OpenD2 \ ∅ →
      discCoreMap4D F_sub x₁ = discCoreMap4D F_sub x₂ → x₁ = x₂ := fun x₁ x₂ hx₁ hx₂ hEq =>
    (hFsub_no_dp x₁ hx₁ ⟨x₂, Metric.ball_subset_closedBall hx₂.1⟩
      ((discCoreMap4D_eq_core F_sub ⟨x₂, Metric.ball_subset_closedBall hx₂.1⟩).symm.trans hEq.symm)).symm
  obtain ⟨D_m_loc, g_m, T_loc, r_supp_loc, r_out', K_arc', flip_b,
      hTx, hTρ, hr_cap, hTu, hTlat, hTη,
      hDm_core, hDm_rng, _, hDm_ext_out, hDm_out, hDm_bij,
      _, _, hgm_rng, hgm_bij,
      _, hK'_sub, _, _, hro'_pos, hro'_le, hImg_sub', hCext_disj', hPA',
      hgm_flip, htube_inj, hD_tube_disj, hg_tube_disj⟩ :=
    swarmW12_exists_clean_pipeData_along_arc orient F_sub hFsub_bij D_loc hDloc_bij g hg_bij
      hxs'_open hxe'_open hxse'_ne Set.finite_empty (notMem_empty _) (notMem_empty _)
      (show (0 : Euc 2) ∈ OpenD2 by change (0 : Euc 2) ∈ Metric.ball (0 : Euc 2) 1; exact Metric.mem_ball_self zero_lt_one)
      hDF_loc_eq hDF_loc_tr u_g hgF_loc_eq hgF_loc_tr hFsub_inj
      (fun u hu => by
        rcases hu with ⟨w, hw, hEq⟩
        rw [hDloc_core u, hFsub_map, Function.comp_apply] at hEq
        have heq := hD_only ⟨y_D.1 + r_1 • u.1, hsub_D2 u⟩ ⟨Φ_sub w, ⟨w, hw.1, rfl⟩, hEq⟩
        have hv : y_D.1 + r_1 • u.1 = y_D.1 := congrArg Subtype.val heq
        have hv0 : r_1 • u.1 = 0 := add_left_cancel (a := y_D.1) (hv.trans (add_zero _).symm)
        exact Subtype.ext ((smul_eq_zero.mp hv0).resolve_left hr1_pos.ne'))
      (fun w hw => by
        rcases hw with ⟨u, hu, hEq⟩
        rw [hFsub_map, Function.comp_apply] at hEq
        exact hg_only w ⟨Φ_sub u, ⟨u, hu.1, rfl⟩, hEq⟩)
      ((hC_cpt.union hFout_cpt).union hDout_cpt) hCext_disj
      (div_pos zero_lt_one hεe_pos) hρcap'_pos
  have hr_supp_lt_half : r_supp_loc < 1 / 2 := lt_of_lt_of_le hr_cap (min_le_left _ _)
  have hTρ_lt_half : T_loc.ρ₀ < 1 / 2 := hTρ.trans hr_supp_lt_half
  have hTρ_lt_δρ : T_loc.ρ₀ < δ_ρ / 2 := lt_of_lt_of_le (hTρ.trans hr_cap) (min_le_right _ _)
  have hImg_sub_F : T_loc.pipeChart.imgBall ⊆ Set.range F.framing := by
    intro y hy
    obtain ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩ := hImg_sub' hy
    have hu_cl : Φ_sub u ∈ ClosedD2 := Metric.ball_subset_closedBall (hΦ_open ⟨u, Metric.ball_subset_closedBall (hK'_sub hu).1, rfl⟩)
    have hw_le : ‖ε_emb • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hεe_pos.le]
      have h1 : ‖w‖ < r_out' := mem_ball_zero_iff.mp hw
      have h2 : r_out' ≤ 1 := hro'_le.trans (min_le_left _ _)
      nlinarith
    refine ⟨(⟨Φ_sub u, hu_cl⟩, ⟨ε_emb • w, mem_closedBall_zero_iff.mpr hw_le⟩), ?_⟩
    rw [← F.extMap_eq]; change F.extMap (euc2ProdToEuc4 _) = F.extMap (S4 (euc2ProdToEuc4 (u, w)))
    dsimp only [S4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hImg_disj_C : Disjoint T_loc.pipeChart.imgBall C_avoid :=
    (hCext_disj'.mono_left hImg_sub').mono_right (Set.subset_union_left.trans Set.subset_union_left)
  have hImg_disj_Fout : Disjoint T_loc.pipeChart.imgBall F_out :=
    (hCext_disj'.mono_left hImg_sub').mono_right (Set.subset_union_right.trans Set.subset_union_left)
  have hImg_disj_Dout : Disjoint T_loc.pipeChart.imgBall D_out :=
    (hCext_disj'.mono_left hImg_sub').mono_right Set.subset_union_right
  have hPA_F : Set.range F.core ∩ T_loc.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
      T_loc.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) := by
    rintro y ⟨⟨x, rfl⟩, hy_ball⟩
    have hx_in : x.1 ∈ Φ_sub '' OpenD2 := by
      by_contra hnot
      exact Set.disjoint_left.mp hImg_disj_Fout
        (T_loc.pipeChart.scaledEmbed_subset_imgBall T_loc.pipe_scale.le hy_ball) ⟨x, hnot, rfl⟩
    obtain ⟨u, hu, hux⟩ := hx_in
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu
    have hcore_eq : F_sub.core ⟨u, hu_cl⟩ = F.core x := by
      rw [← discCoreMap4D_eq_core F_sub ⟨u, hu_cl⟩, hFsub_map, Function.comp_apply, hux,
        discCoreMap4D_eq_core F x]
    exact hPA' hFsub_no_dp ⟨⟨⟨u, hu_cl⟩, hcore_eq⟩, hy_ball⟩
  -- Step 6: Glue `D_m_loc ∘ L_di` (`‖x - y_D‖ < r_1`) with `D_th (x, SqWide w)` (`r_1 * r_supp_loc < ‖x - y_D‖`).
  let baseExt : Euc4 → M := fun z =>
    D_th.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW07SqWide (euc4ToEuc2Prod z).2))
  have hbase_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseExt :=
    D_th.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
      ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
        (swarmW07SqWide_contDiff.comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff
  let extRaw : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1 - y_D.1‖ < r_1 then D_m_loc.extMap (L_di z) else baseExt z
  have hoverlap : ∀ z : Euc4, r_1 * r_supp_loc ≤ ‖(euc4ToEuc2Prod z).1 - y_D.1‖ →
      D_m_loc.extMap (L_di z) = baseExt z := fun z hz => by
    have hnorm : r_supp_loc ≤ ‖r_1⁻¹ • ((euc4ToEuc2Prod z).1 - y_D.1) - 0‖ := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le),
        inv_mul_eq_div, le_div_iff₀ hr1_pos]; linarith
    dsimp only [L_di]
    rw [hDm_ext_out _ _ hnorm]
    change D_th.extMap (L_d (euc2ProdToEuc4 (r_1⁻¹ • ((euc4ToEuc2Prod z).1 - y_D.1), _))) = baseExt z
    dsimp only [L_d, baseExt]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, mul_inv_cancel₀ hr1_pos.ne', one_smul, add_sub_cancel]
  have hextRaw_out : ∀ z : Euc4, r_1 * r_supp_loc ≤ ‖(euc4ToEuc2Prod z).1 - y_D.1‖ →
      extRaw z = baseExt z := fun z hz => by
    dsimp only [extRaw]; split_ifs
    · exact hoverlap z hz
    · rfl
  have hextRaw_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extRaw := fun z => by
    by_cases hlt : ‖(euc4ToEuc2Prod z).1 - y_D.1‖ < r_1
    · have hU : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - y_D.1‖ < r_1} :=
        isOpen_lt ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm continuous_const
      refine (D_m_loc.contMDiff_extMap.comp hLdi_cd.contMDiff).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hlt] with q hq
      dsimp only [extRaw]; simp only [hq, ↓reduceIte]; rfl
    · have hgt : r_1 * r_supp_loc < ‖(euc4ToEuc2Prod z).1 - y_D.1‖ := by
        nlinarith [not_lt.mp hlt, hr_supp_lt_half, hr1_pos]
      have hU : IsOpen {q : Euc4 | r_1 * r_supp_loc < ‖(euc4ToEuc2Prod q).1 - y_D.1‖} :=
        isOpen_lt continuous_const ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm
      refine hbase_sm.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hgt] with q hq; exact hextRaw_out q hq.le
  have hbase_SH : ∀ p : StandardHandle, baseExt (handleToEuc4 p) = D_th.framing p := fun p => by
    dsimp only [baseExt]; rw [euc4ToEuc2Prod_handleToEuc4,
      swarmW07SqWide_eq_self (by have := norm_le_one_of_closedD2 p.2; nlinarith [norm_nonneg (p.2 : Euc 2)])]
    exact D_th.extMap_eq p
  have hextRaw_in_SH : ∀ p : StandardHandle, (h : ‖(p.1 : Euc 2) - y_D.1‖ < r_1) →
      extRaw (handleToEuc4 p) = D_m_loc.framing
        (⟨r_1⁻¹ • ((p.1 : Euc 2) - y_D.1), mem_closedBall_zero_iff.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, div_le_one hr1_pos]
          exact h.le⟩, p.2) := fun p h => by
    dsimp only [extRaw]; rw [euc4ToEuc2Prod_handleToEuc4]; simp only [h, ↓reduceIte]
    dsimp only [L_di]; rw [euc4ToEuc2Prod_handleToEuc4]
    exact D_m_loc.extMap_eq (⟨r_1⁻¹ • ((p.1 : Euc 2) - y_D.1), _⟩, p.2)
  have hextRaw_out_SH : ∀ p : StandardHandle, r_1 * r_supp_loc ≤ ‖(p.1 : Euc 2) - y_D.1‖ →
      extRaw (handleToEuc4 p) = D_th.framing p := fun p h => by
    rw [hextRaw_out _ (by simpa [euc4ToEuc2Prod_handleToEuc4] using h), hbase_SH]
  have hextRaw_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extRaw (handleToEuc4 p)) ∘ extRaw) (handleToEuc4 p)) := fun p => by
    by_cases hlt : ‖(p.1 : Euc 2) - y_D.1‖ < r_1
    · let q : StandardHandle :=
        (⟨r_1⁻¹ • ((p.1 : Euc 2) - y_D.1), mem_closedBall_zero_iff.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, div_le_one hr1_pos]
          exact hlt.le⟩, p.2)
      have hU : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - y_D.1‖ < r_1} :=
        isOpen_lt ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm continuous_const
      have hev : extRaw =ᶠ[𝓝 (handleToEuc4 p)] D_m_loc.extMap ∘ L_di := by
        filter_upwards [hU.mem_nhds (by simpa [euc4ToEuc2Prod_handleToEuc4] using hlt)] with z hz
        dsimp only [extRaw]; simp only [hz, ↓reduceIte]; rfl
      have hLq : L_di (handleToEuc4 p) = handleToEuc4 q := by
        dsimp only [L_di, handleToEuc4, q]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]
      exact swarmW04D_bij_comp D_m_loc.contMDiff_extMap.contMDiffAt
        (by rw [hLq]; exact hDm_bij q)
        (hLdi_cd.differentiable (by simp) _) (swarmV5Seal_bij_euc4_inv hLdi_cd hLd_cd hLd_rinv _)
    · have hgt : r_1 * r_supp_loc < ‖(p.1 : Euc 2) - y_D.1‖ := by
        nlinarith [not_lt.mp hlt, hr_supp_lt_half, hr1_pos]
      have hU : IsOpen {z : Euc4 | r_1 * r_supp_loc < ‖(euc4ToEuc2Prod z).1 - y_D.1‖ ∧
          ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 3 / 2} :=
        (isOpen_lt continuous_const ((continuous_fst.comp continuous_euc4ToEuc2Prod).sub continuous_const).norm).inter
          (isOpen_lt ((continuous_snd.comp continuous_euc4ToEuc2Prod).norm.pow 2) continuous_const)
      have hpU : handleToEuc4 p ∈ {z : Euc4 | r_1 * r_supp_loc < ‖(euc4ToEuc2Prod z).1 - y_D.1‖ ∧
          ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 3 / 2} := by
        show r_1 * r_supp_loc < _ ∧ _
        rw [euc4ToEuc2Prod_handleToEuc4]
        exact ⟨hgt, by nlinarith [norm_le_one_of_closedD2 p.2, norm_nonneg (p.2 : Euc 2)]⟩
      have hev : extRaw =ᶠ[𝓝 (handleToEuc4 p)] D_th.extMap := by
        filter_upwards [hU.mem_nhds hpU] with z hz
        rw [hextRaw_out z hz.1.le]; dsimp only [baseExt]
        rw [swarmW07SqWide_eq_self hz.2.le, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]; exact hDth_bij p
  have hrng_raw_in : ∀ p : StandardHandle, ‖(p.1 : Euc 2) - y_D.1‖ < r_loc →
      extRaw (handleToEuc4 p) ∈ D.framing '' {q : StandardHandle | ‖(q.1 : Euc 2) - y_D.1‖ < r_loc} := by
    intro p hp
    by_cases hlt : ‖(p.1 : Euc 2) - y_D.1‖ < r_1
    · rw [hextRaw_in_SH p hlt]
      obtain ⟨q, hq⟩ := hDm_rng ⟨_, rfl⟩
      refine ⟨hMap (liftD q), ?_, hq⟩
      change ‖y_D.1 + r_1 • q.1.1 - y_D.1‖ < r_loc
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr1_pos.le]
      dsimp only [r_loc]; nlinarith [norm_le_one_of_closedD2 q.1]
    · rw [hextRaw_out_SH p (by nlinarith [not_lt.mp hlt, hr_supp_lt_half, hr1_pos])]
      exact ⟨hMap p, hp, rfl⟩
  have hrng_raw : Set.range (fun p : StandardHandle => extRaw (handleToEuc4 p)) ⊆ Set.range D.framing := by
    rintro _ ⟨p, rfl⟩
    by_cases hlt : ‖(p.1 : Euc 2) - y_D.1‖ < r_loc
    · obtain ⟨q, _, hq⟩ := hrng_raw_in p hlt; exact ⟨q, hq⟩
    · dsimp only
      rw [hextRaw_out_SH p (by dsimp only [r_loc] at hlt; nlinarith [not_lt.mp hlt, hr_supp_lt_half, hr1_pos]),
        hDth_out p (not_lt.mp hlt)]
      exact ⟨p, rfl⟩
  let D_m : CInfFramedDisc b_D :=
    { framing := ⟨fun p => extRaw (handleToEuc4 p),
        hextRaw_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        have hge : r_loc ≤ ‖(p.1.1 : Euc 2) - y_D.1‖ := by
          have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          have htri : ‖(p.1.1 : Euc 2)‖ ≤ ‖(p.1.1 : Euc 2) - y_D.1‖ + ‖y_D.1‖ := by
            simpa [sub_add_cancel] using norm_add_le ((p.1.1 : Euc 2) - y_D.1) y_D.1
          linarith
        change extRaw (handleToEuc4 p.1) = b_D.map p
        rw [hextRaw_out_SH p.1 (by dsimp only [r_loc] at hge; nlinarith [hge, hr_supp_lt_half, hr1_pos]),
          D_th.agrees_boundary p]
      disjoint_K := D.disjoint_K.mono_left hrng_raw
      locally_injective := fun p => by
        obtain ⟨U, hU, hInj⟩ := locally_inj_of_bijective_fderiv hextRaw_sm.contMDiffAt (hextRaw_bij p)
        exact ⟨handleToEuc4 ⁻¹' U, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU,
          fun p₁ hp₁ p₂ hp₂ hEq => isEmbedding_handleToEuc4.injective (hInj hp₁ hp₂ hEq)⟩
      extMap := extRaw
      contMDiff_extMap := hextRaw_sm
      extMap_eq := fun _ => rfl }
  have hDm_glued_core : D_m.core = D.core := by
    ext x; change extRaw (handleToEuc4 (x, z0)) = D.core x
    by_cases hlt : ‖(x : Euc 2) - y_D.1‖ < r_1
    · rw [hextRaw_in_SH (x, z0) hlt]
      have hc := congrFun (congrArg DFunLike.coe hDm_core)
        ⟨r_1⁻¹ • (x.1 - y_D.1), mem_closedBall_zero_iff.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, div_le_one hr1_pos]
          exact hlt.le⟩
      change D_m_loc.core _ = D.core x
      rw [hc, hDloc_core]; congr 1; apply Subtype.ext
      change y_D.1 + r_1 • (r_1⁻¹ • (x.1 - y_D.1)) = x.1
      rw [smul_smul, mul_inv_cancel₀ hr1_pos.ne', one_smul, add_sub_cancel]
    · rw [hextRaw_out_SH (x, z0) (by nlinarith [not_lt.mp hlt, hr_supp_lt_half, hr1_pos])]
      exact congrFun (congrArg DFunLike.coe hDth_core) x
  -- Step 7: Rescale `T_loc` to `T_sc` centered at `y_D.1` with radius `ρ₀ = r_1 * T_loc.ρ₀`.
  let ρ₀ : ℝ := r_1 * T_loc.ρ₀
  have hρ₀_pos : 0 < ρ₀ := mul_pos hr1_pos T_loc.ρ₀_pos
  have hρ₀_lt_r1 : ρ₀ < r_1 := by nlinarith [hTρ_lt_half, hr1_pos]
  have hρ₀_lt_rloc : ρ₀ < r_loc := by dsimp only [r_loc]; linarith
  have hρ₀_lt_δρ : ρ₀ < δ_ρ := by dsimp only [ρ₀]; nlinarith [hTρ_lt_δρ, hr1_le_q, hr1_pos, T_loc.ρ₀_pos]
  let T_sc : SmoothPipeTubingData D_m g_m :=
    { x₀ := y_D.1
      ρ₀ := ρ₀
      ρ₀_pos := hρ₀_pos
      ball_in_open := fun x hx => by
        rw [OpenD2, mem_ball_zero_iff]
        have hx' : ‖x - y_D.1‖ ≤ ρ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        have htri : ‖x‖ ≤ ‖x - y_D.1‖ + ‖y_D.1‖ := by simpa [sub_add_cancel] using norm_add_le (x - y_D.1) y_D.1
        linarith
      u₀ := T_loc.u₀
      latR := T_loc.latR
      latR_pos := T_loc.latR_pos
      η := T_loc.η
      η_pos := T_loc.η_pos
      η_small := T_loc.η_small
      pipeChart := T_loc.pipeChart
      pipe_scale := T_loc.pipe_scale
      match_disc := fun x w hlo hhi => by
        have hx_r1 : ‖x - y_D.1‖ < r_1 := lt_of_le_of_lt hhi hρ₀_lt_r1
        change extRaw (euc2ProdToEuc4 (x, w)) = _
        dsimp only [extRaw]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp only [hx_r1, ↓reduceIte]
        dsimp only [L_di]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hlo' : 15 / 16 * T_loc.ρ₀ < ‖r_1⁻¹ • (x - y_D.1) - T_loc.x₀‖ := by
          rw [hTx, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le),
            inv_mul_eq_div, lt_div_iff₀ hr1_pos]; dsimp only [ρ₀] at hlo; linarith
        have hhi' : ‖r_1⁻¹ • (x - y_D.1) - T_loc.x₀‖ ≤ T_loc.ρ₀ := by
          rw [hTx, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le),
            inv_mul_eq_div, div_le_iff₀ hr1_pos]; dsimp only [ρ₀] at hhi; linarith
        rw [T_loc.match_disc (r_1⁻¹ • (x - y_D.1)) w hlo' hhi', hTx, sub_zero, smul_smul]
        rw [show T_loc.ρ₀⁻¹ * r_1⁻¹ = ρ₀⁻¹ by dsimp only [ρ₀]; rw [mul_inv, mul_comm]]
      match_dual := fun x w hlo hhi => by
        have hlo' : 1 / 2 * T_loc.ρ₀ ≤ ‖r_1⁻¹ • (x - y_D.1) - T_loc.x₀‖ := by
          rw [hTx, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le),
            inv_mul_eq_div, le_div_iff₀ hr1_pos]; dsimp only [ρ₀] at hlo; linarith
        have hhi' : ‖r_1⁻¹ • (x - y_D.1) - T_loc.x₀‖ < 9 / 16 * T_loc.ρ₀ := by
          rw [hTx, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le),
            inv_mul_eq_div, div_lt_iff₀ hr1_pos]; dsimp only [ρ₀] at hhi; linarith
        have hsc : ρ₀⁻¹ • (x - y_D.1) = T_loc.ρ₀⁻¹ • (r_1⁻¹ • (x - y_D.1) - T_loc.x₀) := by
          rw [hTx, sub_zero, smul_smul]; dsimp only [ρ₀]; rw [mul_inv, mul_comm]
        rw [hsc]; exact T_loc.match_dual (r_1⁻¹ • (x - y_D.1)) w hlo' hhi'
      dual_loc_inj := T_loc.dual_loc_inj }
  let TU : ∀ _ : Unit, SmoothPipeTubingData D_m g_m := fun _ => T_sc
  have hdisjU : SwarmW04CBallsDisjoint TU := fun () () h => (h rfl).elim
  have hηU : ∀ _ : Unit, T_sc.η ≤ swarmW04CEtaTube := fun () => hTη
  let D_new : CInfFramedDisc b_D := swarmW04CMultiTube TU hdisjU hηU
  let c_in : ℝ := 2 / (r_1 * T_loc.ρ₀ ^ 2)
  have hc_pos : 0 < c_in := div_pos (by norm_num) (mul_pos hr1_pos (sq_pos_of_pos T_loc.ρ₀_pos))
  have hc_small : 4 / (c_in * ρ₀) < δ_ρ := by
    have heq : 4 / (c_in * ρ₀) = 2 * T_loc.ρ₀ := by
      dsimp only [c_in, ρ₀]; field_simp [hr1_pos.ne', T_loc.ρ₀_pos.ne']; ring
    rw [heq]; linarith
  have hcore_out : ∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - y_D.1‖ → D_new.core x = D.core x := fun x hx => by
    change (swarmW04CMultiTube TU hdisjU hηU).framing (x, z0) = D.core x
    exact (swarmW04CMultiTube_framing_outside (T := TU) (hdisj := hdisjU) (hη := hηU) (fun () => hx)).trans
      (congrFun (congrArg DFunLike.coe hDm_glued_core) x)
  have htube_eq : ∀ p : StandardHandle, 1 / 2 * ρ₀ ≤ ‖(p.1 : Euc 2) - y_D.1‖ →
      ‖(p.1 : Euc 2) - y_D.1‖ ≤ ρ₀ →
      D_new.framing p = T_loc.pipeChart.scaledEmbed (modelFramedTube4D T_loc.η
        (euc2ProdToEuc4 (ρ₀⁻¹ • ((p.1 : Euc 2) - y_D.1), (p.2 : Euc 2)))) := fun p h1 h2 =>
    swarmW04CMultiTube_framing_tube (T := TU) (hdisj := hdisjU) (hη := hηU) () h1 h2
  have hcore_in_gm : ∀ x : ClosedD2, ‖(x : Euc 2) - y_D.1‖ ≤ 1 / 2 * ρ₀ →
      D_new.core x = g_m.core ⟨swarmW04CSpherePt T_sc x.1,
        sphereReflectTo_mem_sphere T_loc.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ := fun x hx => by
    change D_new.framing (x, z0) = _
    rw [swarmW04CMultiTube_framing_dual (T := TU) (hdisj := hdisjU) (hη := hηU) () hx]
    have hfl0 : swarmW04CFlip (0 : Euc 2) = 0 := by ext j; fin_cases j <;> simp [swarmW04CFlip]
    change g_m.extMap (swarmW04CSpherePt T_sc x.1, swarmW04CFlip 0) = _
    rw [hfl0]; exact g_m.extMap_eq _ z0
  have hcore_in : ∀ x : ClosedD2, ‖(x : Euc 2) - y_D.1‖ ≤ 1 / 2 * ρ₀ →
      D_new.core x = g.core (swarmW12SphereFlipHomeo u_g flip_b
        (swarmW10StereoAtInv u_g (c_in • ((x : Euc 2) - y_D.1)))) := fun x hx => by
    rw [hcore_in_gm x hx, hgm_flip]; congr 1; congr 1; apply Subtype.ext
    change sphereReflectTo T_loc.u₀ (sphereS2HemisphereMinus ((2 * T_loc.latR)⁻¹ • (ρ₀⁻¹ • (x.1 - y_D.1)))) =
      sphereReflectTo u_g (sphereS2HemisphereMinus (c_in • (x.1 - y_D.1)))
    rw [hTu, hTlat, smul_smul]; congr 3
    dsimp only [ρ₀, c_in]; field_simp [hr1_pos.ne', T_loc.ρ₀_pos.ne']; ring
  have htube_mem_and_notF : ∀ x : ClosedD2,
      1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D.1‖ → ‖(x : Euc 2) - y_D.1‖ < ρ₀ →
      D_new.core x ∈ T_loc.pipeChart.imgBall ∧ D_new.core x ∉ Set.range F.core := by
    intro x h1 h2
    have he : D_new.core x = _ := htube_eq (x, z0) h1 h2.le
    have hm := swarmW04C_tube_handle_mem T_sc (q := (x, z0)) h1 h2.le
    refine ⟨?_, ?_⟩
    · rw [he]; exact T_loc.pipeChart.scaledEmbed_subset_imgBall T_loc.pipe_scale.le ⟨_, hm.1, rfl⟩
    · intro hF
      have hA := hPA_F ⟨hF, by rw [he]; exact ⟨_, hm.1, rfl⟩⟩
      rcases hA with ⟨w, ⟨hwA, hw2⟩, hwEq⟩
      rw [he] at hwEq
      have := T_loc.pipeChart.scaledEmbed_injOn T_loc.pipe_scale.le hw2 hm.1 hwEq
      exact hm.2 (this ▸ hwA)
  have hres_u : ∀ x : ClosedD2, ‖(x : Euc 2) - y_D.1‖ < r_1 →
      ClosedD2 := fun x hx => ⟨r_1⁻¹ • (x.1 - y_D.1), mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, div_le_one hr1_pos]
        exact hx.le⟩
  have hsc_inv : ∀ x : Euc 2, ρ₀⁻¹ • (x - y_D.1) = T_loc.ρ₀⁻¹ • (r_1⁻¹ • (x - y_D.1) - 0) := fun x => by
    rw [sub_zero, smul_smul]; dsimp only [ρ₀]; rw [mul_inv, mul_comm]
  refine ⟨D_new, T_loc.pipeChart.imgBall, ρ₀, r_loc, c_in, flip_b,
    hρ₀_pos, hρ₀_lt_rloc, hr1_lt_rmax, hc_pos, hc_small, hρ₀_lt_δρ,
    hImg_sub_F, hImg_disj_C, ?_, ?_, ?_, hcore_out, ?_, hcore_in, ?_, htube_mem_and_notF, ?_, ?_⟩
  · exact swarmW07_multiExt_bijective_fderiv hextRaw_bij (fun () => hgm_bij) TU hdisjU hηU
  · intro p hp
    exact (swarmW04CMultiTube_framing_outside (T := TU) (hdisj := hdisjU) (hη := hηU)
        (fun () => by linarith)).trans <|
      (hextRaw_out_SH p (by dsimp only [r_loc] at hp; nlinarith [hp, hr_supp_lt_half, hr1_pos])).trans
        (hDth_out p hp)
  · intro p hp
    by_cases h1 : ‖(p.1 : Euc 2) - y_D.1‖ ≤ 1 / 2 * ρ₀
    · right
      rw [swarmW04CMultiTube_framing_dual (T := TU) (hdisj := hdisjU) (hη := hηU) () h1]
      exact hgm_rng ⟨(⟨_, swarmW04C_spherePt_mem T_sc _⟩, ⟨_, swarmW04C_flip_mem p.2⟩),
        (g_m.extMap_eq _ _).symm⟩
    · by_cases h2 : ‖(p.1 : Euc 2) - y_D.1‖ ≤ ρ₀
      · left; right
        rw [htube_eq p (le_of_not_ge h1) h2]
        have hm := swarmW04C_tube_handle_mem T_sc (q := p) (le_of_not_ge h1) h2
        exact T_loc.pipeChart.scaledEmbed_subset_imgBall T_loc.pipe_scale.le ⟨_, hm.1, rfl⟩
      · left; left
        rw [swarmW04CMultiTube_framing_outside (T := TU) (fun () => le_of_not_ge h2)]
        exact hrng_raw_in p hp
  · intro x hx_lt hx_gt
    have ho : IsOpen (OpenD2 ∩ {z : Euc 2 | ρ₀ < ‖z - y_D.1‖}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    refine Filter.eventually_of_mem (ho.mem_nhds ⟨mem_ball_zero_iff.mpr hx_lt, hx_gt⟩) fun z hz => ?_
    have hz_cl : z ∈ ClosedD2 := Metric.ball_subset_closedBall hz.1
    rw [discCoreMap4D_eq_core D_new ⟨z, hz_cl⟩, discCoreMap4D_eq_core D ⟨z, hz_cl⟩]
    exact hcore_out ⟨z, hz_cl⟩ hz.2.le
  · intro x hx_lt
    have hball_in : Metric.ball y_D.1 (1 / 2 * ρ₀) ⊆ OpenD2 := fun z hz =>
      T_sc.ball_in_open (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h := Metric.mem_ball.mp hz; rw [dist_eq_norm] at h; linarith)
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_eq_norm]))
      fun z hz => ?_
    have hz_cl : z ∈ ClosedD2 := Metric.ball_subset_closedBall (hball_in hz)
    rw [discCoreMap4D_eq_core D_new ⟨z, hz_cl⟩]
    exact hcore_in ⟨z, hz_cl⟩ (by have h := Metric.mem_ball.mp hz; rw [dist_eq_norm] at h; exact h.le)
  · intro x₁ hx₁ x₂ hx₂ hEq
    have h1r : ‖x₁.1 - y_D.1‖ < r_1 := lt_trans hx₁.2 hρ₀_lt_r1
    have h2r : ‖x₂.1 - y_D.1‖ < r_1 := lt_trans hx₂.2 hρ₀_lt_r1
    have he1 : D_new.core x₁ = _ := htube_eq (x₁, z0) hx₁.1 hx₁.2.le
    have he2 : D_new.core x₂ = _ := htube_eq (x₂, z0) hx₂.1 hx₂.2.le
    rw [he1, he2, hsc_inv x₁.1, hsc_inv x₂.1] at hEq
    have hq := htube_inj
      (x₁ := hres_u x₁ h1r)
      ⟨by change 1 / 2 * T_loc.ρ₀ ≤ ‖r_1⁻¹ • (x₁.1 - y_D.1) - 0‖
          rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, le_div_iff₀ hr1_pos]
          dsimp only [ρ₀] at hx₁; linarith [hx₁.1],
       by change ‖r_1⁻¹ • (x₁.1 - y_D.1) - 0‖ < T_loc.ρ₀
          rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, div_lt_iff₀ hr1_pos]
          dsimp only [ρ₀] at hx₁; linarith [hx₁.2]⟩
      (x₂ := hres_u x₂ h2r)
      ⟨by change 1 / 2 * T_loc.ρ₀ ≤ ‖r_1⁻¹ • (x₂.1 - y_D.1) - 0‖
          rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, le_div_iff₀ hr1_pos]
          dsimp only [ρ₀] at hx₂; linarith [hx₂.1],
       by change ‖r_1⁻¹ • (x₂.1 - y_D.1) - 0‖ < T_loc.ρ₀
          rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, div_lt_iff₀ hr1_pos]
          dsimp only [ρ₀] at hx₂; linarith [hx₂.2]⟩
      hEq
    exact Subtype.ext (sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hr1_pos.ne')
      (congrArg Subtype.val hq)))
  · intro x₁ x₂ h1 h2 hcase hEq
    have h1r : ‖x₁.1 - y_D.1‖ < r_1 := lt_trans h2 hρ₀_lt_r1
    have he1 : D_new.core x₁ = _ := htube_eq (x₁, z0) h1 h2.le
    rcases hcase with hout | hin
    · rw [hcore_out x₂ hout] at hEq
      by_cases h2r : ‖x₂.1 - y_D.1‖ < r_1
      · rw [he1, hsc_inv x₁.1] at hEq
        have hd2 : D.core x₂ = D_loc.core (hres_u x₂ h2r) := by
          rw [hDloc_core]; congr 1; apply Subtype.ext
          change x₂.1 = y_D.1 + r_1 • (r_1⁻¹ • (x₂.1 - y_D.1))
          rw [smul_smul, mul_inv_cancel₀ hr1_pos.ne', one_smul, add_sub_cancel]
        rw [hd2] at hEq
        exact hD_tube_disj (hres_u x₁ h1r) (hres_u x₂ h2r)
          (by change 1 / 2 * T_loc.ρ₀ ≤ ‖r_1⁻¹ • (x₁.1 - y_D.1) - 0‖
              rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, le_div_iff₀ hr1_pos]
              dsimp only [ρ₀] at h1; linarith)
          (by change ‖r_1⁻¹ • (x₁.1 - y_D.1) - 0‖ < T_loc.ρ₀
              rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, div_lt_iff₀ hr1_pos]
              dsimp only [ρ₀] at h2; linarith)
          (by change T_loc.ρ₀ ≤ ‖r_1⁻¹ • (x₂.1 - y_D.1) - 0‖
              rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, le_div_iff₀ hr1_pos]
              dsimp only [ρ₀] at hout; linarith)
          hEq
      · exact Set.disjoint_left.mp hImg_disj_Dout (htube_mem_and_notF x₁ h1 h2).1
          ⟨x₂, not_lt.mp h2r, hEq.symm⟩
    · have h2r : ‖x₂.1 - y_D.1‖ < r_1 := lt_trans hin (by linarith)
      rw [he1, hsc_inv x₁.1, hcore_in_gm x₂ hin.le] at hEq
      have hsp_eq : swarmW04CSpherePt T_sc x₂.1 = swarmW04CSpherePt T_loc (hres_u x₂ h2r).1 := by
        change sphereReflectTo T_loc.u₀ (sphereS2HemisphereMinus ((2 * T_loc.latR)⁻¹ • (ρ₀⁻¹ • (x₂.1 - y_D.1)))) =
          sphereReflectTo T_loc.u₀ (sphereS2HemisphereMinus ((2 * T_loc.latR)⁻¹ • (T_loc.ρ₀⁻¹ • (r_1⁻¹ • (x₂.1 - y_D.1) - T_loc.x₀))))
        rw [hTx, hsc_inv x₂.1]
      exact hg_tube_disj (hres_u x₁ h1r) (hres_u x₂ h2r)
        (by change 1 / 2 * T_loc.ρ₀ ≤ ‖r_1⁻¹ • (x₁.1 - y_D.1) - 0‖
            rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, le_div_iff₀ hr1_pos]
            dsimp only [ρ₀] at h1; linarith)
        (by change ‖r_1⁻¹ • (x₁.1 - y_D.1) - 0‖ < T_loc.ρ₀
            rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, div_lt_iff₀ hr1_pos]
            dsimp only [ρ₀] at h2; linarith)
        (by change ‖r_1⁻¹ • (x₂.1 - y_D.1) - 0‖ < 1 / 2 * T_loc.ρ₀
            rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1_pos.le), inv_mul_eq_div, div_lt_iff₀ hr1_pos]
            dsimp only [ρ₀] at hin; linarith)
        (by convert hEq using 2; exact Subtype.ext hsp_eq.symm)

end ConfinedPipeStep

/-! ## Section 3: Global M3.1 + M3.2 Clean Piped Caps Package (`swarmV5Seal_exists_clean_piped_caps`) -/

section GlobalPipedCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Global clean piped-caps package on `#66`'s frozen `(fb, pre, m2)`, exporting all M3.1
3-zone core/framing descriptions, local `discCoreMap4D` `=ᶠ`, tube injectivity & disjointness,
positive-`x₀` distinct constant symmetric-sphere pushoff offsets, pole proximity, arbitrary closed
segment avoidance `K_seg`, and literal M3.2 `D_cap_whitney_clear`. -/
structure SwarmV5SealPipedCapsData
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2Core fb pre)
    (K_seg : fb.B.S3.S.κ → Bool → Set (Euc 2))
    (δ_off δ_pole δ_ρ : fb.B.S3.S.κ → ℝ) where
  mW : fb.B.S3.S.κ → ℕ
  off : ∀ l, Fin (mW l) → ClosedD2
  off_x0_pos : ∀ l i, 0 < ((off l i).1 : Euc 2) 0
  off_x1_zero : ∀ l i, ((off l i).1 : Euc 2) 1 = 0
  off_pos : ∀ l i, 0 < ‖(off l i : Euc 2)‖
  off_lt : ∀ l i, ‖(off l i : Euc 2)‖ < δ_off l
  off_le_quarter : ∀ l i, ‖(off l i : Euc 2)‖ ≤ 1 / 4
  off_inj : ∀ l, Function.Injective (off l)
  u_g : ∀ l, Fin (mW l) → SphereS2
  u_g_close : ∀ l i, dist (u_g l i) symHitPole < δ_pole l
  nCap : fb.B.S3.S.κ → Bool → ℕ
  x_hit : ∀ k b, Fin (nCap k b) → ClosedD2
  y_hit : ∀ k b, Fin (nCap k b) → ClosedD2
  l_hit : ∀ k b, Fin (nCap k b) → fb.B.S3.S.κ
  i_hit : ∀ k b (j : Fin (nCap k b)), Fin (mW (l_hit k b j))
  hit_eq : ∀ k b j, swarmV5FinalUCore fb k b (x_hit k b j) = (m2.W' (l_hit k b j)).core (y_hit k b j)
  hit_cover : ∀ k l b x y, swarmV5FinalUCore fb k b x = (m2.W' l).core y →
    ∃ j : Fin (nCap k b), x_hit k b j = x ∧ l_hit k b j = l ∧ y_hit k b j = y
  li_inj : ∀ {k₁ k₂ b₁ b₂ j₁ j₂}, l_hit k₁ b₁ j₁ = l_hit k₂ b₂ j₂ →
    (i_hit k₁ b₁ j₁).1 = (i_hit k₂ b₂ j₂).1 →
    (k₁, b₁, x_hit k₁ b₁ j₁) = (k₂, b₂, x_hit k₂ b₂ j₂)
  x_hit_inj : ∀ k b, Function.Injective (x_hit k b)
  ρ₀ : ∀ k b, Fin (nCap k b) → ℝ
  r_loc : ∀ k b, Fin (nCap k b) → ℝ
  c_in : ∀ k b, Fin (nCap k b) → ℝ
  flip_b : ∀ k b, Fin (nCap k b) → Bool
  ρ₀_pos : ∀ k b j, 0 < ρ₀ k b j
  ρ₀_lt_rloc : ∀ k b j, ρ₀ k b j < r_loc k b j
  c_in_pos : ∀ k b j, 0 < c_in k b j
  seam_small : ∀ k b j, 4 / (c_in k b j * ρ₀ k b j) < δ_ρ (l_hit k b j)
  ρ₀_lt_δρ : ∀ k b j, ρ₀ k b j < δ_ρ (l_hit k b j)
  rloc_lt_half : ∀ k b j, ‖(x_hit k b j : Euc 2)‖ + r_loc k b j < 1 / 2
  rloc_pw_disj : ∀ k b, Pairwise (fun j₁ j₂ =>
    Disjoint (Metric.closedBall (x_hit k b j₁ : Euc 2) (r_loc k b j₁))
      (Metric.closedBall (x_hit k b j₂ : Euc 2) (r_loc k b j₂)))
  rloc_disj_K : ∀ k b j, Disjoint (Metric.closedBall (x_hit k b j : Euc 2) (r_loc k b j)) (K_seg k b)
  D_cap : ∀ k (b : Bool), CInfFramedDisc (preparedWeakenBoundary
    (if b then (fb.B.S3.pkg.lift k).model.toThickened.basisB
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)
     else (fb.B.S3.pkg.lift k).model.toThickened.basisA
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle fb.B.S3.S))
  D_cap_bij : ∀ k b (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_cap k b).extMap (handleToEuc4 p)) ∘ (D_cap k b).extMap) (handleToEuc4 p))
  D_cap_outer_eq : ∀ k b (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D_cap k b).framing p = (swarmV5SealUCapDisc fb k b).framing p
  pipeImg : ∀ k b, Fin (nCap k b) → Set M
  pipeImg_sub_W' : ∀ k b j, pipeImg k b j ⊆ Set.range (m2.W' (l_hit k b j)).framing
  pipeImg_pw_disj : ∀ {k₁ k₂ b₁ b₂ j₁ j₂},
    (k₁, b₁, x_hit k₁ b₁ j₁) ≠ (k₂, b₂, x_hit k₂ b₂ j₂) →
    Disjoint (pipeImg k₁ b₁ j₁) (pipeImg k₂ b₂ j₂)
  pipeImg_avoid_bodyPunc : ∀ k b j m, Disjoint (pipeImg k b j)
    ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)
  pipeImg_avoid_collar : ∀ k b j m,
    Disjoint (pipeImg k b j) (Set.range (fb.B.S3.S.outerCollar m).collarMap)
  pipeImg_avoid_outer_meridian : ∀ k b j m b',
    Disjoint (pipeImg k b j)
      (fb.B.S3.pkg.rawMeridianFraming m b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  D_cap_inner_framing_cases : ∀ k b (p : StandardHandle), ‖(p.1 : Euc 2)‖ < 1 / 2 →
    (D_cap k b).framing p ∈ (swarmV5SealUCapDisc fb k b).framing ''
      {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 1 / 2} ∨
    (∃ j : Fin (nCap k b), (D_cap k b).framing p ∈ pipeImg k b j) ∨
    (∃ j : Fin (nCap k b), (D_cap k b).framing p ∈ Set.range (m2.sym (l_hit k b j)).sphere.framing)
  D_cap_whitney_clear : ∀ k b,
    Disjoint (Set.range (D_cap k b).framing) (⋃ l, Set.range (m2.W' l).core)
  D_cap_core_outer : ∀ k b (x : ClosedD2),
    (∀ j : Fin (nCap k b), ρ₀ k b j ≤ ‖(x : Euc 2) - (x_hit k b j).1‖) →
    (D_cap k b).core x = swarmV5FinalUCore fb k b x
  D_cap_map_outer_ev : ∀ k b (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (∀ j : Fin (nCap k b), ρ₀ k b j < ‖(x : Euc 2) - (x_hit k b j).1‖) →
    discCoreMap4D (D_cap k b) =ᶠ[𝓝 x.1] discCoreMap4D (swarmV5SealUCapDisc fb k b)
  D_cap_core_inner : ∀ k b (j : Fin (nCap k b)) (x : ClosedD2),
    ‖(x : Euc 2) - (x_hit k b j).1‖ ≤ 1 / 2 * ρ₀ k b j →
    (D_cap k b).core x = (m2.sym (l_hit k b j)).sphere.parallelPushoff
      (off (l_hit k b j) (i_hit k b j))
      (swarmW12SphereFlipHomeo (u_g (l_hit k b j) (i_hit k b j)) (flip_b k b j)
        (swarmW10StereoAtInv (u_g (l_hit k b j) (i_hit k b j))
          (c_in k b j • ((x : Euc 2) - (x_hit k b j).1))))
  D_cap_map_inner_ev : ∀ k b (j : Fin (nCap k b)) (x : ClosedD2),
    ‖(x : Euc 2) - (x_hit k b j).1‖ < 1 / 2 * ρ₀ k b j →
    discCoreMap4D (D_cap k b) =ᶠ[𝓝 x.1] fun z : Euc 2 =>
      (m2.sym (l_hit k b j)).sphere.extMap
        ((swarmW12SphereFlipHomeo (u_g (l_hit k b j) (i_hit k b j)) (flip_b k b j)
          (swarmW10StereoAtInv (u_g (l_hit k b j) (i_hit k b j))
            (c_in k b j • (z - (x_hit k b j).1)))).1,
         (off (l_hit k b j) (i_hit k b j) : Euc 2))
  D_cap_tube_mem : ∀ k b (j : Fin (nCap k b)) (x : ClosedD2),
    1 / 2 * ρ₀ k b j ≤ ‖(x : Euc 2) - (x_hit k b j).1‖ →
    ‖(x : Euc 2) - (x_hit k b j).1‖ < ρ₀ k b j →
    (D_cap k b).core x ∈ pipeImg k b j
  D_cap_tube_disj : ∀ k₁ k₂ b₁ b₂ (j₁ : Fin (nCap k₁ b₁)) (x₁ x₂ : ClosedD2),
    1 / 2 * ρ₀ k₁ b₁ j₁ ≤ ‖(x₁ : Euc 2) - (x_hit k₁ b₁ j₁).1‖ →
    ‖(x₁ : Euc 2) - (x_hit k₁ b₁ j₁).1‖ < ρ₀ k₁ b₁ j₁ →
    (k₁, b₁, x₁) ≠ (k₂, b₂, x₂) →
    (D_cap k₁ b₁).core x₁ ≠ (D_cap k₂ b₂).core x₂

set_option maxHeartbeats 4000000 in
/-- **Unconditional M3.1 + M3.2 Clean Piped Caps Builder (`swarmV5Seal_exists_clean_piped_caps`)**:
Given any `fb : SwarmV5FinalBase`, `pre : SwarmV5FinalM1Pre fb`, `m2 : SwarmV5FinalM2 fb pre`,
closed sets `K_seg k b ⊆ Euc 2` avoiding all `U_{k,b} ∩ W'` hits, and arbitrary positive
tolerances `δ_off, δ_pole, δ_ρ : κ → ℝ`, constructs a complete `SwarmV5SealPipedCapsData`. -/
theorem swarmV5Seal_exists_clean_piped_caps
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2Core fb pre)
    (K_seg : fb.B.S3.S.κ → Bool → Set (Euc 2))
    (hK_cl : ∀ k b, IsClosed (K_seg k b))
    (hK_avoid : ∀ k l b x y, swarmV5FinalUCore fb k b x = (m2.W' l).core y → x.1 ∉ K_seg k b)
    (δ_off δ_pole δ_ρ : fb.B.S3.S.κ → ℝ)
    (hδ_off : ∀ l, 0 < δ_off l) (hδ_pole : ∀ l, 0 < δ_pole l) (hδ_ρ : ∀ l, 0 < δ_ρ l) :
    Nonempty (SwarmV5SealPipedCapsData fb pre m2 K_seg δ_off δ_pole δ_ρ) := by
  classical
  let κ := fb.B.S3.S.κ
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  -- Step 1: Global hit index `H_all` with finite `W'`-fibers (`H_onW l ≃ Fin (mW l)`) and
  -- finite cap-fibers (`H_onCap k b ≃ Fin (nCap k b)`).
  let H_all : Type :=
    {h : (κ × Bool) × κ × ClosedD2 × ClosedD2 //
      swarmV5FinalUCore fb h.1.1 h.1.2 h.2.2.1 = (m2.W' h.2.1).core h.2.2.2}
  have hsub_tr : ∀ k (b : Bool), Set.range (swarmV5FinalUCore fb k b) ⊆
      (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.U.meridianA_tubed k).framing ∪
        Set.range (fb.U.meridianB_tubed k).framing := by
    rintro k b _ ⟨x, rfl⟩; cases b
    · exact Or.inl (Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    · exact Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hOnW_fin : ∀ l : κ, Finite {h : H_all // h.1.2.1 = l} := fun l => by
    let K_l : Set κ := {k | (Set.range (m2.W' l).core ∩
      ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.U.meridianA_tubed k).framing ∪
        Set.range (fb.U.meridianB_tubed k).framing)).Nonempty}
    have hKl : K_l.Finite :=
      swarmV5Seal_lf_finite_inter_compact fb.U.transverse_lf (isCompact_range (m2.W' l).core.continuous)
    let S_l : Set ((κ × Bool) × κ × ClosedD2 × ClosedD2) :=
      ⋃ k ∈ K_l, ⋃ b : Bool,
        (fun p : ClosedD2 × ClosedD2 => ((k, b), l, p.1, p.2)) ''
          {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = (m2.W' l).core p.2}
    have hSl_fin : S_l.Finite :=
      hKl.biUnion fun k _ => Set.finite_iUnion fun b => (swarmV5Seal_cap_W'_hits_finite m2 k l b).image _
    have _ : Finite S_l := hSl_fin.to_subtype
    refine Finite.of_injective (f := fun h : {h : H_all // h.1.2.1 = l} => (⟨h.1.1, ?_⟩ : S_l)) ?_
    · rcases h with ⟨⟨⟨⟨k, b⟩, l', x, y⟩, hEq⟩, hl'⟩
      dsimp only at hl' hEq; subst hl'
      exact Set.mem_iUnion₂.mpr ⟨k, ⟨(m2.W' l').core y, ⟨y, rfl⟩, hsub_tr k b ⟨x, hEq⟩⟩,
        Set.mem_iUnion.mpr ⟨b, ⟨(x, y), hEq, rfl⟩⟩⟩
    · intro a c hab
      exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : S_l → _) hab))
  have hOnCap_fin : ∀ k b, Finite {h : H_all // h.1.1 = (k, b)} := fun k b => by
    let L_kb : Set κ := {l | (Set.range (swarmV5FinalUCore fb k b) ∩ Set.range (m2.W' l).framing).Nonempty}
    have hLkb : L_kb.Finite :=
      swarmV5Seal_lf_finite_inter_compact m2.hW'_lf (isCompact_range (swarmV5FinalUCore fb k b).continuous)
    let S_kb : Set ((κ × Bool) × κ × ClosedD2 × ClosedD2) :=
      ⋃ l ∈ L_kb,
        (fun p : ClosedD2 × ClosedD2 => ((k, b), l, p.1, p.2)) ''
          {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = (m2.W' l).core p.2}
    have hSkb_fin : S_kb.Finite :=
      hLkb.biUnion fun l _ => (swarmV5Seal_cap_W'_hits_finite m2 k l b).image _
    have _ : Finite S_kb := hSkb_fin.to_subtype
    refine Finite.of_injective (f := fun h : {h : H_all // h.1.1 = (k, b)} => (⟨h.1.1, ?_⟩ : S_kb)) ?_
    · rcases h with ⟨⟨⟨⟨k', b'⟩, l, x, y⟩, hEq⟩, hkb⟩
      dsimp only at hkb hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
      exact Set.mem_iUnion₂.mpr ⟨l, ⟨swarmV5FinalUCore fb k' b' x, ⟨x, rfl⟩,
        (m2.W' l).range_core_subset ⟨y, hEq.symm⟩⟩, ⟨(x, y), hEq, rfl⟩⟩
    · intro a c hab
      exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : S_kb → _) hab))
  let mW : κ → ℕ := fun l => Nat.card {h : H_all // h.1.2.1 = l}
  let eW : ∀ l, {h : H_all // h.1.2.1 = l} ≃ Fin (mW l) := fun l =>
    letI := hOnW_fin l; Finite.equivFin _
  let nCap : κ → Bool → ℕ := fun k b => Nat.card {h : H_all // h.1.1 = (k, b)}
  let eC : ∀ k b, {h : H_all // h.1.1 = (k, b)} ≃ Fin (nCap k b) := fun k b =>
    letI := hOnCap_fin k b; Finite.equivFin _
  -- Uniqueness of `y` on `H_onW l` (via `W'_avoid_U_segs`) and `x` on `H_onCap k b` (via `cap_avoid_W'_dp`).
  have hH_y_inj : ∀ {l} (a b : {h : H_all // h.1.2.1 = l}), a.1.1.2.2.2 = b.1.1.2.2.2 → a = b := by
    intro l a b hy
    rcases a with ⟨⟨⟨⟨k₁, b₁⟩, l₁, x₁, y₁⟩, hEq₁⟩, hl₁⟩
    rcases b with ⟨⟨⟨⟨k₂, b₂⟩, l₂, x₂, y₂⟩, hEq₂⟩, hl₂⟩
    dsimp only at hl₁ hl₂ hy
    subst hl₁; subst hl₂; subst hy
    have hkbx : (k₁, b₁, x₁) = (k₂, b₂, x₂) := by
      by_contra hne
      have hseg := swarmV5Seal_finalU_dp_mem_segSet fb hne (hEq₁.trans hEq₂.symm)
      exact m2.W'_avoid_U_segs k₁ _ b₁ x₁ hseg ⟨y₁, hEq₁.symm⟩
    injection hkbx with hk hbx; injection hbx with hb hx; subst hk; subst hb; subst hx; rfl
  have hH_x_inj : ∀ {k b} (a c : {h : H_all // h.1.1 = (k, b)}), a.1.1.2.2.1 = c.1.1.2.2.1 → a = c := by
    intro k b a c hx
    rcases a with ⟨⟨⟨⟨k₁, b₁⟩, l₁, x₁, y₁⟩, hEq₁⟩, hkb₁⟩
    rcases c with ⟨⟨⟨⟨k₂, b₂⟩, l₂, x₂, y₂⟩, hEq₂⟩, hkb₂⟩
    dsimp only at hkb₁ hkb₂ hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb₂
    subst hx
    have hly : (l₁, y₁) = (l₂, y₂) := by
      by_contra hne
      exact m2.cap_avoid_W'_dp _ _ x₁ l₁ l₂ y₁ y₂ hne (hEq₁.symm.trans hEq₂) hEq₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hly; rfl
  -- Step 2: Per-`l` double-point set `Z_W l`, body embedded disc `D_body l`, positive-`x₀`
  -- distinct offsets `off l i`, unique near hits `(y'_l i, u_g l i)`, and pairwise-disjoint ellipses `Φ l i`.
  let Z_W (l : κ) : Set (Euc 2) :=
    {y : Euc 2 | ∃ y' : ClosedD2, y'.1 = y ∧ ∃ (l' : κ) (z : ClosedD2),
      (l, y') ≠ (l', z) ∧ (m2.W' l).core y' = (m2.W' l').core z}
  have hZW_fin : ∀ l, (Z_W l).Finite := fun l => swarmV5Seal_W'_dp_finite m2 l
  have hPerW : ∀ l : κ,
      ∃ (D_body : EmbeddedDisc2D) (off : Fin (mW l) → ClosedD2) (y' : Fin (mW l) → ClosedD2)
        (u_g : Fin (mW l) → SphereS2) (Φ : Fin (mW l) → (Euc 2 ≃ₜ Euc 2))
        (xs xe : Fin (mW l) → Euc 2),
        (∀ x : ClosedD2, ‖(x : Euc 2)‖ < 7 / 16 →
          (m2.W' l).core x ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
            Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing → x.1 ∈ D_body.disc) ∧
        (∀ i, 0 < ((off i).1 : Euc 2) 0 ∧ ((off i).1 : Euc 2) 1 = 0 ∧
          0 < ‖(off i : Euc 2)‖ ∧ ‖(off i : Euc 2)‖ < δ_off l ∧ ‖(off i : Euc 2)‖ ≤ 1 / 4) ∧
        Function.Injective off ∧
        (∀ i, (m2.W' l).core (y' i) = (m2.sym l).sphere.parallelPushoff (off i) (u_g i) ∧
          dist (u_g i) symHitPole < δ_pole l ∧
          manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
            (fun u => (m2.sym l).sphere.extMap (sphereLocalParam4D (u_g i) u, (off i : Euc 2)))
            (y' i).1 (sphereLocalCoord4D (u_g i)) ≠ 0 ∧
          (∀ (x : ClosedD2) (u : SphereS2),
            (m2.W' l).core x = (m2.sym l).sphere.parallelPushoff (off i) u → x = y' i ∧ u = u_g i)) ∧
        (∀ i, ContDiff ℝ ∞ (Φ i) ∧ ContDiff ℝ ∞ (Φ i).symm) ∧
        (∀ i, xs i ∈ OpenD2 ∧ xe i ∈ OpenD2 ∧ xs i ≠ xe i) ∧
        (∀ i, Φ i (xs i) = (((eW l).symm i).1.1.2.2.2 : Euc 2) ∧ Φ i (xe i) = (y' i).1) ∧
        (∀ i, Φ i '' ClosedD2 ⊆ Metric.ball (0 : Euc 2) (7 / 16)) ∧
        (∀ i, Disjoint (Φ i '' ClosedD2) (Z_W l)) ∧
        (∀ i, Disjoint (Φ i '' ClosedD2) D_body.disc) ∧
        Pairwise (fun i j => Disjoint (Φ i '' ClosedD2) (Φ j '' ClosedD2)) := by
    intro l
    obtain ⟨x_sym', hxsym_eq, hxsym_tr, hxsym_uniq⟩ := m2.sym_hit_unique l
    have hxsym_lt : ‖(x_sym' : Euc 2)‖ < 7 / 16 := swarmV5Seal_xsym_lt_band m2 l hxsym_eq
    obtain ⟨D_body, hDb_sub, hDb_cov, hDb_avoid, hDb_eq⟩ :=
      swarmV5Seal_exists_body_embeddedDisc_core fb pre m2 l hxsym_eq
    let a : Fin (mW l) → Euc 2 := fun i => (((eW l).symm i).1.1.2.2.2 : Euc 2)
    have ha_inj : Function.Injective a := fun i j hij =>
      (eW l).symm.injective (hH_y_inj _ _ (Subtype.ext hij))
    have ha_mem : ∀ i, a i ∈ Metric.ball (0 : Euc 2) (7 / 16) ∧ a i ∉ Z_W l ∧ a i ∉ D_body.disc := by
      intro i
      rcases hx : (eW l).symm i with ⟨⟨⟨⟨k, b⟩, l', x, y⟩, hEq⟩, hl'⟩
      dsimp only at hl'; subst hl'
      have hai : a i = y.1 := by dsimp only [a]; rw [hx]
      rw [hai]
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_ball_zero_iff, ← fb.bandStart_eq l']
        exact m2.cap_whitney_hit_lt_band k l' b x y hEq
      · rintro ⟨y', hy', l₂, z, hne, hW⟩
        have hyy : y' = y := Subtype.ext hy'; rw [hyy] at hne hW
        exact m2.cap_avoid_W'_dp k b x l' l₂ y z hne hW hEq
      · intro hdb
        obtain ⟨hWeq, hWin⟩ := hDb_eq y hdb
        have hmemU : (fb.B.S3.S.whitney l').core y ∈
            Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) := by
          refine ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
          cases b <;> exact hEq.trans hWeq
        exact Set.disjoint_left.mp (fb.U_avoid_whitney_in_chart k l' b) hmemU ⟨⟨y, rfl⟩, hWin⟩
    have ha_ne_sym : ∀ i, a i ≠ x_sym'.1 := fun i h => by
      rcases hx : (eW l).symm i with ⟨⟨⟨⟨k, b⟩, l', x, y⟩, hEq⟩, hl'⟩
      dsimp only at hl'; subst hl'
      have hy : y = x_sym' := Subtype.ext (by dsimp only [a] at h; rwa [hx] at h)
      subst hy; exact pre.U_cap_avoid_sym_q k l' b x (hEq.trans hxsym_eq)
    have hxsym_notZ : x_sym'.1 ∉ Z_W l := by
      rintro ⟨y', hy', l', z, hne, hW⟩
      have hyy : y' = x_sym' := Subtype.ext hy'; subst hyy
      by_cases hll : l = l'
      · subst hll
        have h1 := (hxsym_uniq symHitPole z (((m2.sym l).hit_eq).trans (hxsym_eq.symm.trans hW))).2
        exact hne (by subst h1; rfl)
      · exact Set.disjoint_left.mp (m2.sym_off_diag l l' hll)
          ((m2.sym l).sphere.range_core_subset ⟨symHitPole, rfl⟩)
          ⟨z, hW.symm.trans (hxsym_eq.trans (m2.sym l).hit_eq.symm)⟩
    obtain ⟨δ_inj, ε_inj, hδ_inj_pos, hε_inj_pos, _, hinj_sym⟩ :=
      sphere_framing_uniform_local_inj (m2.sym l).sphere
    have hDb_cl : IsClosed D_body.disc :=
      ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
        (D_body.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).isClosed
    have hd_Db_pos : 0 < Metric.infDist x_sym'.1 D_body.disc :=
      (hDb_cl.notMem_iff_infDist_pos ⟨D_body.φ 0, ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩).mp hDb_avoid
    let _ : Fintype (Z_W l) := (hZW_fin l).fintype
    let base_δ : ℝ := min (min (7 / 16 - ‖x_sym'.1‖) (Metric.infDist x_sym'.1 D_body.disc)) (min (δ_pole l) (δ_inj / 2))
    have hbase_pos : 0 < base_δ :=
      lt_min (lt_min (by linarith) hd_Db_pos) (lt_min (hδ_pole l) (half_pos hδ_inj_pos))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le_b, hδ₁_le_Z⟩ := swarmV5Seal_finset_fold_min_pos base_δ
      (fun z : Z_W l => dist x_sym'.1 z.1) hbase_pos
      (fun z => dist_pos.mpr fun h => hxsym_notZ (h ▸ z.2))
    obtain ⟨δ_pt, hδpt_pos, hδpt_le_1, hδpt_le_a⟩ := swarmV5Seal_finset_fold_min_pos δ₁
      (fun i : Fin (mW l) => dist x_sym'.1 (a i)) hδ₁_pos
      (fun i => dist_pos.mpr (Ne.symm (ha_ne_sym i)))
    have hdiag : (m2.W' l).core x_sym' = (m2.sym l).sphere.core symHitPole :=
      hxsym_eq.trans (m2.sym l).hit_eq.symm
    have htr_loc : manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
        (sphereLocalCoreMap4D (m2.sym l).sphere symHitPole)
        x_sym'.1 (sphereLocalCoord4D symHitPole) ≠ 0 := by
      have hEq_at : swarmV5SphereCoreAt (m2.sym l).sphere symHitPole 0 =
          discCoreMap4D (m2.W' l) x_sym'.1 := by
        rw [swarmV5Seal_sphereCoreAt_eq_core, discCoreMap4D_eq_core]; exact hdiag.symm
      have hEq_loc : sphereLocalCoreMap4D (m2.sym l).sphere symHitPole (sphereLocalCoord4D symHitPole) =
          discCoreMap4D (m2.W' l) x_sym'.1 := by
        rw [swarmV5Seal_sphereLocalCoreMap_eq_core, discCoreMap4D_eq_core]; exact hdiag.symm
      rw [manifoldTransverseSign4D_swap P.orient hEq_loc,
        ← swarmV5Seal_sphereCoreAt_transverseSign_ne_zero_iff,
        ← manifoldTransverseSign4D_swap P.orient hEq_at]
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_at.symm).mpr hxsym_tr
    obtain ⟨ε_st, hεst_pos, hεst_le, hst_spec⟩ :=
      swarmW12_disc_sphere_constPushoff_unique_near P.orient
        (swarmV5SealWeakenDisc (swarmW05_K_subset_obstacle fb.B.S3.S) (m2.W' l)) (m2.sym l).sphere
        (m2.sym l).regular
        ((m2.sym_avoid_collar l l).mono_right (swarmV5Seal_bW_subset_collar fb l))
        hdiag (fun x u h => let p := hxsym_uniq u x h.symm; ⟨p.2, p.1⟩) htr_loc hδpt_pos
    let ε_use : ℝ := min (min ε_st (δ_off l)) (min ε_inj (1 / 4))
    have hεu_pos : 0 < ε_use := lt_min (lt_min hεst_pos (hδ_off l)) (lt_min hε_inj_pos (by norm_num))
    let tVal : Fin (mW l) → ℝ := fun i => ((i.1 : ℝ) + 1) / (2 * ((mW l : ℝ) + 1)) * ε_use
    have htVal_pos : ∀ i, 0 < tVal i := fun i => by dsimp only [tVal]; positivity
    have htVal_lt : ∀ i, tVal i < ε_use := fun i => by
      dsimp only [tVal]
      have hlt : (i.1 : ℝ) + 1 < 2 * ((mW l : ℝ) + 1) := by
        have : (i.1 : ℝ) < (mW l : ℝ) := Nat.cast_lt.mpr i.2; linarith
      have hfrac : ((i.1 : ℝ) + 1) / (2 * ((mW l : ℝ) + 1)) < 1 :=
        (div_lt_one (by positivity)).mpr hlt
      nlinarith
    have hnorm_t : ∀ i, ‖(WithLp.toLp 2 ![tVal i, 0] : Euc 2)‖ = tVal i := fun i => by
      have hsq : ‖(WithLp.toLp 2 ![tVal i, 0] : Euc 2)‖ ^ 2 = tVal i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![tVal i, 0] : Euc 2), htVal_pos i]
    let off : Fin (mW l) → ClosedD2 := fun i =>
      ⟨WithLp.toLp 2 ![tVal i, 0], mem_closedBall_zero_iff.mpr <| by
        rw [hnorm_t i]
        exact (htVal_lt i).le.trans ((min_le_right _ _).trans (min_le_right _ _)) |>.trans (by norm_num)⟩
    have hoff_props : ∀ i, 0 < ((off i).1 : Euc 2) 0 ∧ ((off i).1 : Euc 2) 1 = 0 ∧
        0 < ‖(off i : Euc 2)‖ ∧ ‖(off i : Euc 2)‖ < δ_off l ∧ ‖(off i : Euc 2)‖ ≤ 1 / 4 := fun i => by
      refine ⟨htVal_pos i, rfl, by rw [show ‖(off i : Euc 2)‖ = tVal i from hnorm_t i]; exact htVal_pos i, ?_, ?_⟩
      · rw [show ‖(off i : Euc 2)‖ = tVal i from hnorm_t i]
        exact lt_of_lt_of_le (htVal_lt i) ((min_le_left _ _).trans (min_le_right _ _))
      · rw [show ‖(off i : Euc 2)‖ = tVal i from hnorm_t i]
        exact (htVal_lt i).le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hoff_inj : Function.Injective off := fun i j hij => by
      have h0 : tVal i = tVal j := congrArg (fun q : ClosedD2 => q.1 0) hij
      dsimp only [tVal] at h0
      have h1 := mul_right_cancel₀ hεu_pos.ne' h0
      have h2 := (div_left_inj' (by positivity : (2 * ((mW l : ℝ) + 1)) ≠ 0)).mp h1
      exact Fin.ext (Nat.cast_injective (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
    choose y' u_g hy'_eq hy'_dist hug_dist hy'_tr hy'_uniq using fun i : Fin (mW l) =>
      hst_spec (off i) (by
        rw [show ‖(off i : Euc 2)‖ = tVal i from hnorm_t i]
        exact lt_of_lt_of_le (htVal_lt i) ((min_le_left _ _).trans (min_le_left _ _)))
    have hb_inj : Function.Injective (fun i => (y' i).1) := fun i j hij => by
      by_contra hne
      have hfeq : (m2.sym l).sphere.extMap ((u_g i).1, (off i).1) =
          (m2.sym l).sphere.extMap ((u_g j).1, (off j).1) := by
        rw [(m2.sym l).sphere.extMap_eq, (m2.sym l).sphere.extMap_eq]
        exact (hy'_eq i).symm.trans ((congrArg (m2.W' l).core (Subtype.ext hij)).trans (hy'_eq j))
      have hdu : ‖(u_g i : Euc 3) - (u_g j : Euc 3)‖ < δ_inj := by
        change dist (u_g i) (u_g j) < δ_inj
        have h1 : dist (u_g i) symHitPole < δ_inj / 2 :=
          lt_of_lt_of_le (hug_dist i) (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_right _ _))))
        have h2 : dist (u_g j) symHitPole < δ_inj / 2 :=
          lt_of_lt_of_le (hug_dist j) (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_right _ _))))
        calc dist (u_g i) (u_g j) ≤ dist (u_g i) symHitPole + dist symHitPole (u_g j) := dist_triangle _ _ _
          _ = dist (u_g i) symHitPole + dist (u_g j) symHitPole := by rw [dist_comm symHitPole]
          _ < δ_inj := by linarith
      have ho_lt : ∀ k : Fin (mW l), ‖(off k : Euc 2)‖ < ε_inj := fun k => by
        rw [show ‖(off k : Euc 2)‖ = tVal k from hnorm_t k]
        exact lt_of_lt_of_le (htVal_lt k) ((min_le_right _ _).trans (min_le_left _ _))
      exact hinj_sym (u_g i) (u_g j) (off i).1 (off j).1 hdu (ho_lt i) (ho_lt j)
        (Or.inr fun h => hne (hoff_inj (Subtype.ext h))) hfeq
    have hb_mem : ∀ i, (y' i).1 ∈ Metric.ball (0 : Euc 2) (7 / 16) ∧
        (y' i).1 ∉ Z_W l ∧ (y' i).1 ∉ D_body.disc := fun i => by
      have hd : dist (y' i).1 x_sym'.1 < δ_pt := hy'_dist i
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_ball_zero_iff]
        have h1 : dist (y' i).1 x_sym'.1 < 7 / 16 - ‖x_sym'.1‖ :=
          lt_of_lt_of_le hd (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_left _ _).trans (min_le_left _ _))))
        have htri : ‖(y' i).1‖ ≤ ‖(y' i).1 - x_sym'.1‖ + ‖x_sym'.1‖ := by
          simpa [sub_add_cancel] using norm_add_le ((y' i).1 - x_sym'.1) x_sym'.1
        rw [dist_eq_norm] at h1; linarith
      · intro hz
        have h1 : δ_pt ≤ dist x_sym'.1 (y' i).1 := hδpt_le_1.trans (hδ₁_le_Z ⟨(y' i).1, hz⟩)
        rw [dist_comm] at hd; linarith
      · intro hdb
        have h1 : dist (y' i).1 x_sym'.1 < Metric.infDist x_sym'.1 D_body.disc :=
          lt_of_lt_of_le hd (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_left _ _).trans (min_le_right _ _))))
        have h2 := Metric.infDist_le_dist_of_mem hdb (x := x_sym'.1)
        rw [dist_comm] at h1; linarith
    have hab_disj : ∀ i j, a i ≠ (y' j).1 := fun i j hEq => by
      have h1 : δ_pt ≤ dist x_sym'.1 (a i) := hδpt_le_a i
      have h2 : dist (y' j).1 x_sym'.1 < δ_pt := hy'_dist j
      rw [hEq, dist_comm] at h1; linarith
    obtain ⟨Φ, xs, xe, hΦ_cd, hxse, hΦ_ends, hΦ_ball, hΦ_Z, hΦ_Db, hΦ_pw⟩ :=
      swarmV5Seal_exists_disjoint_arc_ellipses (show (0 : ℝ) < 7 / 16 by norm_num)
        (hZW_fin l) D_body hDb_sub (mW l) a (fun i => (y' i).1) ha_mem hb_mem ha_inj hb_inj hab_disj
    refine ⟨D_body, off, y', u_g, Φ, xs, xe, hDb_cov, hoff_props, hoff_inj, fun i => ⟨hy'_eq i,
      lt_of_lt_of_le (hug_dist i) (hδpt_le_1.trans (hδ₁_le_b.trans ((min_le_right _ _).trans (min_le_left _ _)))),
      hy'_tr i, hy'_uniq i⟩, hΦ_cd, hxse, hΦ_ends, hΦ_ball, hΦ_Z, hΦ_Db, hΦ_pw⟩
  choose D_body off y' u_g Φ xs xe hDb_cov hoff_props hoff_inj hPush_spec
    hΦ_cd hxse hΦ_ends hΦ_ball hΦ_Z hΦ_Db hΦ_pw using hPerW
  -- Step 3: Build constant pushoff spheres `gPush l i` and global Voronoi open sets `V h` (`h : H_all`).
  let gPush : ∀ l, Fin (mW l) → CInfFramedSphere M K := fun l i =>
    swarmW12ConstPushoffSphere (m2.sym l).sphere (off l i) (show (0 : ℝ) < 1 / 4 by norm_num)
      (by linarith [(hoff_props l i).2.2.2.2])
  let A_arc : H_all → Set M := fun h =>
    let l := h.1.2.1
    let i := eW l ⟨h, rfl⟩
    discCoreMap4D (m2.W' l) '' (Φ l i '' ClosedD2)
  have hA_sub_W : ∀ h : H_all, A_arc h ⊆ Set.range (m2.W' h.1.2.1).core := by
    rintro h _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hlt : ‖Φ h.1.2.1 (eW h.1.2.1 ⟨h, rfl⟩) u‖ < 7 / 16 :=
      mem_ball_zero_iff.mp (hΦ_ball h.1.2.1 (eW h.1.2.1 ⟨h, rfl⟩) ⟨u, hu, rfl⟩)
    let x : ClosedD2 := ⟨Φ h.1.2.1 (eW h.1.2.1 ⟨h, rfl⟩) u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    exact ⟨x, (discCoreMap4D_eq_core _ x).symm⟩
  have hA_ne : ∀ h : H_all, (A_arc h).Nonempty := fun h =>
    ⟨discCoreMap4D (m2.W' h.1.2.1) (Φ h.1.2.1 (eW h.1.2.1 ⟨h, rfl⟩) 0),
      ⟨_, ⟨0, mem_closedBall_self zero_le_one, rfl⟩, rfl⟩⟩
  have hA_cpt : ∀ h : H_all, IsCompact (A_arc h) := fun h =>
    ((isCompact_closedBall (0 : Euc 2) 1).image (hΦ_cd h.1.2.1 _).1.continuous).image
      (swarmW03_contMDiff_discCoreMap4D (m2.W' h.1.2.1)).continuous
  have hA_lf : LocallyFinite A_arc :=
    (swarmV5Seal_lf_reindex m2.hW'_lf (fun h : H_all => h.1.2.1) fun l => by
      have _ := hOnW_fin l
      exact Set.finite_coe_iff.mp (Finite.of_injective
        (fun x : (fun h : H_all => h.1.2.1) ⁻¹' {l} => (⟨x.1, Set.mem_singleton_iff.mp x.2⟩ : {h : H_all // h.1.2.1 = l}))
        fun a b hab => Subtype.ext (congrArg Subtype.val hab))).subset fun h =>
      (hA_sub_W h).trans (m2.W' h.1.2.1).range_core_subset
  have hA_pw : Pairwise (fun h₁ h₂ : H_all => Disjoint (A_arc h₁) (A_arc h₂)) := by
    intro h₁ h₂ hne; rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    let l₁ := h₁.1.2.1; let l₂ := h₂.1.2.1
    let i₁ := eW l₁ ⟨h₁, rfl⟩; let i₂ := eW l₂ ⟨h₂, rfl⟩
    have hx1_cl : x₁ ∈ ClosedD2 :=
      mem_closedBall_zero_iff.mpr (by have := mem_ball_zero_iff.mp (hΦ_ball l₁ i₁ hx₁); linarith)
    have hx2_cl : x₂ ∈ ClosedD2 :=
      mem_closedBall_zero_iff.mpr (by have := mem_ball_zero_iff.mp (hΦ_ball l₂ i₂ hx₂); linarith)
    have hcore : (m2.W' l₁).core ⟨x₁, hx1_cl⟩ = (m2.W' l₂).core ⟨x₂, hx2_cl⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq.symm
    by_cases hll : l₁ = l₂
    · have hi_ne : i₁ ≠ (eW l₁ ⟨h₂, hll.symm⟩) := fun h =>
        hne (congrArg Subtype.val ((eW l₁).injective h))
      have hdisj : Disjoint (Φ l₁ i₁ '' ClosedD2) (Φ l₁ (eW l₁ ⟨h₂, hll.symm⟩) '' ClosedD2) :=
        hΦ_pw l₁ hi_ne
      have hx2' : x₂ ∈ Φ l₁ (eW l₁ ⟨h₂, hll.symm⟩) '' ClosedD2 := by
        have hEqSet : ∀ (a b : κ) (hab : b = a) (hb : h₂.1.2.1 = b),
            Φ b (eW b ⟨h₂, hb⟩) '' ClosedD2 = Φ a (eW a ⟨h₂, hb.trans hab⟩) '' ClosedD2 := by
          rintro a _ rfl _; rfl
        rw [← hEqSet l₁ l₂ hll.symm rfl]; exact hx₂
      have hx_ne : x₁ ≠ x₂ := fun h => Set.disjoint_left.mp hdisj hx₁ (h ▸ hx2')
      exact Set.disjoint_left.mp (hΦ_Z l₁ i₁) hx₁
        ⟨⟨x₁, hx1_cl⟩, rfl, l₂, ⟨x₂, hx2_cl⟩, fun h => hx_ne (congrArg (fun q : κ × ClosedD2 => q.2.1) h), hcore⟩
    · exact Set.disjoint_left.mp (hΦ_Z l₁ i₁) hx₁
        ⟨⟨x₁, hx1_cl⟩, rfl, l₂, ⟨x₂, hx2_cl⟩, fun h => hll (congrArg (fun q : κ × ClosedD2 => q.1) h), hcore⟩
  obtain ⟨V, hVo, hAV, hV_pw⟩ := swarmV5Seal_voronoi_open_sep A_arc hA_ne hA_cpt hA_lf hA_pw
  -- Step 4: Global closed obstacle sets for `C_avoid` and `W_cl`.
  have hBP_cl : IsClosed (⋃ m : κ, (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing) :=
    (fb.B.S3.pkg.CC.locally_finite.subset fun m => fb.B.S3.pkg.body_and_puncture_subset_imgBall m).isClosed_iUnion
      fun m => ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  have hCol_cl : IsClosed (⋃ m : κ, Set.range (fb.B.S3.S.outerCollar m).collarMap) :=
    fb.B.S3.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (fb.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hOutMer_cl : IsClosed (⋃ mb : κ × Bool,
      fb.B.S3.pkg.rawMeridianFraming mb.1 mb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun mb : κ × Bool =>
        fb.B.S3.pkg.rawMeridianFraming mb.1 mb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
      (swarmV5Seal_lf_reindex fb.B.S3.pkg.CC.locally_finite Prod.fst fun k =>
        ((Set.finite_singleton (k, false)).union (Set.finite_singleton (k, true))).subset
          fun ⟨l, b⟩ hl => by cases hl; cases b <;> simp).subset fun mb =>
        (Set.image_subset_range _ _).trans (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall mb.1 mb.2)
    exact hlf.isClosed_iUnion fun mb =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (fb.B.S3.pkg.rawMeridianFraming mb.1 mb.2).continuous).isClosed
  have hW_cl : IsClosed (⋃ l : κ, Set.range (m2.W' l).core) :=
    (m2.hW'_lf.subset fun l => (m2.W' l).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (m2.W' l).core.continuous).isClosed
  -- Step 5: Cap-indexed hit projections.
  let hCap : ∀ k b, Fin (nCap k b) → H_all := fun k b j => ((eC k b).symm j).1
  let x_hit : ∀ k b, Fin (nCap k b) → ClosedD2 := fun k b j => (hCap k b j).1.2.2.1
  let y_hit : ∀ k b, Fin (nCap k b) → ClosedD2 := fun k b j => (hCap k b j).1.2.2.2
  let l_hit : ∀ k b, Fin (nCap k b) → κ := fun k b j => (hCap k b j).1.2.1
  let i_hit : ∀ k b (j : Fin (nCap k b)), Fin (mW (l_hit k b j)) :=
    fun k b j => eW (l_hit k b j) ⟨hCap k b j, rfl⟩
  have hHit_eq : ∀ k b j, swarmV5FinalUCore fb k b (x_hit k b j) = (m2.W' (l_hit k b j)).core (y_hit k b j) := by
    intro k b j
    have hkb : (hCap k b j).1.1 = (k, b) := ((eC k b).symm j).2
    have hEq := (hCap k b j).2
    change swarmV5FinalUCore fb (hCap k b j).1.1.1 (hCap k b j).1.1.2 (x_hit k b j) = _ at hEq
    rw [congrArg Prod.fst hkb, congrArg Prod.snd hkb] at hEq; exact hEq
  have hxhit_inj : ∀ k b, Function.Injective (x_hit k b) := fun k b j₁ j₂ h =>
    (eC k b).symm.injective (hH_x_inj _ _ h)
  have hli_inj : ∀ {k₁ k₂ b₁ b₂ j₁ j₂}, l_hit k₁ b₁ j₁ = l_hit k₂ b₂ j₂ →
      (i_hit k₁ b₁ j₁).1 = (i_hit k₂ b₂ j₂).1 →
      (k₁, b₁, x_hit k₁ b₁ j₁) = (k₂, b₂, x_hit k₂ b₂ j₂) := by
    intro k₁ k₂ b₁ b₂ j₁ j₂ hl hi
    have hEq_h : hCap k₁ b₁ j₁ = hCap k₂ b₂ j₂ := by
      let a₁ : {h : H_all // h.1.2.1 = l_hit k₁ b₁ j₁} := ⟨hCap k₁ b₁ j₁, rfl⟩
      let a₂ : {h : H_all // h.1.2.1 = l_hit k₁ b₁ j₁} := ⟨hCap k₂ b₂ j₂, hl.symm⟩
      have he : eW (l_hit k₁ b₁ j₁) a₁ = eW (l_hit k₁ b₁ j₁) a₂ := by
        apply Fin.ext
        have hcast : (eW (l_hit k₁ b₁ j₁) a₂).1 = (i_hit k₂ b₂ j₂).1 := by
          have hgen : ∀ (a b : κ) (hab : b = a) (hb : (hCap k₂ b₂ j₂).1.2.1 = b),
              (eW a ⟨hCap k₂ b₂ j₂, hb.trans hab⟩).1 = (eW b ⟨hCap k₂ b₂ j₂, hb⟩).1 := by
            rintro a _ rfl _; rfl
          exact hgen (l_hit k₁ b₁ j₁) (l_hit k₂ b₂ j₂) hl.symm rfl
        rw [hcast]; exact hi
      exact congrArg Subtype.val ((eW _).injective he)
    have hkb1 : (hCap k₁ b₁ j₁).1.1 = (k₁, b₁) := ((eC k₁ b₁).symm j₁).2
    have hkb2 : (hCap k₂ b₂ j₂).1.1 = (k₂, b₂) := ((eC k₂ b₂).symm j₂).2
    have hkb : (k₁, b₁) = (k₂, b₂) := hkb1.symm.trans ((congrArg (fun h : H_all => h.1.1) hEq_h).trans hkb2)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
    exact congrArg (fun x => (k₁, b₁, x)) (congrArg (fun h : H_all => h.1.2.2.1) hEq_h)
  -- Step 6: Per-cap sequential piping induction (`m ≤ nCap k b`) + final central fiber thinning.
  have hPerCap : ∀ k (b : Bool),
      ∃ (D_cap : CInfFramedDisc (preparedWeakenBoundary
          (if b then (fb.B.S3.pkg.lift k).model.toThickened.basisB
              ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)
           else (fb.B.S3.pkg.lift k).model.toThickened.basisA
              ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
          (swarmW05_K_subset_obstacle fb.B.S3.S)))
        (pipeImg : Fin (nCap k b) → Set M)
        (ρ₀ r_loc c_in : Fin (nCap k b) → ℝ)
        (flip_b : Fin (nCap k b) → Bool),
        (∀ j, 0 < ρ₀ j ∧ ρ₀ j < r_loc j ∧ 0 < c_in j ∧
          4 / (c_in j * ρ₀ j) < δ_ρ (l_hit k b j) ∧ ρ₀ j < δ_ρ (l_hit k b j) ∧
          ‖(x_hit k b j : Euc 2)‖ + r_loc j < 1 / 2 ∧
          Disjoint (Metric.closedBall (x_hit k b j : Euc 2) (r_loc j)) (K_seg k b)) ∧
        Pairwise (fun j₁ j₂ =>
          Disjoint (Metric.closedBall (x_hit k b j₁ : Euc 2) (r_loc j₁))
            (Metric.closedBall (x_hit k b j₂ : Euc 2) (r_loc j₂))) ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D_cap.extMap (handleToEuc4 p)) ∘ D_cap.extMap) (handleToEuc4 p))) ∧
        (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
          D_cap.framing p = (swarmV5SealUCapDisc fb k b).framing p) ∧
        (∀ j, pipeImg j ⊆ Set.range (m2.W' (l_hit k b j)).framing ∧
          pipeImg j ⊆ V (hCap k b j) ∧
          (∀ m, Disjoint (pipeImg j) ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
            Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)) ∧
          (∀ m, Disjoint (pipeImg j) (Set.range (fb.B.S3.S.outerCollar m).collarMap)) ∧
          (∀ m b', Disjoint (pipeImg j)
            (fb.B.S3.pkg.rawMeridianFraming m b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) ∧
          (∀ m b', (m, b') ≠ (k, b) → Disjoint (pipeImg j) (Set.range (swarmV5FinalUCore fb m b'))) ∧
          (∀ m, m ≠ l_hit k b j → Disjoint (pipeImg j) (Set.range (m2.sym m).sphere.framing)) ∧
          (∀ i', i' ≠ i_hit k b j → Disjoint (pipeImg j) (Set.range (gPush (l_hit k b j) i').core))) ∧
        (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ < 1 / 2 →
          D_cap.framing p ∈ (swarmV5SealUCapDisc fb k b).framing ''
            {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 1 / 2} ∨
          (∃ j, D_cap.framing p ∈ pipeImg j) ∨
          (∃ j, D_cap.framing p ∈ Set.range (m2.sym (l_hit k b j)).sphere.framing)) ∧
        Disjoint (Set.range D_cap.framing) (⋃ l, Set.range (m2.W' l).core) ∧
        (∀ x : ClosedD2, (∀ j, ρ₀ j ≤ ‖(x : Euc 2) - (x_hit k b j).1‖) →
          D_cap.core x = swarmV5FinalUCore fb k b x) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2)‖ < 1 → (∀ j, ρ₀ j < ‖(x : Euc 2) - (x_hit k b j).1‖) →
          discCoreMap4D D_cap =ᶠ[𝓝 x.1] discCoreMap4D (swarmV5SealUCapDisc fb k b)) ∧
        (∀ j (x : ClosedD2), ‖(x : Euc 2) - (x_hit k b j).1‖ ≤ 1 / 2 * ρ₀ j →
          D_cap.core x = (m2.sym (l_hit k b j)).sphere.parallelPushoff
            (off (l_hit k b j) (i_hit k b j))
            (swarmW12SphereFlipHomeo (u_g (l_hit k b j) (i_hit k b j)) (flip_b j)
              (swarmW10StereoAtInv (u_g (l_hit k b j) (i_hit k b j))
                (c_in j • ((x : Euc 2) - (x_hit k b j).1))))) ∧
        (∀ j (x : ClosedD2), ‖(x : Euc 2) - (x_hit k b j).1‖ < 1 / 2 * ρ₀ j →
          discCoreMap4D D_cap =ᶠ[𝓝 x.1] fun z : Euc 2 =>
            (m2.sym (l_hit k b j)).sphere.extMap
              ((swarmW12SphereFlipHomeo (u_g (l_hit k b j) (i_hit k b j)) (flip_b j)
                (swarmW10StereoAtInv (u_g (l_hit k b j) (i_hit k b j))
                  (c_in j • (z - (x_hit k b j).1)))).1,
               (off (l_hit k b j) (i_hit k b j) : Euc 2))) ∧
        (∀ j (x : ClosedD2), 1 / 2 * ρ₀ j ≤ ‖(x : Euc 2) - (x_hit k b j).1‖ →
          ‖(x : Euc 2) - (x_hit k b j).1‖ < ρ₀ j → D_cap.core x ∈ pipeImg j) ∧
        (∀ j (x₁ x₂ : ClosedD2),
          1 / 2 * ρ₀ j ≤ ‖(x₁ : Euc 2) - (x_hit k b j).1‖ →
          ‖(x₁ : Euc 2) - (x_hit k b j).1‖ < ρ₀ j →
          x₁ ≠ x₂ → D_cap.core x₁ ≠ D_cap.core x₂) := by
    intro k b
    let Udisc := swarmV5SealUCapDisc fb k b
    -- Pre-choose pairwise-disjoint radius budgets `r_bud j` strictly inside `ball 0 (1/2) \ K_seg k b`.
    let r_bud : Fin (nCap k b) → ℝ := fun j =>
      let d_half := 1 / 2 - ‖(x_hit k b j : Euc 2)‖
      let d_K := if (K_seg k b).Nonempty then Metric.infDist (x_hit k b j : Euc 2) (K_seg k b) else 1
      let b0 := min d_half d_K
      Finset.univ.fold min b0 (fun j' : Fin (nCap k b) =>
        if j' = j then b0 else dist (x_hit k b j : Euc 2) (x_hit k b j' : Euc 2) / 3)
    have hrbud_pos : ∀ j, 0 < r_bud j := fun j => by
      dsimp only [r_bud]
      have hd_h : 0 < 1 / 2 - ‖(x_hit k b j : Euc 2)‖ := by
        linarith [m2.cap_whitney_hit_lt_half k (l_hit k b j) b (x_hit k b j) (y_hit k b j) (hHit_eq k b j)]
      have hd_K : 0 < if (K_seg k b).Nonempty then Metric.infDist (x_hit k b j : Euc 2) (K_seg k b) else 1 := by
        split_ifs with hne
        · exact ((hK_cl k b).notMem_iff_infDist_pos hne).mp (hK_avoid _ _ _ _ _ (hHit_eq k b j))
        · exact zero_lt_one
      refine swarmV5Seal_fold_min_pos_val _ _ _ (lt_min hd_h hd_K) fun j' _ => ?_
      by_cases h : j' = j
      · simp only [h, ↓reduceIte]; exact lt_min hd_h hd_K
      · simp only [h, ↓reduceIte]
        exact div_pos (dist_pos.mpr fun heq => h (hxhit_inj k b (Subtype.ext heq)).symm) (by norm_num)
    have hrbud_half : ∀ j, ‖(x_hit k b j : Euc 2)‖ + r_bud j ≤ 1 / 2 := fun j => by
      have hle : r_bud j ≤ min (1 / 2 - ‖(x_hit k b j : Euc 2)‖)
          (if (K_seg k b).Nonempty then Metric.infDist (x_hit k b j : Euc 2) (K_seg k b) else 1) :=
        swarmV5Seal_fold_min_le_init _ _ _
      have : r_bud j ≤ 1 / 2 - ‖(x_hit k b j : Euc 2)‖ := hle.trans (min_le_left _ _)
      linarith
    have hrbud_K : ∀ j {r' : ℝ}, r' < r_bud j →
        Disjoint (Metric.closedBall (x_hit k b j : Euc 2) r') (K_seg k b) := by
      intro j r' hr'
      rw [Set.disjoint_left]; intro z hz hzK
      have hne : (K_seg k b).Nonempty := ⟨z, hzK⟩
      have hle : r_bud j ≤ Metric.infDist (x_hit k b j : Euc 2) (K_seg k b) := by
        have h1 : r_bud j ≤ min (1 / 2 - ‖(x_hit k b j : Euc 2)‖)
            (if (K_seg k b).Nonempty then Metric.infDist (x_hit k b j : Euc 2) (K_seg k b) else 1) :=
          swarmV5Seal_fold_min_le_init _ _ _
        simpa [hne] using h1.trans (min_le_right _ _)
      have hd : dist (x_hit k b j : Euc 2) z ≤ r' := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp hz
      have hi := Metric.infDist_le_dist_of_mem hzK (x := (x_hit k b j : Euc 2))
      linarith
    have hrbud_pw : ∀ {j₁ j₂ : Fin (nCap k b)}, j₁ ≠ j₂ →
        r_bud j₁ + r_bud j₂ < dist (x_hit k b j₁ : Euc 2) (x_hit k b j₂ : Euc 2) := by
      intro j₁ j₂ hne
      have hle : ∀ (a c : Fin (nCap k b)), a ≠ c →
          r_bud a ≤ dist (x_hit k b a : Euc 2) (x_hit k b c : Euc 2) / 3 := fun a c hac => by
        have hspec := swarmV5Seal_fold_min_le_mem Finset.univ
          (min (1 / 2 - ‖(x_hit k b a : Euc 2)‖)
            (if (K_seg k b).Nonempty then Metric.infDist (x_hit k b a : Euc 2) (K_seg k b) else 1))
          (fun j' : Fin (nCap k b) =>
            if j' = a then min (1 / 2 - ‖(x_hit k b a : Euc 2)‖)
              (if (K_seg k b).Nonempty then Metric.infDist (x_hit k b a : Euc 2) (K_seg k b) else 1)
            else dist (x_hit k b a : Euc 2) (x_hit k b j' : Euc 2) / 3)
          (Finset.mem_univ c)
        simpa [r_bud, hac.symm] using hspec
      have h1 := hle j₁ j₂ hne
      have h2 := hle j₂ j₁ hne.symm
      rw [dist_comm] at h2
      have hdp : 0 < dist (x_hit k b j₁ : Euc 2) (x_hit k b j₂ : Euc 2) :=
        dist_pos.mpr fun heq => hne (hxhit_inj k b (Subtype.ext heq))
      linarith
    -- Closed union of all other `UCore`s.
    have hOtherU_cl : IsClosed (⋃ mb : {mb : κ × Bool // mb ≠ (k, b)},
        Set.range (swarmV5FinalUCore fb mb.1.1 mb.1.2)) := by
      have hlf : LocallyFinite (fun mb : {mb : κ × Bool // mb ≠ (k, b)} =>
          Set.range (swarmV5FinalUCore fb mb.1.1 mb.1.2)) :=
        (swarmV5Seal_lf_reindex fb.U.transverse_lf (fun mb => mb.1.1) fun k' =>
          ((Set.finite_singleton (k', false)).union (Set.finite_singleton (k', true))).preimage
            Subtype.val_injective.injOn |>.subset fun mb hmb => by
              rcases mb with ⟨⟨m₁, b₁⟩, _⟩
              have hm : m₁ = k' := hmb
              subst hm; cases b₁ <;> simp).subset fun mb => hsub_tr _ _
      exact hlf.isClosed_iUnion fun mb => (isCompact_range (swarmV5FinalUCore fb mb.1.1 mb.1.2).continuous).isClosed
    -- Sequential induction on `m ≤ nCap k b`.
    have hind : ∀ (m : ℕ) (hm : m ≤ nCap k b),
        let idx : Fin m → Fin (nCap k b) := fun s => ⟨s.1, lt_of_lt_of_le s.2 hm⟩
        ∃ (D_m : CInfFramedDisc (preparedWeakenBoundary
            (if b then (fb.B.S3.pkg.lift k).model.toThickened.basisB
                ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm)
             else (fb.B.S3.pkg.lift k).model.toThickened.basisA
                ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
            (swarmW05_K_subset_obstacle fb.B.S3.S)))
          (pImg : Fin m → Set M) (ρ rL cI : Fin m → ℝ) (fl : Fin m → Bool),
          (∀ s, 0 < ρ s ∧ ρ s < rL s ∧ rL s < r_bud (idx s) ∧ 0 < cI s ∧
            4 / (cI s * ρ s) < δ_ρ (l_hit k b (idx s)) ∧ ρ s < δ_ρ (l_hit k b (idx s))) ∧
          (∀ p, Function.Bijective
            (fderiv ℝ (chartAt Euc4 (D_m.extMap (handleToEuc4 p)) ∘ D_m.extMap) (handleToEuc4 p))) ∧
          (∀ p, (∀ s, rL s ≤ ‖(p.1 : Euc 2) - (x_hit k b (idx s)).1‖) →
            D_m.framing p = Udisc.framing p) ∧
          (∀ p, ‖(p.1 : Euc 2)‖ < 1 / 2 →
            D_m.framing p ∈ Udisc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 1 / 2} ∨
            (∃ s, D_m.framing p ∈ pImg s) ∨
            (∃ s, D_m.framing p ∈ Set.range (m2.sym (l_hit k b (idx s))).sphere.framing)) ∧
          (∀ s, pImg s ⊆ Set.range (m2.W' (l_hit k b (idx s))).framing ∧
            pImg s ⊆ V (hCap k b (idx s)) ∧
            (∀ m', Disjoint (pImg s) ((fb.B.S3.pkg.lift m').model.toThickened.thickening ∪
              Set.range (fb.B.S3.pkg.lift m').punctureCap.disc.framing)) ∧
            (∀ m', Disjoint (pImg s) (Set.range (fb.B.S3.S.outerCollar m').collarMap)) ∧
            (∀ m' b', Disjoint (pImg s)
              (fb.B.S3.pkg.rawMeridianFraming m' b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) ∧
            (∀ m' b', (m', b') ≠ (k, b) → Disjoint (pImg s) (Set.range (swarmV5FinalUCore fb m' b'))) ∧
            (∀ m', m' ≠ l_hit k b (idx s) → Disjoint (pImg s) (Set.range (m2.sym m').sphere.framing)) ∧
            (∀ i', i' ≠ i_hit k b (idx s) → Disjoint (pImg s) (Set.range (gPush (l_hit k b (idx s)) i').core)) ∧
            (∀ m', m' ≠ l_hit k b (idx s) → Disjoint (pImg s) (Set.range (m2.W' m').core))) ∧
          (∀ x : ClosedD2, (∀ s, ρ s ≤ ‖(x : Euc 2) - (x_hit k b (idx s)).1‖) →
            D_m.core x = swarmV5FinalUCore fb k b x) ∧
          (∀ x : ClosedD2, ‖(x : Euc 2)‖ < 1 → (∀ s, ρ s < ‖(x : Euc 2) - (x_hit k b (idx s)).1‖) →
            discCoreMap4D D_m =ᶠ[𝓝 x.1] discCoreMap4D Udisc) ∧
          (∀ s (x : ClosedD2), ‖(x : Euc 2) - (x_hit k b (idx s)).1‖ ≤ 1 / 2 * ρ s →
            D_m.core x = (gPush (l_hit k b (idx s)) (i_hit k b (idx s))).core
              (swarmW12SphereFlipHomeo (u_g (l_hit k b (idx s)) (i_hit k b (idx s))) (fl s)
                (swarmW10StereoAtInv (u_g (l_hit k b (idx s)) (i_hit k b (idx s)))
                  (cI s • ((x : Euc 2) - (x_hit k b (idx s)).1))))) ∧
          (∀ s (x : ClosedD2), ‖(x : Euc 2) - (x_hit k b (idx s)).1‖ < 1 / 2 * ρ s →
            discCoreMap4D D_m =ᶠ[𝓝 x.1] fun z : Euc 2 =>
              (gPush (l_hit k b (idx s)) (i_hit k b (idx s))).core
                (swarmW12SphereFlipHomeo (u_g (l_hit k b (idx s)) (i_hit k b (idx s))) (fl s)
                  (swarmW10StereoAtInv (u_g (l_hit k b (idx s)) (i_hit k b (idx s)))
                    (cI s • (z - (x_hit k b (idx s)).1))))) ∧
          (∀ s (x : ClosedD2), 1 / 2 * ρ s ≤ ‖(x : Euc 2) - (x_hit k b (idx s)).1‖ →
            ‖(x : Euc 2) - (x_hit k b (idx s)).1‖ < ρ s →
            D_m.core x ∈ pImg s ∧ D_m.core x ∉ Set.range (m2.W' (l_hit k b (idx s))).core) ∧
          (∀ s (x₁ x₂ : ClosedD2),
            1 / 2 * ρ s ≤ ‖(x₁ : Euc 2) - (x_hit k b (idx s)).1‖ →
            ‖(x₁ : Euc 2) - (x_hit k b (idx s)).1‖ < ρ s →
            x₁ ≠ x₂ → D_m.core x₁ ≠ D_m.core x₂) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨Udisc, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
          fun s => s.elim0, swarmV5SealUCapDisc_bij fb k b, fun _ _ => rfl,
          fun p hp => Or.inl ⟨p, hp, rfl⟩, fun s => s.elim0,
          fun x _ => by rw [swarmV5SealUCapDisc_core],
          fun _ _ _ => Filter.EventuallyEq.rfl,
          fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
      | succ m ih =>
        intro hm
        let idx : Fin (m + 1) → Fin (nCap k b) := fun s => ⟨s.1, lt_of_lt_of_le s.2 hm⟩
        let jL : Fin (nCap k b) := ⟨m, hm⟩
        let hL : H_all := hCap k b jL
        let lL : κ := l_hit k b jL
        let iL : Fin (mW lL) := i_hit k b jL
        obtain ⟨D_p, pImg_p, ρ_p, rL_p, cI_p, fl_p,
            hpar_p, hbij_p, hout_p, hinc_p, hpImg_p,
            hcout_p, hmev_p, hcin_p, hmin_p, htmem_p, htdisj_p⟩ := ih (Nat.le_of_succ_le hm)
        have hsep_prev : ∀ s : Fin m,
            rL_p s + r_bud jL < dist (x_hit k b ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_succ_le hm)⟩ : Euc 2)
              (x_hit k b jL : Euc 2) := fun s => by
          have hne : (⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_succ_le hm)⟩ : Fin (nCap k b)) ≠ jL :=
            fun h => Nat.ne_of_lt s.2 (congrArg Fin.val h)
          linarith [(hpar_p s).2.2.1, hrbud_pw hne]
        have hxL_out_prev : ∀ s : Fin m,
            rL_p s < ‖(x_hit k b jL : Euc 2) - (x_hit k b ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_succ_le hm)⟩).1‖ := by
          intro s; rw [← dist_eq_norm, dist_comm]; linarith [hsep_prev s, hrbud_pos jL]
        -- Build closed `C_big` and compact `C_avoid := Set.range (m2.W' lL).framing ∩ C_big`.
        have hOtherSym_cl : IsClosed (⋃ m' : {m' : κ // m' ≠ lL}, Set.range (m2.sym m'.1).sphere.framing) :=
          ((pre.env_lf.subset m2.sym_framing_sub_env).comp_injective Subtype.val_injective).isClosed_iUnion
            fun m' => (isCompact_range (m2.sym m'.1).sphere.framing.continuous).isClosed
        have hOtherG_cl : IsClosed (⋃ i' : {i' : Fin (mW lL) // i' ≠ iL}, Set.range (gPush lL i'.1).core) :=
          isClosed_iUnion_of_finite fun i' => (isCompact_range (gPush lL i'.1).core.continuous).isClosed
        have hOtherW_cl : IsClosed (⋃ m' : {m' : κ // m' ≠ lL}, Set.range (m2.W' m'.1).core) :=
          ((m2.hW'_lf.subset fun m' => (m2.W' m').range_core_subset).comp_injective
            Subtype.val_injective).isClosed_iUnion fun m' =>
            (isCompact_range (m2.W' m'.1).core.continuous).isClosed
        let C_big : Set M :=
          (V hL)ᶜ ∪
          (⋃ m' : κ, (fb.B.S3.pkg.lift m').model.toThickened.thickening ∪
            Set.range (fb.B.S3.pkg.lift m').punctureCap.disc.framing) ∪
          (⋃ m' : κ, Set.range (fb.B.S3.S.outerCollar m').collarMap) ∪
          (⋃ mb : κ × Bool, fb.B.S3.pkg.rawMeridianFraming mb.1 mb.2 ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
          (⋃ mb : {mb : κ × Bool // mb ≠ (k, b)}, Set.range (swarmV5FinalUCore fb mb.1.1 mb.1.2)) ∪
          (⋃ m' : {m' : κ // m' ≠ lL}, Set.range (m2.sym m'.1).sphere.framing) ∪
          (⋃ i' : {i' : Fin (mW lL) // i' ≠ iL}, Set.range (gPush lL i'.1).core) ∪
          (⋃ m' : {m' : κ // m' ≠ lL}, Set.range (m2.W' m'.1).core)
        have hCbig_cl : IsClosed C_big :=
          (((((((hVo hL).isClosed_compl.union hBP_cl).union hCol_cl).union hOutMer_cl).union
            hOtherU_cl).union hOtherSym_cl).union hOtherG_cl).union hOtherW_cl
        let C_avoid : Set M := Set.range (m2.W' lL).framing ∩ C_big
        have hCav_cpt : IsCompact C_avoid :=
          (isCompact_range (m2.W' lL).framing.continuous).inter_right hCbig_cl
        have hCav_disj : Disjoint (discCoreMap4D (m2.W' lL) '' (Φ lL iL '' OpenD2)) C_avoid := by
          refine Disjoint.mono_right Set.inter_subset_right ?_
          rw [Set.disjoint_left]; rintro y ⟨w, ⟨u, hu, rfl⟩, rfl⟩ hy
          have hw_cl : Φ lL iL u ∈ Φ lL iL '' ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu, rfl⟩
          have hw_lt : ‖Φ lL iL u‖ < 7 / 16 := mem_ball_zero_iff.mp (hΦ_ball lL iL hw_cl)
          let wD : ClosedD2 := ⟨Φ lL iL u, mem_closedBall_zero_iff.mpr (by linarith)⟩
          have hweq : discCoreMap4D (m2.W' lL) (Φ lL iL u) = (m2.W' lL).core wD :=
            discCoreMap4D_eq_core _ wD
          rcases hy with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8
          · exact h1 (hAV hL ⟨Φ lL iL u, hw_cl, rfl⟩)
          · rcases Set.mem_iUnion.mp h2 with ⟨m', hm'⟩
            rw [hweq] at hm'
            by_cases hmm : m' = lL
            · rw [hmm] at hm'; exact Set.disjoint_left.mp (hΦ_Db lL iL) hw_cl (hDb_cov lL wD hw_lt hm')
            · exact Set.disjoint_left.mp (m2.hW'_foreign_bodyPunc m' lL hmm) ⟨wD, rfl⟩ hm'
          · rcases Set.mem_iUnion.mp h3 with ⟨m', hm'⟩
            rw [hweq] at hm'
            exact Set.disjoint_left.mp (swarmV5Seal_W'_inner_disj_collar m2 lL m') ⟨wD, hw_lt, rfl⟩ hm'
          · rcases Set.mem_iUnion.mp h4 with ⟨⟨m', b'⟩, hm'⟩
            rw [hweq] at hm'
            exact Set.disjoint_left.mp (m2.hW'_outer_meridian_disj m' lL b') ⟨wD, rfl⟩ hm'
          · rcases Set.mem_iUnion.mp h5 with ⟨⟨⟨m', b'⟩, hmb_ne⟩, x', hx'⟩
            rw [hweq] at hx'
            let hh : H_all := ⟨((m', b'), lL, x', wD), hx'⟩
            let ii : Fin (mW lL) := eW lL ⟨hh, rfl⟩
            have hii_ne : ii ≠ iL := fun h => by
              have := congrArg (fun q : {h : H_all // h.1.2.1 = lL} => q.1.1.1) ((eW lL).injective h)
              exact hmb_ne (this.trans ((eC k b).symm jL).2)
            have hw_in_ii : wD.1 ∈ Φ lL ii '' ClosedD2 := by
              refine ⟨xs lL ii, Metric.ball_subset_closedBall (hxse lL ii).1, ?_⟩
              rw [(hΦ_ends lL ii).1]; simp [ii, hh]
            exact Set.disjoint_left.mp (hΦ_pw lL hii_ne) hw_in_ii hw_cl
          · rcases Set.mem_iUnion.mp h6 with ⟨⟨m', hm'_ne⟩, hm'⟩
            rw [hweq] at hm'
            exact Set.disjoint_left.mp (m2.sym_off_diag m' lL hm'_ne) hm' ⟨wD, rfl⟩
          · rcases Set.mem_iUnion.mp h7 with ⟨⟨i', hi'_ne⟩, u', hu'⟩
            rw [hweq, swarmW12ConstPushoffSphere_core] at hu'
            have hwy := ((hPush_spec lL i').2.2.2 wD u' hu'.symm).1
            have hw_in_i' : wD.1 ∈ Φ lL i' '' ClosedD2 := by
              refine ⟨xe lL i', Metric.ball_subset_closedBall (hxse lL i').2.1, ?_⟩
              rw [(hΦ_ends lL i').2, hwy]
            exact Set.disjoint_left.mp (hΦ_pw lL hi'_ne) hw_in_i' hw_cl
          · rcases Set.mem_iUnion.mp h8 with ⟨⟨m', hm'_ne⟩, z', hz'⟩
            rw [hweq] at hz'
            exact Set.disjoint_left.mp (hΦ_Z lL iL) hw_cl
              ⟨wD, rfl, m', z', fun h => hm'_ne (congrArg Prod.fst h).symm, hz'.symm⟩
        have hF_nodp : ∀ x₁ ∈ Φ lL iL '' ClosedD2, ∀ x₂ : ClosedD2,
            (m2.W' lL).core x₂ = discCoreMap4D (m2.W' lL) x₁ → x₂.1 = x₁ := by
          intro x₁ hx₁ x₂ hEq
          by_contra hne
          have h1cl : x₁ ∈ ClosedD2 :=
            mem_closedBall_zero_iff.mpr (by have := mem_ball_zero_iff.mp (hΦ_ball lL iL hx₁); linarith)
          rw [discCoreMap4D_eq_core (m2.W' lL) ⟨x₁, h1cl⟩] at hEq
          exact Set.disjoint_left.mp (hΦ_Z lL iL) hx₁
            ⟨⟨x₁, h1cl⟩, rfl, lL, x₂, fun h => hne (congrArg (fun q : κ × ClosedD2 => q.2.1) h).symm, hEq.symm⟩
        have hDp_only : ∀ x : ClosedD2,
            D_p.core x ∈ discCoreMap4D (m2.W' lL) '' (Φ lL iL '' OpenD2) → x = x_hit k b jL := by
          rintro x ⟨w, ⟨u, hu, rfl⟩, hEq⟩
          have hw_cl : Φ lL iL u ∈ Φ lL iL '' ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu, rfl⟩
          have hw_inV : discCoreMap4D (m2.W' lL) (Φ lL iL u) ∈ V hL :=
            hAV hL ⟨Φ lL iL u, hw_cl, rfl⟩
          have hw_lt : ‖Φ lL iL u‖ < 7 / 16 := mem_ball_zero_iff.mp (hΦ_ball lL iL hw_cl)
          let wD : ClosedD2 := ⟨Φ lL iL u, mem_closedBall_zero_iff.mpr (by linarith)⟩
          have hweq : discCoreMap4D (m2.W' lL) (Φ lL iL u) = (m2.W' lL).core wD :=
            discCoreMap4D_eq_core _ wD
          by_cases hout : ∀ s : Fin m, ρ_p s ≤ ‖(x : Euc 2) - (x_hit k b ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_succ_le hm)⟩).1‖
          · rw [hcout_p x hout, hweq] at hEq
            let hh : H_all := ⟨((k, b), lL, x, wD), hEq.symm⟩
            let ii : Fin (mW lL) := eW lL ⟨hh, rfl⟩
            have hw_in_ii : wD.1 ∈ Φ lL ii '' ClosedD2 := by
              refine ⟨xs lL ii, Metric.ball_subset_closedBall (hxse lL ii).1, ?_⟩
              rw [(hΦ_ends lL ii).1]; simp [ii, hh]
            have hii_eq : ii = iL := by
              by_contra hne; exact Set.disjoint_left.mp (hΦ_pw lL hne) hw_in_ii hw_cl
            exact congrArg (fun q : {h : H_all // h.1.2.1 = lL} => q.1.1.2.2.1) ((eW lL).injective hii_eq)
          · push Not at hout; obtain ⟨s, hs⟩ := hout
            let js : Fin (nCap k b) := ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_succ_le hm)⟩
            have hjs_ne : js ≠ jL := fun h => Nat.ne_of_lt s.2 (congrArg Fin.val h)
            by_cases hin : ‖(x : Euc 2) - (x_hit k b js).1‖ ≤ 1 / 2 * ρ_p s
            · rw [hcin_p s x hin, swarmW12ConstPushoffSphere_core, hweq] at hEq
              by_cases hll : l_hit k b js = lL
              · have hi_ne : (i_hit k b js).1 ≠ iL.1 := fun h =>
                  hjs_ne (hxhit_inj k b (congrArg (fun q : κ × Bool × ClosedD2 => q.2.2) (hli_inj hll h)))
                let i' : Fin (mW lL) := ⟨(i_hit k b js).1, by rw [← hll]; exact (i_hit k b js).2⟩
                have hi'_ne : i' ≠ iL := fun h => hi_ne (congrArg Fin.val h)
                have hEq' : (m2.W' lL).core wD = (m2.sym lL).sphere.parallelPushoff (off lL i') _ := by
                  dsimp only [i']; generalize_proofs; cases hll; exact hEq
                have hwy := ((hPush_spec lL i').2.2.2 wD _ hEq').1
                have hw_in_i' : wD.1 ∈ Φ lL i' '' ClosedD2 :=
                  ⟨xe lL i', Metric.ball_subset_closedBall (hxse lL i').2.1, by rw [(hΦ_ends lL i').2, hwy]⟩
                exact False.elim (Set.disjoint_left.mp (hΦ_pw lL hi'_ne) hw_in_i' hw_cl)
              · exact False.elim (Set.disjoint_left.mp (m2.sym_off_diag _ lL hll)
                  ⟨(_, off _ _), rfl⟩ ⟨wD, hEq⟩)
            · have ht_inV : D_p.core x ∈ V (hCap k b js) :=
                (hpImg_p s).2.1 (htmem_p s x (le_of_not_ge hin) hs).1
              have hh_ne : hCap k b js ≠ hL := fun h =>
                hjs_ne ((eC k b).symm.injective (Subtype.ext h))
              exact False.elim (Set.disjoint_left.mp (hV_pw hh_ne) ht_inV (hEq ▸ hw_inV))
        have hg_only : ∀ w : SphereS2,
            (gPush lL iL).core w ∈ discCoreMap4D (m2.W' lL) '' (Φ lL iL '' OpenD2) → w = u_g lL iL := by
          rintro w ⟨z, ⟨u, hu, rfl⟩, hEq⟩
          have hz_lt : ‖Φ lL iL u‖ < 7 / 16 :=
            mem_ball_zero_iff.mp (hΦ_ball lL iL ⟨u, Metric.ball_subset_closedBall hu, rfl⟩)
          let zD : ClosedD2 := ⟨Φ lL iL u, mem_closedBall_zero_iff.mpr (by linarith)⟩
          rw [discCoreMap4D_eq_core (m2.W' lL) zD, swarmW12ConstPushoffSphere_core] at hEq
          exact ((hPush_spec lL iL).2.2.2 zD w hEq).2
        have hxs_eq : Φ lL iL (xs lL iL) = (y_hit k b jL).1 := by
          rw [(hΦ_ends lL iL).1]
          change (((eW lL).symm (eW lL ⟨hL, rfl⟩)).1.1.2.2.2 : Euc 2) = (hL.1.2.2.2 : Euc 2)
          rw [Equiv.symm_apply_apply]
        have hDF_eq : D_p.core (x_hit k b jL) = discCoreMap4D (m2.W' lL) (Φ lL iL (xs lL iL)) := by
          rw [hcout_p _ (fun s => ((hpar_p s).2.1.trans (hxL_out_prev s)).le), hxs_eq,
            discCoreMap4D_eq_core (m2.W' lL) (y_hit k b jL)]
          exact hHit_eq k b jL
        have hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D D_p) (discCoreMap4D (m2.W' lL))
            (x_hit k b jL).1 (Φ lL iL (xs lL iL)) ≠ 0 := by
          have hxL_lt : ‖(x_hit k b jL : Euc 2)‖ < 1 := by
            linarith [m2.cap_whitney_hit_lt_half k lL b (x_hit k b jL) (y_hit k b jL) (hHit_eq k b jL)]
          have hev := hmev_p (x_hit k b jL) hxL_lt (fun s => (hpar_p s).2.1.trans (hxL_out_prev s))
          rw [manifoldTransverseSign4D_congr_nhds P.orient hev Filter.EventuallyEq.rfl, hxs_eq]
          refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient ?_).mpr ?_
          · rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, swarmV5SealUCapDisc_core]
            exact hHit_eq k b jL
          · rw [swarmV5SealUCapDisc_map]; exact m2.cap_whitney_transverse k lL b _ _
        have hgF_eq : (gPush lL iL).core (u_g lL iL) = discCoreMap4D (m2.W' lL) (Φ lL iL (xe lL iL)) := by
          rw [swarmW12ConstPushoffSphere_core, (hΦ_ends lL iL).2, discCoreMap4D_eq_core]
          exact (hPush_spec lL iL).1.symm
        have hgF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' lL))
            (sphereLocalCoreMap4D (gPush lL iL) (u_g lL iL))
            (Φ lL iL (xe lL iL)) (sphereLocalCoord4D (u_g lL iL)) ≠ 0 := by
          rw [(hΦ_ends lL iL).2, swarmW12ConstPushoffSphere_localCoreMap]
          exact (hPush_spec lL iL).2.2.1
        obtain ⟨D_new, pNew, ρNew, rLNew, cINew, flNew,
            hρN_pos, hρN_lt, hrLN_lt, hcIN_pos, hseamN, hρN_δ,
            hpN_subW, hpN_disjC, hbijN, houtN, hincN,
            hcoutN, hmevN, hcinN, hminN, htmemN, htinjN, htdisjN⟩ :=
          swarmV5Seal_confined_pipe_step P.orient
            (swarmV5SealWeakenDisc (swarmW05_K_subset_obstacle fb.B.S3.S) (m2.W' lL)) (m2.hW'_bij lL) D_p hbij_p
            (gPush lL iL) (swarmW12ConstPushoffSphere_bij _ (m2.sym lL).regular _ _ _)
            (Φ lL iL) (hΦ_cd lL iL).1 (hΦ_cd lL iL).2
            ((hΦ_ball lL iL).trans (Metric.ball_subset_ball (by norm_num))) hF_nodp
            (hxse lL iL).1 (hxse lL iL).2.1 (hxse lL iL).2.2
            (hrbud_pos jL) (by linarith [hrbud_half jL]) hDF_eq hDF_tr
            (u_g lL iL) hgF_eq hgF_tr hDp_only hg_only hCav_cpt hCav_disj (hδ_ρ lL)
        have hpN_disjBig : Disjoint pNew C_big := Set.disjoint_left.mpr fun y hy hcb =>
          Set.disjoint_left.mp hpN_disjC hy ⟨hpN_subW hy, hcb⟩
        have hpN_props : pNew ⊆ Set.range (m2.W' lL).framing ∧ pNew ⊆ V hL ∧
            (∀ m', Disjoint pNew ((fb.B.S3.pkg.lift m').model.toThickened.thickening ∪
              Set.range (fb.B.S3.pkg.lift m').punctureCap.disc.framing)) ∧
            (∀ m', Disjoint pNew (Set.range (fb.B.S3.S.outerCollar m').collarMap)) ∧
            (∀ m' b', Disjoint pNew
              (fb.B.S3.pkg.rawMeridianFraming m' b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) ∧
            (∀ m' b', (m', b') ≠ (k, b) → Disjoint pNew (Set.range (swarmV5FinalUCore fb m' b'))) ∧
            (∀ m', m' ≠ lL → Disjoint pNew (Set.range (m2.sym m').sphere.framing)) ∧
            (∀ i', i' ≠ iL → Disjoint pNew (Set.range (gPush lL i').core)) ∧
            (∀ m', m' ≠ lL → Disjoint pNew (Set.range (m2.W' m').core)) := by
          refine ⟨hpN_subW, fun y hy => by_contra fun hn =>
            Set.disjoint_left.mp hpN_disjBig hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hn))))))),
            fun m' => Set.disjoint_left.mpr fun y hy hm' => Set.disjoint_left.mp hpN_disjBig hy
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m', hm'⟩)))))))),
            fun m' => Set.disjoint_left.mpr fun y hy hm' => Set.disjoint_left.mp hpN_disjBig hy
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m', hm'⟩))))))),
            fun m' b' => Set.disjoint_left.mpr fun y hy hm' => Set.disjoint_left.mp hpN_disjBig hy
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(m', b'), hm'⟩)))))),
            fun m' b' hne => Set.disjoint_left.mpr fun y hy hm' => Set.disjoint_left.mp hpN_disjBig hy
              (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨(m', b'), hne⟩, hm'⟩))))),
            fun m' hne => Set.disjoint_left.mpr fun y hy hm' => Set.disjoint_left.mp hpN_disjBig hy
              (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m', hne⟩, hm'⟩)))),
            fun i' hne => Set.disjoint_left.mpr fun y hy hm' => Set.disjoint_left.mp hpN_disjBig hy
              (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨i', hne⟩, hm'⟩))),
            fun m' hne => Set.disjoint_left.mpr fun y hy hm' => Set.disjoint_left.mp hpN_disjBig hy
              (Or.inr (Set.mem_iUnion.mpr ⟨⟨m', hne⟩, hm'⟩))⟩
        have hdisj_prev_new : ∀ (s : Fin m) (z : Euc 2),
            ‖z - (x_hit k b ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_succ_le hm)⟩).1‖ ≤ rL_p s →
            rLNew < ‖z - (x_hit k b jL).1‖ := by
          intro s z hz
          have htri := dist_triangle (x_hit k b ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_succ_le hm)⟩ : Euc 2) z (x_hit k b jL : Euc 2)
          rw [dist_comm _ z, dist_eq_norm z, dist_eq_norm z] at htri
          linarith [hsep_prev s, hrLN_lt]
        let pImg' : Fin (m + 1) → Set M := Fin.snoc pImg_p pNew
        let ρ' : Fin (m + 1) → ℝ := Fin.snoc ρ_p ρNew
        let rL' : Fin (m + 1) → ℝ := Fin.snoc rL_p rLNew
        let cI' : Fin (m + 1) → ℝ := Fin.snoc cI_p cINew
        let fl' : Fin (m + 1) → Bool := Fin.snoc fl_p flNew
        refine ⟨D_new, pImg', ρ', rL', cI', fl', ?_, hbijN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s; refine Fin.lastCases ?_ (fun s' => ?_) s
          · simpa [ρ', rL', cI', idx, jL, lL] using ⟨hρN_pos, hρN_lt, hrLN_lt, hcIN_pos, hseamN, hρN_δ⟩
          · simpa [ρ', rL', cI', idx] using hpar_p s'
        · intro p hp
          rw [houtN p (by simpa [rL', idx, jL] using hp (Fin.last m))]
          exact hout_p p (fun s' => by simpa [rL', idx] using hp s'.castSucc)
        · intro p hp
          by_cases hin : ‖(p.1 : Euc 2) - (x_hit k b jL).1‖ < rLNew
          · rcases hincN p hin with (⟨q, hq_in, hq_eq⟩ | hp_in) | hg_in
            · rw [← hq_eq]
              have hq_half : ‖(q.1 : Euc 2)‖ < 1 / 2 := by
                have hq_lt : ‖(q.1 : Euc 2) - (x_hit k b jL).1‖ < rLNew := hq_in
                have htri : ‖(q.1 : Euc 2)‖ ≤ ‖(q.1 : Euc 2) - (x_hit k b jL).1‖ + ‖(x_hit k b jL).1‖ := by
                  simpa [sub_add_cancel] using norm_add_le ((q.1 : Euc 2) - (x_hit k b jL).1) (x_hit k b jL).1
                linarith [hrLN_lt, hrbud_half jL, hq_lt]
              rcases hinc_p q hq_half with h1 | ⟨s', hs'⟩ | ⟨s', hs'⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl ⟨s'.castSucc, by simpa [pImg'] using hs'⟩)
              · exact Or.inr (Or.inr ⟨s'.castSucc, by simpa [idx] using hs'⟩)
            · exact Or.inr (Or.inl ⟨Fin.last m, by simpa [pImg'] using hp_in⟩)
            · exact Or.inr (Or.inr ⟨Fin.last m, by
                simpa [idx, jL, lL] using swarmW12ConstPushoffSphere_range_subset _ _ _ _ hg_in⟩)
          · rw [houtN p (not_lt.mp hin)]
            rcases hinc_p p hp with h1 | ⟨s', hs'⟩ | ⟨s', hs'⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨s'.castSucc, by simpa [pImg'] using hs'⟩)
            · exact Or.inr (Or.inr ⟨s'.castSucc, by simpa [idx] using hs'⟩)
        · intro s; refine Fin.lastCases ?_ (fun s' => ?_) s
          · simpa [pImg', idx, jL, hL, lL, iL] using hpN_props
          · simpa [pImg', idx] using hpImg_p s'
        · intro x hx
          rw [hcoutN x (by simpa [ρ', idx, jL] using hx (Fin.last m))]
          exact hcout_p x (fun s' => by simpa [ρ', idx] using hx s'.castSucc)
        · intro x hx_lt hx
          exact (hmevN x hx_lt (by simpa [ρ', idx, jL] using hx (Fin.last m))).trans
            (hmev_p x hx_lt (fun s' => by simpa [ρ', idx] using hx s'.castSucc))
        · intro s; refine Fin.lastCases ?_ (fun s' => ?_) s
          · intro x hx; simp only [ρ', cI', fl', Fin.snoc_last] at hx ⊢
            exact hcinN x hx
          · intro x hx; simp only [ρ', cI', fl', Fin.snoc_castSucc] at hx ⊢
            have hle : ‖(x : Euc 2) - (x_hit k b _).1‖ ≤ rL_p s' := by linarith [(hpar_p s').1, (hpar_p s').2.1]
            rw [hcoutN x (hρN_lt.trans (hdisj_prev_new s' x.1 hle)).le]
            exact hcin_p s' x hx
        · intro s; refine Fin.lastCases ?_ (fun s' => ?_) s
          · intro x hx; simp only [ρ', cI', fl', Fin.snoc_last] at hx ⊢
            exact hminN x hx
          · intro x hx; simp only [ρ', cI', fl', Fin.snoc_castSucc] at hx ⊢
            have hle : ‖(x : Euc 2) - (x_hit k b _).1‖ ≤ rL_p s' := by linarith [(hpar_p s').1, (hpar_p s').2.1]
            have hx_lt : ‖(x : Euc 2)‖ < 1 := by
              have htri : ‖(x : Euc 2)‖ ≤
                  ‖(x : Euc 2) - (x_hit k b ⟨s'.1, lt_of_lt_of_le s'.2 (Nat.le_of_succ_le hm)⟩).1‖ +
                  ‖(x_hit k b ⟨s'.1, lt_of_lt_of_le s'.2 (Nat.le_of_succ_le hm)⟩).1‖ := by
                simpa [sub_add_cancel] using norm_add_le
                  ((x : Euc 2) - (x_hit k b ⟨s'.1, lt_of_lt_of_le s'.2 (Nat.le_of_succ_le hm)⟩).1)
                  (x_hit k b ⟨s'.1, lt_of_lt_of_le s'.2 (Nat.le_of_succ_le hm)⟩).1
              linarith [(hpar_p s').2.2.1, hrbud_half ⟨s'.1, lt_of_lt_of_le s'.2 (Nat.le_of_succ_le hm)⟩]
            exact (hmevN x hx_lt (hρN_lt.trans (hdisj_prev_new s' x.1 hle))).trans (hmin_p s' x hx)
        · intro s; refine Fin.lastCases ?_ (fun s' => ?_) s
          · intro x h1 h2; simp only [ρ', pImg', Fin.snoc_last] at h1 h2 ⊢
            exact htmemN x h1 h2
          · intro x h1 h2; simp only [ρ', pImg', Fin.snoc_castSucc] at h1 h2 ⊢
            have hle : ‖(x : Euc 2) - (x_hit k b _).1‖ ≤ rL_p s' := (h2.trans (hpar_p s').2.1).le
            rw [hcoutN x (hρN_lt.trans (hdisj_prev_new s' x.1 hle)).le]
            exact htmem_p s' x h1 h2
        · intro s; refine Fin.lastCases ?_ (fun s' => ?_) s
          · intro x₁ x₂ h1 h2 hne; simp only [ρ', Fin.snoc_last] at h1 h2 ⊢
            by_cases h2o : ρNew ≤ ‖(x₂ : Euc 2) - (x_hit k b jL).1‖
            · exact htdisjN x₁ x₂ h1 h2 (Or.inl h2o)
            · by_cases h2i : ‖(x₂ : Euc 2) - (x_hit k b jL).1‖ < 1 / 2 * ρNew
              · exact htdisjN x₁ x₂ h1 h2 (Or.inr h2i)
              · exact fun hEq => hne (htinjN ⟨h1, h2⟩ ⟨not_lt.mp h2i, not_le.mp h2o⟩ hEq)
          · intro x₁ x₂ h1 h2 hne; simp only [ρ', Fin.snoc_castSucc] at h1 h2 ⊢
            have hle1 : ‖(x₁ : Euc 2) - (x_hit k b _).1‖ ≤ rL_p s' := (h2.trans (hpar_p s').2.1).le
            rw [hcoutN x₁ (hρN_lt.trans (hdisj_prev_new s' x₁.1 hle1)).le]
            by_cases h2o : ρNew ≤ ‖(x₂ : Euc 2) - (x_hit k b jL).1‖
            · rw [hcoutN x₂ h2o]; exact htdisj_p s' x₁ x₂ h1 h2 hne
            · have ht1 : D_p.core x₁ ∈ pImg_p s' := (htmem_p s' x₁ h1 h2).1
              by_cases h2i : ‖(x₂ : Euc 2) - (x_hit k b jL).1‖ ≤ 1 / 2 * ρNew
              · rw [hcinN x₂ h2i]
                let js : Fin (nCap k b) := ⟨s'.1, lt_of_lt_of_le s'.2 (Nat.le_of_succ_le hm)⟩
                have hjs_ne : js ≠ jL := fun h => Nat.ne_of_lt s'.2 (congrArg Fin.val h)
                by_cases hll : l_hit k b js = lL
                · have hi_ne : iL.1 ≠ (i_hit k b js).1 := fun h =>
                    hjs_ne (hxhit_inj k b (congrArg (fun q : κ × Bool × ClosedD2 => q.2.2) (hli_inj hll h.symm)))
                  let i' : Fin (mW (l_hit k b js)) := ⟨iL.1, by rw [hll]; exact iL.2⟩
                  have hmem : (gPush lL iL).core _ ∈ Set.range (gPush (l_hit k b js) i').core := by
                    dsimp only [i']; generalize_proofs; cases hll; exact ⟨_, rfl⟩
                  exact fun hEq => Set.disjoint_left.mp ((hpImg_p s').2.2.2.2.2.2.2.1 i'
                    (fun h => hi_ne (congrArg Fin.val h))) ht1 (hEq ▸ hmem)
                · exact fun hEq => Set.disjoint_left.mp ((hpImg_p s').2.2.2.2.2.2.1 lL (Ne.symm hll)) ht1
                    (hEq ▸ swarmW12ConstPushoffSphere_range_subset _ _ _ _ ((gPush lL iL).range_core_subset ⟨_, rfl⟩))
              · have ht2 : D_new.core x₂ ∈ V hL := hpN_props.2.1 (htmemN x₂ (le_of_not_ge h2i) (not_le.mp h2o)).1
                have hh_ne : hCap k b ⟨s'.1, lt_of_lt_of_le s'.2 (Nat.le_of_succ_le hm)⟩ ≠ hL := fun h =>
                  Nat.ne_of_lt s'.2 (congrArg Fin.val ((eC k b).symm.injective (Subtype.ext h)))
                exact fun hEq => Set.disjoint_left.mp (hV_pw hh_ne) ((hpImg_p s').2.1 ht1) (hEq ▸ ht2)
    obtain ⟨D_fin, pImg, ρ, rL, cI, fl,
        hpar, hbij, hout, hinc, hpImg, hcout, hmev, hcin, hmin, htmem, htdisj⟩ :=
      hind (nCap k b) le_rfl
    have hidx : ∀ j : Fin (nCap k b), (⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩ : Fin (nCap k b)) = j :=
      fun _ => rfl
    have hDfin_outer : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        D_fin.framing p = Udisc.framing p := fun p hp => hout p fun j => by
      have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2) - (x_hit k b j).1‖ + ‖(x_hit k b j).1‖ := by
        simpa [sub_add_cancel] using norm_add_le ((p.1 : Euc 2) - (x_hit k b j).1) (x_hit k b j).1
      linarith [(hpar j).2.2.1, hrbud_half j]
    -- Verify `Set.range D_fin.core` is completely disjoint from `W_cl = ⋃ l, Set.range (m2.W' l).core`.
    have hCore_W_disj : Disjoint (Set.range D_fin.core) (⋃ l : κ, Set.range (m2.W' l).core) := by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hW
      rcases Set.mem_iUnion.mp hW with ⟨l, y, hy⟩
      by_cases ho : ∀ j, ρ j ≤ ‖(x : Euc 2) - (x_hit k b j).1‖
      · rw [hcout x ho] at hy
        let hh : H_all := ⟨((k, b), l, x, y), hy.symm⟩
        let jj : Fin (nCap k b) := eC k b ⟨hh, rfl⟩
        have hxj : x_hit k b jj = x := by simp [x_hit, hCap, jj, hh]
        have := ho jj; rw [hxj, sub_self, norm_zero] at this
        linarith [(hpar jj).1]
      · push Not at ho; obtain ⟨j, hj⟩ := ho
        by_cases hi : ‖(x : Euc 2) - (x_hit k b j).1‖ ≤ 1 / 2 * ρ j
        · rw [hcin j x hi, swarmW12ConstPushoffSphere_core] at hy
          by_cases hll : l_hit k b j = l
          · cases hll
            have hu := ((hPush_spec (l_hit k b j) (i_hit k b j)).2.2.2 y _ hy).2
            have hu' := hu.trans (swarmW12SphereFlipHomeo_fix_pole (u_g (l_hit k b j) (i_hit k b j)) (fl j)).symm
            exact swarmW10_stereoAtInv_ne _ _ ((swarmW12SphereFlipHomeo _ _).injective hu')
          · exact Set.disjoint_left.mp (m2.sym_off_diag _ l hll) ⟨(_, off _ _), rfl⟩ ⟨y, hy⟩
        · have htm := htmem j x (le_of_not_ge hi) hj
          by_cases hll : l_hit k b j = l
          · cases hll; exact htm.2 ⟨y, hy⟩
          · exact Set.disjoint_left.mp ((hpImg j).2.2.2.2.2.2.2.2 l (Ne.symm hll)) htm.1 ⟨y, hy⟩
    -- Find `R_in ∈ (0, 1/2)` such that `D_fin.framing p ∉ W_cl` for `R_in ≤ ‖p.1‖`.
    have hRin : ∃ R_in : ℝ, 0 < R_in ∧ R_in < 1 / 2 ∧
        ∀ p : StandardHandle, R_in ≤ ‖(p.1 : Euc 2)‖ → D_fin.framing p ∉ (⋃ l, Set.range (m2.W' l).core) := by
      let B_bad : Set StandardHandle := D_fin.framing ⁻¹' (⋃ l, Set.range (m2.W' l).core)
      have hB_cpt : IsCompact B_bad := (hW_cl.preimage D_fin.framing.continuous).isCompact
      by_cases hne : B_bad.Nonempty
      · obtain ⟨p_m, hpm, hmax⟩ := hB_cpt.exists_isMaxOn hne
          (continuous_subtype_val.comp continuous_fst).norm.continuousOn
        have hpm_lt : ‖(p_m.1 : Euc 2)‖ < 1 / 2 := by
          by_contra hge; push Not at hge
          have hout_raw : D_fin.framing p_m = fb.B.S3.pkg.rawMeridianFraming k b p_m := by
            rw [hDfin_outer p_m hge]
            cases b
            · exact fb.U.meridianA_tubed_outer_eq k p_m hge
            · exact fb.U.meridianB_tubed_outer_eq k p_m hge
          rcases Set.mem_iUnion.mp hpm with ⟨l, hl⟩
          exact Set.disjoint_left.mp (m2.hW'_outer_meridian_disj k l b) hl ⟨p_m, hge, hout_raw.symm⟩
        refine ⟨(‖(p_m.1 : Euc 2)‖ + 1 / 2) / 2, by linarith [norm_nonneg (p_m.1 : Euc 2)],
          by linarith, fun p hp hmem => by linarith [show ‖(p.1 : Euc 2)‖ ≤ ‖(p_m.1 : Euc 2)‖ from hmax hmem]⟩
      · exact ⟨1 / 4, by norm_num, by norm_num, fun p _ hmem => hne ⟨p, hmem⟩⟩
    obtain ⟨R_in, hRin_pos, hRin_lt, hRin_disj⟩ := hRin
    -- Final central smooth normal-fiber thinning preserving `core` and `discCoreMap4D` literally!
    obtain ⟨D_cap, hDc_core, hDc_map, hDc_w, _, hDc_out, hDc_Wclr, hDc_bij⟩ :=
      swarmV5Seal_central_thin_avoid_closed D_fin hbij hRin_pos hRin_lt (by norm_num) hW_cl
        hCore_W_disj hRin_disj
    refine ⟨D_cap, pImg, ρ, rL, cI, fl,
      fun j => ⟨(hpar j).1, (hpar j).2.1, (hpar j).2.2.2.1, (hpar j).2.2.2.2.1, (hpar j).2.2.2.2.2,
        by linarith [(hpar j).2.2.1, hrbud_half j], hrbud_K j (hpar j).2.2.1⟩,
      fun j₁ j₂ hne => Set.disjoint_left.mpr fun z hz1 hz2 => by
        have h1 : dist z (x_hit k b j₁).1 ≤ rL j₁ := Metric.mem_closedBall.mp hz1
        have h2 : dist z (x_hit k b j₂).1 ≤ rL j₂ := Metric.mem_closedBall.mp hz2
        have ht := dist_triangle (x_hit k b j₁).1 z (x_hit k b j₂).1
        rw [dist_comm _ z] at ht
        linarith [hrbud_pw hne, (hpar j₁).2.2.1, (hpar j₂).2.2.1],
      hDc_bij,
      fun p hp => (hDc_out p hp).trans (hDfin_outer p hp),
      fun j => ⟨(hpImg j).1, (hpImg j).2.1, (hpImg j).2.2.1, (hpImg j).2.2.2.1,
        (hpImg j).2.2.2.2.1, (hpImg j).2.2.2.2.2.1, (hpImg j).2.2.2.2.2.2.1, (hpImg j).2.2.2.2.2.2.2.1⟩,
      fun p hp => by obtain ⟨w', hw'⟩ := hDc_w p; rw [hw']; exact hinc (p.1, w') hp,
      hDc_Wclr,
      fun x hx => by rw [hDc_core]; exact hcout x hx,
      fun x hlt hx => by rw [hDc_map]; exact hmev x hlt hx,
      fun j x hx => by rw [hDc_core, hcin j x hx, swarmW12ConstPushoffSphere_core],
      fun j x hx => by
        rw [hDc_map]
        refine (hmin j x hx).trans (Filter.Eventually.of_forall fun z => ?_)
        dsimp only [gPush]
        rw [swarmW12ConstPushoffSphere_core, (m2.sym _).sphere.extMap_eq]; rfl,
      fun j x h1 h2 => by rw [hDc_core]; exact (htmem j x h1 h2).1,
      fun j x₁ x₂ h1 h2 hne => by rw [hDc_core]; exact htdisj j x₁ x₂ h1 h2 hne⟩
  choose D_cap pipeImg ρ₀ r_loc c_in flip_b hpar hpw_r hbij houter hpImg hinc
    hWclr hcout hmev hcin hmin htmem htdisj using hPerCap
  refine ⟨{
    mW := mW, off := off
    off_x0_pos := fun l i => (hoff_props l i).1
    off_x1_zero := fun l i => (hoff_props l i).2.1
    off_pos := fun l i => (hoff_props l i).2.2.1
    off_lt := fun l i => (hoff_props l i).2.2.2.1
    off_le_quarter := fun l i => (hoff_props l i).2.2.2.2
    off_inj := hoff_inj
    u_g := u_g, u_g_close := fun l i => (hPush_spec l i).2.1
    nCap := nCap, x_hit := x_hit, y_hit := y_hit, l_hit := l_hit, i_hit := i_hit
    hit_eq := hHit_eq
    hit_cover := fun k l b x y hEq => by
      let hh : H_all := ⟨((k, b), l, x, y), hEq⟩
      let jj : Fin (nCap k b) := eC k b ⟨hh, rfl⟩
      exact ⟨jj, by simp [x_hit, hCap, jj, hh], by simp [l_hit, hCap, jj, hh], by simp [y_hit, hCap, jj, hh]⟩
    li_inj := hli_inj, x_hit_inj := hxhit_inj
    ρ₀ := ρ₀, r_loc := r_loc, c_in := c_in, flip_b := flip_b
    ρ₀_pos := fun k b j => (hpar k b j).1
    ρ₀_lt_rloc := fun k b j => (hpar k b j).2.1
    c_in_pos := fun k b j => (hpar k b j).2.2.1
    seam_small := fun k b j => (hpar k b j).2.2.2.1
    ρ₀_lt_δρ := fun k b j => (hpar k b j).2.2.2.2.1
    rloc_lt_half := fun k b j => (hpar k b j).2.2.2.2.2.1
    rloc_pw_disj := hpw_r
    rloc_disj_K := fun k b j => (hpar k b j).2.2.2.2.2.2
    D_cap := D_cap, D_cap_bij := hbij, D_cap_outer_eq := houter
    pipeImg := pipeImg
    pipeImg_sub_W' := fun k b j => (hpImg k b j).1
    pipeImg_pw_disj := fun {k₁ k₂ b₁ b₂ j₁ j₂} hne => by
      have hh_ne : hCap k₁ b₁ j₁ ≠ hCap k₂ b₂ j₂ := fun h => by
        have hkb1 := ((eC k₁ b₁).symm j₁).2
        have hkb2 := ((eC k₂ b₂).symm j₂).2
        have hkb := hkb1.symm.trans ((congrArg (fun q : H_all => q.1.1) h).trans hkb2)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
        exact hne (congrArg (fun x => (k₁, b₁, x)) (congrArg (fun q : H_all => q.1.2.2.1) h))
      exact (hV_pw hh_ne).mono (hpImg k₁ b₁ j₁).2.1 (hpImg k₂ b₂ j₂).2.1
    pipeImg_avoid_bodyPunc := fun k b j m => (hpImg k b j).2.2.1 m
    pipeImg_avoid_collar := fun k b j m => (hpImg k b j).2.2.2.1 m
    pipeImg_avoid_outer_meridian := fun k b j m b' => (hpImg k b j).2.2.2.2.1 m b'
    D_cap_inner_framing_cases := hinc
    D_cap_whitney_clear := hWclr
    D_cap_core_outer := hcout, D_cap_map_outer_ev := hmev
    D_cap_core_inner := hcin, D_cap_map_inner_ev := hmin
    D_cap_tube_mem := htmem
    D_cap_tube_disj := fun k₁ k₂ b₁ b₂ j₁ x₁ x₂ h1 h2 hne => by
      by_cases hkb : (k₁, b₁) = (k₂, b₂)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
        exact htdisj k₁ b₁ j₁ x₁ x₂ h1 h2 fun h => hne (by subst h; rfl)
      · have ht1 := htmem k₁ b₁ j₁ x₁ h1 h2
        by_cases ho2 : ∀ j₂, ρ₀ k₂ b₂ j₂ ≤ ‖(x₂ : Euc 2) - (x_hit k₂ b₂ j₂).1‖
        · rw [hcout k₂ b₂ x₂ ho2]
          exact fun hEq => Set.disjoint_left.mp ((hpImg k₁ b₁ j₁).2.2.2.2.2.1 k₂ b₂ (Ne.symm hkb)) ht1 ⟨x₂, hEq.symm⟩
        · push Not at ho2; obtain ⟨j₂, hj₂⟩ := ho2
          by_cases hi2 : ‖(x₂ : Euc 2) - (x_hit k₂ b₂ j₂).1‖ ≤ 1 / 2 * ρ₀ k₂ b₂ j₂
          · rw [hcin k₂ b₂ j₂ x₂ hi2]
            by_cases hll : l_hit k₁ b₁ j₁ = l_hit k₂ b₂ j₂
            · have hi_ne : (i_hit k₂ b₂ j₂).1 ≠ (i_hit k₁ b₁ j₁).1 := fun h =>
                hkb (by have := hli_inj hll h.symm; injection this with h1' h2'; injection h2' with h3' _; exact Prod.ext h1' h3')
              let i' : Fin (mW (l_hit k₁ b₁ j₁)) := ⟨(i_hit k₂ b₂ j₂).1, by rw [hll]; exact (i_hit k₂ b₂ j₂).2⟩
              have hmem : (m2.sym (l_hit k₂ b₂ j₂)).sphere.parallelPushoff (off _ (i_hit k₂ b₂ j₂)) _ ∈
                  Set.range (gPush (l_hit k₁ b₁ j₁) i').core := by
                dsimp only [i']; generalize_proofs; cases hll
                exact ⟨_, swarmW12ConstPushoffSphere_core _ _ _ _ _⟩
              exact fun hEq => Set.disjoint_left.mp ((hpImg k₁ b₁ j₁).2.2.2.2.2.2.2 i'
                (fun h => hi_ne (congrArg Fin.val h))) ht1 (hEq ▸ hmem)
            · exact fun hEq => Set.disjoint_left.mp ((hpImg k₁ b₁ j₁).2.2.2.2.2.2.1 _ (Ne.symm hll)) ht1
                ⟨(_, off _ _), hEq.symm⟩
          · have ht2 := htmem k₂ b₂ j₂ x₂ (le_of_not_ge hi2) hj₂
            have hh_ne : hCap k₁ b₁ j₁ ≠ hCap k₂ b₂ j₂ := fun h =>
              hkb (((eC k₁ b₁).symm j₁).2.symm.trans ((congrArg (fun q : H_all => q.1.1) h).trans ((eC k₂ b₂).symm j₂).2))
            exact fun hEq => Set.disjoint_left.mp ((hV_pw hh_ne).mono (hpImg k₁ b₁ j₁).2.1 (hpImg k₂ b₂ j₂).2.1)
              ht1 (hEq ▸ ht2) }⟩

end GlobalPipedCaps

/-! ## Section 4: Unconditional M3.3 Cap Transversality Across All `3 × 3` Zones -/

section CapTransversality

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

omit [SecondCountableTopology M] in
private lemma swarmV5Seal_disc_sphere_const_transv_near
    (orient : SmoothOrientation4D M)
    {b : FramedDiskBoundary M K} (F : CInfFramedDisc b) (G : CInfFramedSphere M K)
    (hG_bij : ∀ (y : SphereS2) (w : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (y, w)) ∘ sphereLocalFramedMap4D G y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))))
    (hdisj_bdy : Disjoint (Set.range G.framing) (Set.range b.map))
    (htransv : ∀ (x : ClosedD2) (u : SphereS2), F.core x = G.core u →
      manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D G u)
        x.1 (sphereLocalCoord4D u) ≠ 0)
    {δ_pt : ℝ} (hδ_pos : 0 < δ_pt) :
    let S := {p : ClosedD2 × SphereS2 | F.core p.1 = G.core p.2}
    S.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v : ClosedD2), ‖(v : Euc 2)‖ < ε →
        ∀ (x : ClosedD2) (u : SphereS2), F.core x = G.parallelPushoff v u →
          (∃ p ∈ S, dist x p.1 < δ_pt ∧ dist u p.2 < δ_pt) ∧
          manifoldTransverseSign4D orient (discCoreMap4D F)
            (fun w => G.extMap (sphereLocalParam4D u w, v.1))
            x.1 (sphereLocalCoord4D u) ≠ 0 := by
  classical
  intro S
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨hS_fin, ε_st, hεst_pos, hstab⟩ :=
    sphere_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
      F G hG_bij hdisj_bdy htransv
  let K_far : Set (ClosedD2 × SphereS2) := (⋃ p : S, Metric.ball p.1 δ_pt)ᶜ
  have hKfar_cpt : IsCompact K_far := (isOpen_iUnion fun _ => Metric.isOpen_ball).isClosed_compl.isCompact
  have hpair_cont : Continuous (fun q : (ClosedD2 × SphereS2) × Euc 2 =>
      (F.core q.1.1, G.extMap (q.1.2.1, q.2))) :=
    (F.core.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      (G.contMDiff_extMap.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  obtain ⟨_, V, _, hVo, hKU, h0V, hUV⟩ := generalized_tube_lemma hKfar_cpt isCompact_singleton
    (isClosed_diagonal.isOpen_compl.preimage hpair_cont) (by
      rintro ⟨⟨x, u⟩, w⟩ ⟨hfar, rfl⟩
      change F.core x ≠ G.extMap (u.1, 0)
      rw [G.extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩]
      intro hEq
      exact hfar (Set.mem_iUnion.mpr ⟨⟨(x, u), hEq⟩, Metric.mem_ball_self hδ_pos⟩))
  obtain ⟨ε_nr, hεnr_pos, hεnr_sub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds (h0V rfl))
  refine ⟨hS_fin, min (1 / 4) (min ε_st ε_nr), lt_min (by norm_num) (lt_min hεst_pos hεnr_pos),
    min_le_left _ _, fun v hv x u hEq => ?_⟩
  have hv_q : ‖(v : Euc 2)‖ ≤ 1 / 4 := (lt_of_lt_of_le hv (min_le_left _ _)).le
  have hv_st : ‖(v : Euc 2)‖ < ε_st := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
  have hv_nr : ‖(v : Euc 2)‖ < ε_nr := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, ?_⟩
  · by_contra hnone; push Not at hnone
    have hfar : (x, u) ∈ K_far := by
      intro hmem; rcases Set.mem_iUnion.mp hmem with ⟨p, hp⟩
      have hm := max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hp)
      exact not_lt_of_ge (hnone p.1 p.2 hm.1) hm.2
    have hne : F.core x ≠ G.extMap (u.1, v.1) :=
      hUV (Set.mk_mem_prod (hKU hfar) (hεnr_sub (mem_ball_zero_iff.mpr hv_nr)))
    exact hne (hEq.trans (G.extMap_eq u v).symm)
  · let φ : Euc 3 → Euc 2 := fun _ => v.1
    let G' := normalShearSphere G φ contDiff_const (fun _ => hv_q) hG_bij
    have hG'_core : ∀ y : SphereS2, G'.core y = G.parallelPushoff v y := fun y =>
      (normalShearSphere_core G φ contDiff_const (fun _ => hv_q) hG_bij y).trans (G.extMap_eq y v)
    obtain ⟨e, he_sgn⟩ := hstab φ contDiff_const (fun _ => hv_q) fun y _ =>
      ⟨hv_st, by rw [fderiv_const_apply]; simpa using hεst_pos⟩
    let q : {p : ClosedD2 × SphereS2 | F.core p.1 = G'.core p.2} := ⟨(x, u), hEq.trans (hG'_core u).symm⟩
    have hloc_eq : sphereLocalCoreMap4D G' u = fun w => G.extMap (sphereLocalParam4D u w, v.1) := by
      funext w
      have hmem : sphereLocalParam4D u w ∈ SphereS2 := by
        unfold sphereLocalParam4D; split_ifs
        · exact sphereS2HemispherePlus_mem_sphere w
        · exact sphereS2HemisphereMinusOriented_mem_sphere w
      let ys : SphereS2 := ⟨sphereLocalParam4D u w, hmem⟩
      change G'.extMap (ys.1, 0) = G.extMap (ys.1, v.1)
      rw [G'.extMap_eq ys ⟨0, mem_closedBall_self zero_le_one⟩]
      exact normalShearSphere_core G φ contDiff_const (fun _ => hv_q) hG_bij ys
    have hs := he_sgn (e.symm q)
    rw [Equiv.apply_symm_apply] at hs
    rw [← hloc_eq, hs]
    exact htransv _ _ (e.symm q).2

set_option maxHeartbeats 1200000 in
/-- **Unconditional M3.1 + M3.2 + M3.3 Entry Point (`swarmV5Seal_exists_m3_piped_transverse_caps`)**:
Computes stability tolerances `(δ_off, δ_pole, δ_ρ)` and enlarged closed avoidance sets
`K_seg' ⊇ K_seg` on `#66`'s frozen `(fb, pre, m2)` (respecting ANY user-supplied `K_seg`, `δ_off_req`,
`δ_pole_req`, `δ_ρ_req`!), builds `pd : SwarmV5SealPipedCapsData`, and proves **literal M3.3
`cap_transverse`** across all `3 × 3` zones (`outer`, `tube`, `inner`) — plus strict interiority
of every `outer` and `inner` intersection (zero seam hits)! -/
theorem swarmV5Seal_exists_m3_piped_transverse_caps
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2Core fb pre)
    (K_seg : fb.B.S3.S.κ → Bool → Set (Euc 2))
    (hK_cl : ∀ k b, IsClosed (K_seg k b))
    (hK_avoid : ∀ k l b x y, swarmV5FinalUCore fb k b x = (m2.W' l).core y → x.1 ∉ K_seg k b)
    (δ_off_req δ_pole_req δ_ρ_req : fb.B.S3.S.κ → ℝ)
    (hδ_off_req : ∀ l, 0 < δ_off_req l)
    (hδ_pole_req : ∀ l, 0 < δ_pole_req l)
    (hδ_ρ_req : ∀ l, 0 < δ_ρ_req l) :
    ∃ (pd : SwarmV5SealPipedCapsData fb pre m2 K_seg δ_off_req δ_pole_req δ_ρ_req),
      (∀ k l (b b' : Bool) (x y : ClosedD2), (k, b, x) ≠ (l, b', y) →
        IsManifoldTransverseAt 4 (discCoreMap4D (pd.D_cap k b)) (discCoreMap4D (pd.D_cap l b')) x.1 y.1) ∧
      (∀ k l (b : Bool) (i : Fin (pd.mW l)) (x : ClosedD2) (u : SphereS2),
        swarmV5FinalUCore fb k b x = (m2.sym l).sphere.parallelPushoff (pd.off l i) u →
        (∀ j : Fin (pd.nCap k b), pd.r_loc k b j < ‖(x : Euc 2) - (pd.x_hit k b j).1‖) ∧
        ‖(x : Euc 2)‖ < 1 / 2 ∧
        (∀ k' b' (j' : Fin (pd.nCap k' b')), pd.l_hit k' b' j' = l →
          (pd.i_hit k' b' j').1 = i.1 →
          4 / (pd.c_in k' b' j' * pd.ρ₀ k' b' j') < dist u (pd.u_g l i))) ∧
      (∀ l₁ l₂ (i₁ : Fin (pd.mW l₁)) (i₂ : Fin (pd.mW l₂)) (u₁ u₂ : SphereS2),
        (l₁, i₁.1, u₁) ≠ (l₂, i₂.1, u₂) →
        (m2.sym l₁).sphere.parallelPushoff (pd.off l₁ i₁) u₁ =
          (m2.sym l₂).sphere.parallelPushoff (pd.off l₂ i₂) u₂ →
        (∀ k₁ b₁ (j₁ : Fin (pd.nCap k₁ b₁)), pd.l_hit k₁ b₁ j₁ = l₁ →
          (pd.i_hit k₁ b₁ j₁).1 = i₁.1 →
          4 / (pd.c_in k₁ b₁ j₁ * pd.ρ₀ k₁ b₁ j₁) < dist u₁ (pd.u_g l₁ i₁)) ∧
        (∀ k₂ b₂ (j₂ : Fin (pd.nCap k₂ b₂)), pd.l_hit k₂ b₂ j₂ = l₂ →
          (pd.i_hit k₂ b₂ j₂).1 = i₂.1 →
          4 / (pd.c_in k₂ b₂ j₂ * pd.ρ₀ k₂ b₂ j₂) < dist u₂ (pd.u_g l₂ i₂))) := by
  classical
  let κ := fb.B.S3.S.κ
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  -- Local transversality conversions (`swarmV5SphereCoreAt` → `sphereLocalCoreMap4D`).
  have hUS_tr : ∀ l k (b : Bool) (x : ClosedD2) (u : SphereS2),
      (swarmV5SealUCapDisc fb k b).core x = (m2.sym l).sphere.core u →
      manifoldTransverseSign4D P.orient (discCoreMap4D (swarmV5SealUCapDisc fb k b))
        (sphereLocalCoreMap4D (m2.sym l).sphere u) x.1 (sphereLocalCoord4D u) ≠ 0 := by
    intro l k b x u hEq
    have hEq_at : swarmV5SphereCoreAt (m2.sym l).sphere u 0 =
        discCoreMap4D (swarmV5SealUCapDisc fb k b) x.1 := by
      rw [swarmV5Seal_sphereCoreAt_eq_core, discCoreMap4D_eq_core]; exact hEq.symm
    have hEq_loc : sphereLocalCoreMap4D (m2.sym l).sphere u (sphereLocalCoord4D u) =
        discCoreMap4D (swarmV5SealUCapDisc fb k b) x.1 := by
      rw [swarmV5Seal_sphereLocalCoreMap_eq_core, discCoreMap4D_eq_core]; exact hEq.symm
    rw [manifoldTransverseSign4D_swap P.orient hEq_loc,
      ← swarmV5Seal_sphereCoreAt_transverseSign_ne_zero_iff]
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_at).mpr ?_
    rw [swarmV5SealUCapDisc_map]; exact m2.sym_transverse_U_caps l k b u x
  have hSS_tr : ∀ l₁ l₂ (u₁ u₂ : SphereS2), (l₁, u₁) ≠ (l₂, u₂) →
      (m2.sym l₁).sphere.core u₁ = (m2.sym l₂).sphere.core u₂ →
      manifoldTransverseSign4D P.orient
        (sphereLocalCoreMap4D (m2.sym l₁).sphere u₁)
        (sphereLocalCoreMap4D (m2.sym l₂).sphere u₂)
        (sphereLocalCoord4D u₁) (sphereLocalCoord4D u₂) ≠ 0 := by
    intro l₁ l₂ u₁ u₂ hne hEq
    have h1 : swarmV5SphereCoreAt (m2.sym l₁).sphere u₁ 0 =
        sphereLocalCoreMap4D (m2.sym l₂).sphere u₂ (sphereLocalCoord4D u₂) := by
      rw [swarmV5Seal_sphereCoreAt_eq_core, swarmV5Seal_sphereLocalCoreMap_eq_core]; exact hEq
    have h2 : swarmV5SphereCoreAt (m2.sym l₂).sphere u₂ 0 =
        swarmV5SphereCoreAt (m2.sym l₁).sphere u₁ 0 := by
      rw [swarmV5Seal_sphereCoreAt_eq_core, swarmV5Seal_sphereCoreAt_eq_core]; exact hEq.symm
    rw [← swarmV5Seal_sphereCoreAt_transverseSign_ne_zero_iff,
      manifoldTransverseSign4D_swap P.orient h1.symm,
      ← swarmV5Seal_sphereCoreAt_transverseSign_ne_zero_iff,
      ← manifoldTransverseSign4D_swap P.orient h2]
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient h2.symm).mpr
      (m2.sym_transverse_sym l₁ l₂ u₁ u₂ hne)
  -- Local finiteness of neighbor sets around each `sym l` and each `UCore k b`.
  have hsub_tr : ∀ k (b : Bool), Set.range (swarmV5FinalUCore fb k b) ⊆
      (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.U.meridianA_tubed k).framing ∪
        Set.range (fb.U.meridianB_tubed k).framing := by
    rintro k b _ ⟨x, rfl⟩; cases b
    · exact Or.inl (Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
    · exact Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  let hSym_lf : LocallyFinite fun l => Set.range (m2.sym l).sphere.framing :=
    pre.env_lf.subset m2.sym_framing_sub_env
  let finU (l : κ) : Finset (κ × Bool) :=
    ((swarmV5Seal_lf_finite_inter_compact fb.U.transverse_lf
      (isCompact_range (m2.sym l).sphere.framing.continuous)).prod Set.finite_univ).toFinset
  let finS (l : κ) : Finset κ :=
    (swarmV5Seal_lf_finite_inter_compact hSym_lf
      (isCompact_range (m2.sym l).sphere.framing.continuous)).toFinset
  let finSofU (k : κ) (b : Bool) : Finset κ :=
    (swarmV5Seal_lf_finite_inter_compact hSym_lf
      (isCompact_range (swarmV5FinalUCore fb k b).continuous)).toFinset
  let S_US (l k : κ) (b : Bool) : Set (ClosedD2 × SphereS2) :=
    {p | swarmV5FinalUCore fb k b p.1 = (m2.sym l).sphere.core p.2}
  let S_SS (l₁ l₂ : κ) : Set (SphereS2 × SphereS2) :=
    {p | (l₁, p.1) ≠ (l₂, p.2) ∧ (m2.sym l₁).sphere.core p.1 = (m2.sym l₂).sphere.core p.2}
  have hSUS_fin : ∀ l k b, (S_US l k b).Finite := fun l k b => by
    simpa only [S_US, swarmV5SealUCapDisc_core] using
      (sphere_pert_transverse_stability_disc P.orient P.orient.chartSign_locallyConstant
        (swarmV5SealUCapDisc fb k b) (m2.sym l).sphere (m2.sym l).regular
        (swarmV5Seal_sym_disj_U_bdy m2 l k b) (hUS_tr l k b)).1
  have hSSS_fin : ∀ l₁ l₂, (S_SS l₁ l₂).Finite := fun l₁ l₂ => by
    by_cases hll : l₁ = l₂
    · subst hll
      exact (swarmW10_twoSphere_constPushoff_stability_same P.orient (m2.sym l₁).sphere
        (fun u₁ u₂ hne => hSS_tr l₁ l₁ u₁ u₂ (fun h => hne (congrArg Prod.snd h))) zero_lt_one).1.subset
        fun p hp => ⟨fun h => hp.1 (Prod.ext rfl h), hp.2⟩
    · exact (swarmW10_twoSphere_constPushoff_stability_ne P.orient (m2.sym l₁).sphere (m2.sym l₂).sphere
        (fun u₁ u₂ => hSS_tr l₁ l₂ u₁ u₂ (fun h => hll (congrArg Prod.fst h))) zero_lt_one).1.subset
        fun p hp => hp.2
  have hSUS_ne_pole : ∀ l k b (p : S_US l k b), p.1.2 ≠ symHitPole := fun l k b p h =>
    pre.U_cap_avoid_sym_q k l b p.1.1 (p.2.trans ((congrArg _ h).trans (m2.sym l).hit_eq))
  have hSSS_ne_pole : ∀ l₁ l₂ (p : S_SS l₁ l₂), p.1.1 ≠ symHitPole := fun l₁ l₂ p h => by
    obtain ⟨x₀, hx₀, _, huniq⟩ := m2.sym_hit_unique l₁
    have hhit : (m2.sym l₂).sphere.core p.1.2 = (m2.W' l₁).core x₀ :=
      p.2.2.symm.trans ((congrArg _ h).trans ((m2.sym l₁).hit_eq.trans hx₀.symm))
    by_cases hll : l₁ = l₂
    · subst hll
      exact p.2.1 (by rw [h, (huniq p.1.2 x₀ hhit).1])
    · exact Set.disjoint_left.mp (m2.sym_off_diag l₂ l₁ (Ne.symm hll))
        ((m2.sym l₂).sphere.range_core_subset ⟨p.1.2, rfl⟩) ⟨x₀, hhit.symm⟩
  -- Positive pole clearance `d_pole l` for each `l`.
  let d_pole (l : κ) : ℝ :=
    let d1 := (finU l).fold min 1 fun kb =>
      letI := (hSUS_fin l kb.1 kb.2).fintype
      Finset.univ.fold min 1 fun p : S_US l kb.1 kb.2 => dist p.1.2 symHitPole
    (finS l).fold min d1 fun l' =>
      letI := (hSSS_fin l l').fintype
      Finset.univ.fold min 1 fun p : S_SS l l' => dist p.1.1 symHitPole
  have hdpole_pos : ∀ l, 0 < d_pole l := fun l => by
    dsimp only [d_pole]
    refine swarmV5Seal_fold_min_pos_val _ _ _
      (swarmV5Seal_fold_min_pos_val _ _ _ zero_lt_one fun kb _ =>
        swarmV5Seal_fold_min_pos_val _ _ _ zero_lt_one fun p _ =>
          dist_pos.mpr (hSUS_ne_pole l kb.1 kb.2 p))
      fun l' _ =>
        swarmV5Seal_fold_min_pos_val _ _ _ zero_lt_one fun p _ =>
          dist_pos.mpr (hSSS_ne_pole l l' p)
  have hdpole_le_US : ∀ l k b (p : S_US l k b), d_pole l ≤ dist p.1.2 symHitPole := fun l k b p => by
    have hkb : (k, b) ∈ finU l := by
      dsimp only [finU]; rw [Set.Finite.mem_toFinset]
      exact ⟨⟨(m2.sym l).sphere.core p.1.2, (m2.sym l).sphere.range_core_subset ⟨p.1.2, rfl⟩,
        hsub_tr k b ⟨p.1.1, p.2⟩⟩, Set.mem_univ _⟩
    have h1 : d_pole l ≤ (finU l).fold min 1 (fun kb =>
        letI := (hSUS_fin l kb.1 kb.2).fintype
        Finset.univ.fold min 1 fun q : S_US l kb.1 kb.2 => dist q.1.2 symHitPole) :=
      swarmV5Seal_fold_min_le_init _ _ _
    have h2 : (finU l).fold min 1 (fun kb =>
        letI := (hSUS_fin l kb.1 kb.2).fintype
        Finset.univ.fold min 1 fun q : S_US l kb.1 kb.2 => dist q.1.2 symHitPole) ≤
        letI := (hSUS_fin l k b).fintype
        Finset.univ.fold min 1 fun q : S_US l k b => dist q.1.2 symHitPole :=
      swarmV5Seal_fold_min_le_mem _ _ _ hkb
    let _ : Fintype (S_US l k b) := (hSUS_fin l k b).fintype
    have h3 : (Finset.univ.fold min 1 fun q : S_US l k b => dist q.1.2 symHitPole) ≤ dist p.1.2 symHitPole :=
      swarmV5Seal_fold_min_le_mem Finset.univ 1 (fun q : S_US l k b => dist q.1.2 symHitPole) (Finset.mem_univ p)
    exact (h1.trans h2).trans h3
  have hdpole_le_SS : ∀ l l' (p : S_SS l l'), d_pole l ≤ dist p.1.1 symHitPole := fun l l' p => by
    have hl' : l' ∈ finS l := by
      dsimp only [finS]; rw [Set.Finite.mem_toFinset]
      exact ⟨(m2.sym l).sphere.core p.1.1, (m2.sym l).sphere.range_core_subset ⟨p.1.1, rfl⟩,
        (m2.sym l').sphere.range_core_subset ⟨p.1.2, p.2.2.symm⟩⟩
    have h1 : d_pole l ≤
        (letI := (hSSS_fin l l').fintype
         Finset.univ.fold min 1 fun q : S_SS l l' => dist q.1.1 symHitPole) :=
      swarmV5Seal_fold_min_le_mem _ _ _ hl'
    let _ : Fintype (S_SS l l') := (hSSS_fin l l').fintype
    have h2 : (Finset.univ.fold min 1 fun q : S_SS l l' => dist q.1.1 symHitPole) ≤ dist p.1.1 symHitPole :=
      swarmV5Seal_fold_min_le_mem Finset.univ 1 (fun q : S_SS l l' => dist q.1.1 symHitPole) (Finset.mem_univ p)
    exact h1.trans h2
  -- Per-cap `U ∩ W'` hit set and positive clearance `δ_x k b` from all `S_US l k b` (`l ∈ finSofU k b`).
  let finWofU (k : κ) (b : Bool) : Finset κ :=
    (swarmV5Seal_lf_finite_inter_compact m2.hW'_lf
      (isCompact_range (swarmV5FinalUCore fb k b).continuous)).toFinset
  let X_W (k : κ) (b : Bool) : Set ClosedD2 :=
    ⋃ l ∈ finWofU k b, Prod.fst '' {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = (m2.W' l).core p.2}
  have hXW_fin : ∀ k b, (X_W k b).Finite := fun k b =>
    (finWofU k b).finite_toSet.biUnion fun l _ => (swarmV5Seal_cap_W'_hits_finite m2 k l b).image _
  let X_S (k : κ) (b : Bool) : Set ClosedD2 :=
    ⋃ l ∈ finSofU k b, Prod.fst '' S_US l k b
  have hXS_fin : ∀ k b, (X_S k b).Finite := fun k b =>
    (finSofU k b).finite_toSet.biUnion fun l _ => (hSUS_fin l k b).image _
  have hXWS_disj : ∀ k b, Disjoint (X_W k b) (X_S k b) := fun k b => Set.disjoint_left.mpr fun x h1 h2 => by
    rcases Set.mem_iUnion₂.mp h1 with ⟨l, _, ⟨⟨_, y⟩, hUW, rfl⟩⟩
    rcases Set.mem_iUnion₂.mp h2 with ⟨m, _, ⟨⟨_, u⟩, hUS, rfl⟩⟩
    exact swarmV5Seal_cap_avoid_sym_W'_inter m2 hUW hUS
  have hδx_ex : ∀ k b, ∃ δ : ℝ, 0 < δ ∧
      ∀ {x₁ x₂ : ClosedD2}, x₁ ∈ X_W k b → x₂ ∈ X_S k b → δ < dist x₁.1 x₂.1 := fun k b => by
    letI : Fintype (X_W k b) := (hXW_fin k b).fintype
    letI : Fintype (X_S k b) := (hXS_fin k b).fintype
    let d0 : ℝ := Finset.univ.fold min 1 (fun p : X_W k b × X_S k b => dist p.1.1.1 p.2.1.1)
    have hd0 : 0 < d0 := swarmV5Seal_fold_min_pos_val Finset.univ 1 _ zero_lt_one fun p _ =>
      dist_pos.mpr fun h => Set.disjoint_left.mp (hXWS_disj k b) p.1.2 (Subtype.ext h ▸ p.2.2)
    refine ⟨d0 / 2, half_pos hd0, fun {x₁ x₂} h1 h2 => ?_⟩
    have hle : d0 ≤ dist x₁.1 x₂.1 :=
      swarmV5Seal_fold_min_le_mem Finset.univ 1 _ (Finset.mem_univ (⟨x₁, h1⟩, ⟨x₂, h2⟩))
    linarith
  choose δ_x hδx_pos hδx_lt using hδx_ex
  -- Enlarged closed avoidance set `K_seg' k b` containing `K_seg`, `USegSet` points (actually `U ∩ U` hits!),
  -- and `closedBall p.1 (δ_x k b)` around every `UCore k b ∩ sym l` hit!
  let U_dp (k : κ) (b : Bool) : Set (Euc 2) :=
    {x : Euc 2 | ∃ x' : ClosedD2, x'.1 = x ∧ ∃ (l : κ) (b' : Bool) (y : ClosedD2),
      (k, b, x') ≠ (l, b', y) ∧ swarmV5FinalUCore fb k b x' = swarmV5FinalUCore fb l b' y}
  have hUdp_fin : ∀ k b, (U_dp k b).Finite := fun k b => by
    let L_u : Set κ := {l | (Set.range (swarmV5FinalUCore fb k b) ∩
      ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.U.meridianA_tubed l).framing ∪
        Set.range (fb.U.meridianB_tubed l).framing)).Nonempty}
    have hLu_fin : L_u.Finite :=
      swarmV5Seal_lf_finite_inter_compact fb.U.transverse_lf (isCompact_range (swarmV5FinalUCore fb k b).continuous)
    have hlt_half : ∀ {k₁ l₁ : κ} {b₁ b₂ : Bool} {x₁ y₁ : ClosedD2},
        (k₁, b₁, x₁) ≠ (l₁, b₂, y₁) →
        swarmV5FinalUCore fb k₁ b₁ x₁ = swarmV5FinalUCore fb l₁ b₂ y₁ → ‖(x₁ : Euc 2)‖ < 1 / 2 := by
      intro k₁ l₁ b₁ b₂ x₁ y₁ hne hEq; by_contra hge; push Not at hge
      let p₀ : StandardHandle := (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)
      let q₀ : StandardHandle := (y₁, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hx_r : swarmV5FinalUCore fb k₁ b₁ x₁ = fb.B.S3.pkg.rawMeridianFraming k₁ b₁ p₀ := by
        cases b₁; exact fb.U.meridianA_tubed_outer_eq k₁ p₀ hge; exact fb.U.meridianB_tubed_outer_eq k₁ p₀ hge
      have hq_r : (if b₂ then (fb.U.meridianB_tubed l₁).framing else (fb.U.meridianA_tubed l₁).framing) q₀ =
          fb.B.S3.pkg.rawMeridianFraming k₁ b₁ p₀ := by
        have : (if b₂ then (fb.U.meridianB_tubed l₁).framing else (fb.U.meridianA_tubed l₁).framing) q₀ =
            swarmV5FinalUCore fb l₁ b₂ y₁ := by cases b₂ <;> rfl
        rw [this, ← hEq, hx_r]
      rcases fb.U.cap_cases l₁ b₂ q₀ with hraw | hadd
      · rw [hq_r] at hraw
        by_cases hk : k₁ = l₁
        · subst hk; by_cases hb : b₁ = b₂
          · subst hb
            have hpq : p₀ = q₀ := by
              cases b₁; exact fb.B.S3.pkg.meridianA_framing_injective k₁ hraw
              exact fb.B.S3.pkg.meridianB_framing_injective k₁ hraw
            exact hne (by have : x₁ = y₁ := congrArg Prod.fst hpq; subst this; rfl)
          · cases b₁ <;> cases b₂
            · exact hb rfl
            · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k₁).meridians_disjoint ⟨p₀, rfl⟩ ⟨q₀, hraw.symm⟩
            · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k₁).meridians_disjoint ⟨q₀, hraw.symm⟩ ⟨p₀, rfl⟩
            · exact hb rfl
        · exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hk)
            (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k₁ b₁ ⟨p₀, rfl⟩)
            (hraw ▸ fb.B.S3.pkg.rawMeridianFraming_subset_imgBall l₁ b₂ ⟨q₀, rfl⟩)
      · rw [hq_r] at hadd
        exact Set.disjoint_left.mp (fb.U.added_outer_meridian l₁ k₁ b₂ b₁) hadd ⟨p₀, hge, rfl⟩
    have hpf : ∀ l (b' : Bool),
        ({p : ClosedD2 × ClosedD2 | (k, b, p.1) ≠ (l, b', p.2) ∧
          swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2}).Finite := fun l b' => by
      by_cases hkb : (k, b) = (l, b')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
        have hres := disc_pert_transverse_stability_self P.orient P.orient.chartSign_locallyConstant
          (swarmV5SealUCapDisc fb k b) (swarmV5SealUCapDisc_bij fb k b)
          (fun x y hne hEq => by
            rw [swarmV5SealUCapDisc_core] at hEq
            have hne' : (k, b, x) ≠ (k, b, y) := fun h => hne (congrArg (fun q => q.2.2) h)
            exact ⟨by linarith [hlt_half hne' hEq], by linarith [hlt_half hne'.symm hEq.symm]⟩)
          (fun x y hne hEq =>
            (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
              (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
              (by
                rw [swarmV5SealUCapDisc_map]
                exact fb.U.cap_transverse k k b b x y (fun h => hne (congrArg (fun q => q.2.2) h))))
        exact hres.1.subset fun p hp => ⟨fun h => hp.1 (by rw [h]), by simpa only [swarmV5SealUCapDisc_core] using hp.2⟩
      · have hres := disc_pert_transverse_stability_disc P.orient P.orient.chartSign_locallyConstant
          (swarmV5SealUCapDisc fb k b) (swarmV5SealUCapDisc_bij fb k b) (swarmV5SealUCapDisc fb l b')
          (fun x y hEq => by
            rw [swarmV5SealUCapDisc_core, swarmV5SealUCapDisc_core] at hEq
            have hne' : (k, b, x) ≠ (l, b', y) := fun h =>
              hkb (by injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)
            exact ⟨by linarith [hlt_half hne' hEq], by linarith [hlt_half hne'.symm hEq.symm]⟩)
          (fun x y hEq =>
            (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
              (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
              (by rw [swarmV5SealUCapDisc_map, swarmV5SealUCapDisc_map]
                  exact fb.U.cap_transverse k l b b' x y fun h =>
                    hkb (by injection h with h1 h2; injection h2 with h3 _; exact Prod.ext h1 h3)))
        exact hres.1.subset fun p hp => by
          change (swarmV5SealUCapDisc fb k b).core p.1 = (swarmV5SealUCapDisc fb l b').core p.2
          rw [swarmV5SealUCapDisc_core, swarmV5SealUCapDisc_core]; exact hp.2
    refine (hLu_fin.biUnion fun l _ => Set.finite_iUnion fun b' =>
      (hpf l b').image (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2))).subset ?_
    rintro x ⟨x', rfl, l, b', y, hne, hEq⟩
    exact Set.mem_iUnion₂.mpr ⟨l, ⟨_, ⟨x', rfl⟩, hsub_tr l b' ⟨y, hEq.symm⟩⟩,
      Set.mem_iUnion.mpr ⟨b', ⟨(x', y), ⟨hne, hEq⟩, rfl⟩⟩⟩
  let K_seg' (k : κ) (b : Bool) : Set (Euc 2) :=
    K_seg k b ∪ U_dp k b ∪ ⋃ x ∈ X_S k b, Metric.closedBall x.1 (δ_x k b)
  have hK'_cl : ∀ k b, IsClosed (K_seg' k b) := fun k b =>
    ((hK_cl k b).union (hUdp_fin k b).isClosed).union
      ((hXS_fin k b).isCompact_biUnion (fun x _ => isCompact_closedBall x.1 (δ_x k b))).isClosed
  have hK'_avoid : ∀ k l b x y, swarmV5FinalUCore fb k b x = (m2.W' l).core y → x.1 ∉ K_seg' k b := by
    intro k l b x y hEq hmem
    rcases hmem with (h1 | h2) | h3
    · exact hK_avoid k l b x y hEq h1
    · rcases h2 with ⟨x', hx', l', b', y', hne, hUU⟩
      have hxx : x' = x := Subtype.ext hx'; subst hxx
      exact m2.W'_avoid_U_segs k l b x (swarmV5Seal_finalU_dp_mem_segSet fb hne hUU) ⟨y, hEq.symm⟩
    · rcases Set.mem_iUnion₂.mp h3 with ⟨xs, hxs, hball⟩
      have hxW : x ∈ X_W k b := by
        refine Set.mem_iUnion₂.mpr ⟨l, ?_, ⟨(x, y), hEq, rfl⟩⟩
        dsimp only [finWofU]; rw [Set.Finite.mem_toFinset]
        exact ⟨_, ⟨x, rfl⟩, (m2.W' l).range_core_subset ⟨y, hEq.symm⟩⟩
      exact not_lt_of_ge (Metric.mem_closedBall.mp hball) (hδx_lt k b hxW hxs)
  -- Per-pair stability epsilons `ε_US l k b` and `ε_SS l₁ l₂`.
  have hStab_US : ∀ l k b, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ v : ClosedD2, ‖(v : Euc 2)‖ < ε → ∀ (x : ClosedD2) (u : SphereS2),
        swarmV5FinalUCore fb k b x = (m2.sym l).sphere.parallelPushoff v u →
        (∃ p ∈ S_US l k b, dist x.1 p.1.1 < δ_x k b ∧ dist u p.2 < d_pole l / 4) ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D (swarmV5SealUCapDisc fb k b))
          (fun w => (m2.sym l).sphere.extMap (sphereLocalParam4D u w, v.1))
          x.1 (sphereLocalCoord4D u) ≠ 0 := fun l k b => by
    obtain ⟨_, ε, hε_pos, hε_le, hspec⟩ :=
      swarmV5Seal_disc_sphere_const_transv_near P.orient (swarmV5SealUCapDisc fb k b)
        (m2.sym l).sphere (m2.sym l).regular (swarmV5Seal_sym_disj_U_bdy m2 l k b)
        (hUS_tr l k b) (lt_min (hδx_pos k b) (div_pos (hdpole_pos l) (by norm_num : (0 : ℝ) < 4)))
    refine ⟨ε, hε_pos, hε_le, fun v hv x u hEq => ?_⟩
    obtain ⟨⟨p, hp, hdx, hdu⟩, htr⟩ := hspec v hv x u (by simpa only [swarmV5SealUCapDisc_core] using hEq)
    exact ⟨⟨p, by simpa only [S_US, swarmV5SealUCapDisc_core] using hp,
      lt_of_lt_of_le hdx (min_le_left _ _), lt_of_lt_of_le hdu (min_le_right _ _)⟩, htr⟩
  choose ε_US hεUS_pos _ hεUS_spec using hStab_US
  have hStab_SS : ∀ l₁ l₂, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (v₁ v₂ : ClosedD2), ‖(v₁ : Euc 2)‖ < ε → ‖(v₂ : Euc 2)‖ < ε →
        ∀ (u₁ u₂ : SphereS2), (l₁, v₁, u₁) ≠ (l₂, v₂, u₂) →
        (m2.sym l₁).sphere.parallelPushoff v₁ u₁ = (m2.sym l₂).sphere.parallelPushoff v₂ u₂ →
        (∃ p ∈ S_SS l₁ l₂, dist u₁ p.1 < d_pole l₁ / 4 ∧ dist u₂ p.2 < d_pole l₂ / 4) ∧
        manifoldTransverseSign4D P.orient
          (fun w => (m2.sym l₁).sphere.extMap (sphereLocalParam4D u₁ w, v₁.1))
          (fun w => (m2.sym l₂).sphere.extMap (sphereLocalParam4D u₂ w, v₂.1))
          (sphereLocalCoord4D u₁) (sphereLocalCoord4D u₂) ≠ 0 := fun l₁ l₂ => by
    let δ := min (d_pole l₁ / 4) (d_pole l₂ / 4)
    have hδ : 0 < δ := lt_min (by linarith [hdpole_pos l₁]) (by linarith [hdpole_pos l₂])
    by_cases hll : l₁ = l₂
    · subst hll
      obtain ⟨_, ε, hε_pos, hε_le, hne_v, heq_v⟩ :=
        swarmW10_twoSphere_constPushoff_stability_same P.orient (m2.sym l₁).sphere
          (fun u₁ u₂ hne => hSS_tr l₁ l₁ u₁ u₂ (fun h => hne (congrArg Prod.snd h))) hδ
      refine ⟨ε, hε_pos, hε_le, fun v₁ v₂ hv₁ hv₂ u₁ u₂ hne hEq => ?_⟩
      by_cases hvv : v₁ = v₂
      · subst hvv
        have huu : u₁ ≠ u₂ := fun h => hne (by subst h; rfl)
        obtain ⟨e, hdist, hsgn⟩ := heq_v v₁ hv₁
        let q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧
            (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₁).sphere.parallelPushoff v₁ q.2} :=
          ⟨(u₁, u₂), huu, hEq⟩
        have hd := hdist (e.symm q); have hs := hsgn (e.symm q)
        rw [Equiv.apply_symm_apply] at hd hs
        exact ⟨⟨(e.symm q).1, ⟨fun h => (e.symm q).2.1 (congrArg Prod.snd h), (e.symm q).2.2⟩,
          lt_of_lt_of_le hd.1 (min_le_left _ _), lt_of_lt_of_le hd.2 (min_le_right _ _)⟩,
          hs.symm ▸ hSS_tr l₁ l₁ _ _ (fun h => (e.symm q).2.1 (congrArg Prod.snd h)) (e.symm q).2.2⟩
      · obtain ⟨e, hdist, hsgn⟩ := hne_v v₁ v₂ hv₁ hv₂ hvv
        let q : {q : SphereS2 × SphereS2 |
            (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₁).sphere.parallelPushoff v₂ q.2} :=
          ⟨(u₁, u₂), hEq⟩
        have hd := hdist (e.symm q); have hs := hsgn (e.symm q)
        rw [Equiv.apply_symm_apply] at hd hs
        exact ⟨⟨(e.symm q).1, ⟨fun h => (e.symm q).2.1 (congrArg Prod.snd h), (e.symm q).2.2⟩,
          lt_of_lt_of_le hd.1 (min_le_left _ _), lt_of_lt_of_le hd.2 (min_le_right _ _)⟩,
          hs.symm ▸ hSS_tr l₁ l₁ _ _ (fun h => (e.symm q).2.1 (congrArg Prod.snd h)) (e.symm q).2.2⟩
    · obtain ⟨_, ε, hε_pos, hε_le, hspec⟩ :=
        swarmW10_twoSphere_constPushoff_stability_ne P.orient (m2.sym l₁).sphere (m2.sym l₂).sphere
          (fun u₁ u₂ => hSS_tr l₁ l₂ u₁ u₂ (fun h => hll (congrArg Prod.fst h))) hδ
      refine ⟨ε, hε_pos, hε_le, fun v₁ v₂ hv₁ hv₂ u₁ u₂ _ hEq => ?_⟩
      obtain ⟨e, hdist, hsgn⟩ := hspec v₁ v₂ hv₁ hv₂
      let q : {q : SphereS2 × SphereS2 |
          (m2.sym l₁).sphere.parallelPushoff v₁ q.1 = (m2.sym l₂).sphere.parallelPushoff v₂ q.2} :=
        ⟨(u₁, u₂), hEq⟩
      have hd := hdist (e.symm q); have hs := hsgn (e.symm q)
      rw [Equiv.apply_symm_apply] at hd hs
      exact ⟨⟨(e.symm q).1, ⟨fun h => hll (congrArg Prod.fst h), (e.symm q).2⟩,
        lt_of_lt_of_le hd.1 (min_le_left _ _), lt_of_lt_of_le hd.2 (min_le_right _ _)⟩,
        hs.symm ▸ hSS_tr l₁ l₂ _ _ (fun h => hll (congrArg Prod.fst h)) (e.symm q).2⟩
  choose ε_SS hεSS_pos _ hεSS_spec using hStab_SS
  -- Symmetric tolerance `δ_off l`, `δ_pole l`, `δ_ρ l`.
  let δ_off (l : κ) : ℝ :=
    let b1 := (finU l).fold min (δ_off_req l) fun kb => ε_US l kb.1 kb.2
    (finS l).fold min b1 fun l' => min (ε_SS l l') (ε_SS l' l)
  let δ_pole (l : κ) : ℝ := min (δ_pole_req l) (d_pole l / 4)
  let δ_ρ (l : κ) : ℝ := min (δ_ρ_req l) (d_pole l / 4)
  have hδoff_pos : ∀ l, 0 < δ_off l := fun l => by
    dsimp only [δ_off]
    exact swarmV5Seal_fold_min_pos_val _ _ _
      (swarmV5Seal_fold_min_pos_val _ _ _ (hδ_off_req l) fun kb _ => hεUS_pos l kb.1 kb.2)
      fun l' _ => lt_min (hεSS_pos l l') (hεSS_pos l' l)
  have hδoff_le_req : ∀ l, δ_off l ≤ δ_off_req l := fun l =>
    (swarmV5Seal_fold_min_le_init _ _ _).trans (swarmV5Seal_fold_min_le_init _ _ _)
  have hδoff_le_US : ∀ {l k b}, (k, b) ∈ finU l → δ_off l ≤ ε_US l k b := fun {l k b} hkb =>
    (swarmV5Seal_fold_min_le_init _ _ _).trans (swarmV5Seal_fold_min_le_mem _ _ _ hkb)
  have hδoff_le_SS1 : ∀ {l₁ l₂}, l₂ ∈ finS l₁ → δ_off l₁ ≤ ε_SS l₁ l₂ := fun {l₁ l₂} hl₂ =>
    (swarmV5Seal_fold_min_le_mem _ _ _ hl₂).trans (min_le_left _ _)
  have hδoff_le_SS2 : ∀ {l₁ l₂}, l₁ ∈ finS l₂ → δ_off l₂ ≤ ε_SS l₁ l₂ := fun {l₁ l₂} hl₁ =>
    (swarmV5Seal_fold_min_le_mem _ _ _ hl₁).trans (min_le_right _ _)
  obtain ⟨pd'⟩ := swarmV5Seal_exists_clean_piped_caps fb pre m2 K_seg' hK'_cl hK'_avoid
    δ_off δ_pole δ_ρ hδoff_pos
    (fun l => lt_min (hδ_pole_req l) (by linarith [hdpole_pos l]))
    (fun l => lt_min (hδ_ρ_req l) (by linarith [hdpole_pos l]))
  -- Weaken tolerances of `pd'` back to `(K_seg, δ_off_req, δ_pole_req, δ_ρ_req)`.
  let pd : SwarmV5SealPipedCapsData fb pre m2 K_seg δ_off_req δ_pole_req δ_ρ_req :=
    { mW := pd'.mW, off := pd'.off, off_x0_pos := pd'.off_x0_pos, off_x1_zero := pd'.off_x1_zero
      off_pos := pd'.off_pos, off_lt := fun l i => lt_of_lt_of_le (pd'.off_lt l i) (hδoff_le_req l)
      off_le_quarter := pd'.off_le_quarter, off_inj := pd'.off_inj
      u_g := pd'.u_g, u_g_close := fun l i => lt_of_lt_of_le (pd'.u_g_close l i) (min_le_left _ _)
      nCap := pd'.nCap, x_hit := pd'.x_hit, y_hit := pd'.y_hit, l_hit := pd'.l_hit, i_hit := pd'.i_hit
      hit_eq := pd'.hit_eq, hit_cover := pd'.hit_cover, li_inj := pd'.li_inj, x_hit_inj := pd'.x_hit_inj
      ρ₀ := pd'.ρ₀, r_loc := pd'.r_loc, c_in := pd'.c_in, flip_b := pd'.flip_b
      ρ₀_pos := pd'.ρ₀_pos, ρ₀_lt_rloc := pd'.ρ₀_lt_rloc, c_in_pos := pd'.c_in_pos
      seam_small := fun k b j => lt_of_lt_of_le (pd'.seam_small k b j) (min_le_left _ _)
      ρ₀_lt_δρ := fun k b j => lt_of_lt_of_le (pd'.ρ₀_lt_δρ k b j) (min_le_left _ _)
      rloc_lt_half := pd'.rloc_lt_half, rloc_pw_disj := pd'.rloc_pw_disj
      rloc_disj_K := fun k b j => (pd'.rloc_disj_K k b j).mono_right (Set.subset_union_left.trans Set.subset_union_left)
      D_cap := pd'.D_cap, D_cap_bij := pd'.D_cap_bij, D_cap_outer_eq := pd'.D_cap_outer_eq
      pipeImg := pd'.pipeImg, pipeImg_sub_W' := pd'.pipeImg_sub_W', pipeImg_pw_disj := pd'.pipeImg_pw_disj
      pipeImg_avoid_bodyPunc := pd'.pipeImg_avoid_bodyPunc, pipeImg_avoid_collar := pd'.pipeImg_avoid_collar
      pipeImg_avoid_outer_meridian := pd'.pipeImg_avoid_outer_meridian
      D_cap_inner_framing_cases := pd'.D_cap_inner_framing_cases
      D_cap_whitney_clear := pd'.D_cap_whitney_clear
      D_cap_core_outer := pd'.D_cap_core_outer, D_cap_map_outer_ev := pd'.D_cap_map_outer_ev
      D_cap_core_inner := pd'.D_cap_core_inner, D_cap_map_inner_ev := pd'.D_cap_map_inner_ev
      D_cap_tube_mem := pd'.D_cap_tube_mem, D_cap_tube_disj := pd'.D_cap_tube_disj }
  have hUS_hit_info : ∀ k l (b : Bool) (i : Fin (pd'.mW l)) (x : ClosedD2) (u : SphereS2),
      swarmV5FinalUCore fb k b x = (m2.sym l).sphere.parallelPushoff (pd'.off l i) u →
      (∀ j : Fin (pd'.nCap k b), pd'.r_loc k b j < ‖(x : Euc 2) - (pd'.x_hit k b j).1‖) ∧
      ‖(x : Euc 2)‖ < 1 / 2 ∧
      d_pole l / 2 < dist u (pd'.u_g l i) ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (swarmV5SealUCapDisc fb k b))
        (fun w => (m2.sym l).sphere.extMap (sphereLocalParam4D u w, (pd'.off l i).1))
        x.1 (sphereLocalCoord4D u) ≠ 0 := by
    intro k l b i x u hEq
    have hkb : (k, b) ∈ finU l := by
      dsimp only [finU]; rw [Set.Finite.mem_toFinset]
      exact ⟨⟨_, ⟨(u, pd'.off l i), rfl⟩, hsub_tr k b ⟨x, hEq⟩⟩, Set.mem_univ _⟩
    obtain ⟨⟨p, hp, hdx, hdu⟩, htr⟩ :=
      hεUS_spec l k b (pd'.off l i) (lt_of_lt_of_le (pd'.off_lt l i) (hδoff_le_US hkb)) x u hEq
    have hp_in_XS : p.1 ∈ X_S k b := by
      refine Set.mem_iUnion₂.mpr ⟨l, ?_, ⟨p, hp, rfl⟩⟩
      dsimp only [finSofU]; rw [Set.Finite.mem_toFinset]
      exact ⟨_, ⟨p.1, rfl⟩, (m2.sym l).sphere.range_core_subset ⟨p.2, hp.symm⟩⟩
    have hx_in_K' : x.1 ∈ K_seg' k b :=
      Or.inr (Set.mem_iUnion₂.mpr ⟨p.1, hp_in_XS, Metric.mem_closedBall.mpr hdx.le⟩)
    have hx_half : ‖(x : Euc 2)‖ < 1 / 2 := by
      by_contra hge; push Not at hge
      let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hraw : swarmV5FinalUCore fb k b x = fb.B.S3.pkg.rawMeridianFraming k b p0 := by
        cases b; exact fb.U.meridianA_tubed_outer_eq k p0 hge; exact fb.U.meridianB_tubed_outer_eq k p0 hge
      exact Set.disjoint_left.mp (m2.sym_avoid_outer_meridian l k b)
        ⟨(u, pd'.off l i), rfl⟩ ⟨p0, hge, hraw.symm.trans hEq⟩
    have hdu_g : d_pole l / 2 < dist u (pd'.u_g l i) := by
      have hp_d := hdpole_le_US l k b ⟨p, hp⟩
      have hug_d : dist (pd'.u_g l i) symHitPole < d_pole l / 4 :=
        lt_of_lt_of_le (pd'.u_g_close l i) (min_le_right _ _)
      have ht1 := dist_triangle p.2 u symHitPole
      have ht2 := dist_triangle u (pd'.u_g l i) symHitPole
      rw [dist_comm p.2 u] at ht1; linarith
    refine ⟨fun j => ?_, hx_half, hdu_g, htr⟩
    by_contra hle; push Not at hle
    exact Set.disjoint_left.mp (pd'.rloc_disj_K k b j)
      (by rwa [Metric.mem_closedBall, dist_eq_norm]) hx_in_K'
  have hSS_hit_info : ∀ l₁ l₂ (i₁ : Fin (pd'.mW l₁)) (i₂ : Fin (pd'.mW l₂)) (u₁ u₂ : SphereS2),
      (l₁, i₁.1, u₁) ≠ (l₂, i₂.1, u₂) →
      (m2.sym l₁).sphere.parallelPushoff (pd'.off l₁ i₁) u₁ =
        (m2.sym l₂).sphere.parallelPushoff (pd'.off l₂ i₂) u₂ →
      d_pole l₁ / 2 < dist u₁ (pd'.u_g l₁ i₁) ∧ d_pole l₂ / 2 < dist u₂ (pd'.u_g l₂ i₂) ∧
      manifoldTransverseSign4D P.orient
        (fun w => (m2.sym l₁).sphere.extMap (sphereLocalParam4D u₁ w, (pd'.off l₁ i₁).1))
        (fun w => (m2.sym l₂).sphere.extMap (sphereLocalParam4D u₂ w, (pd'.off l₂ i₂).1))
        (sphereLocalCoord4D u₁) (sphereLocalCoord4D u₂) ≠ 0 := by
    intro l₁ l₂ i₁ i₂ u₁ u₂ hne hEq
    have hl2 : l₂ ∈ finS l₁ := by
      dsimp only [finS]; rw [Set.Finite.mem_toFinset]
      exact ⟨_, ⟨(u₁, pd'.off l₁ i₁), rfl⟩, ⟨(u₂, pd'.off l₂ i₂), hEq.symm⟩⟩
    have hl1 : l₁ ∈ finS l₂ := by
      dsimp only [finS]; rw [Set.Finite.mem_toFinset]
      exact ⟨_, ⟨(u₂, pd'.off l₂ i₂), rfl⟩, ⟨(u₁, pd'.off l₁ i₁), hEq⟩⟩
    have hne_v : (l₁, pd'.off l₁ i₁, u₁) ≠ (l₂, pd'.off l₂ i₂, u₂) := fun h => by
      injection h with hl hvu; subst hl; injection hvu with hv hu
      exact hne (by rw [congrArg Fin.val (pd'.off_inj l₁ hv), hu])
    obtain ⟨⟨p, hp, hd1, hd2⟩, htr⟩ := hεSS_spec l₁ l₂ (pd'.off l₁ i₁) (pd'.off l₂ i₂)
      (lt_of_lt_of_le (pd'.off_lt l₁ i₁) (hδoff_le_SS1 hl2))
      (lt_of_lt_of_le (pd'.off_lt l₂ i₂) (hδoff_le_SS2 hl1)) u₁ u₂ hne_v hEq
    have hp1 := hdpole_le_SS l₁ l₂ ⟨p, hp⟩
    have hp2 := hdpole_le_SS l₂ l₁ ⟨(p.2, p.1), fun h => hp.1 h.symm, hp.2.symm⟩
    have hg1 : dist (pd'.u_g l₁ i₁) symHitPole < d_pole l₁ / 4 :=
      lt_of_lt_of_le (pd'.u_g_close l₁ i₁) (min_le_right _ _)
    have hg2 : dist (pd'.u_g l₂ i₂) symHitPole < d_pole l₂ / 4 :=
      lt_of_lt_of_le (pd'.u_g_close l₂ i₂) (min_le_right _ _)
    have ht1a := dist_triangle p.1 u₁ symHitPole; rw [dist_comm p.1 u₁] at ht1a
    have ht1b := dist_triangle u₁ (pd'.u_g l₁ i₁) symHitPole
    have ht2a := dist_triangle p.2 u₂ symHitPole; rw [dist_comm p.2 u₂] at ht2a
    have ht2b := dist_triangle u₂ (pd'.u_g l₂ i₂) symHitPole
    exact ⟨by linarith, by linarith, htr⟩
  refine ⟨pd, ?_, ?_, ?_⟩
  · -- Literal `cap_transverse` across all `3 × 3` zones!
    intro k₁ k₂ b₁ b₂ x₁ x₂ hne hEq_map
    have hEq : (pd'.D_cap k₁ b₁).core x₁ = (pd'.D_cap k₂ b₂).core x₂ := by
      simpa only [discCoreMap4D_eq_core] using hEq_map
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map).mp ?_ hEq_map
    by_cases ho1 : ∀ j₁, pd'.ρ₀ k₁ b₁ j₁ ≤ ‖(x₁ : Euc 2) - (pd'.x_hit k₁ b₁ j₁).1‖
    · by_cases ho2 : ∀ j₂, pd'.ρ₀ k₂ b₂ j₂ ≤ ‖(x₂ : Euc 2) - (pd'.x_hit k₂ b₂ j₂).1‖
      · -- outer × outer
        rw [pd'.D_cap_core_outer k₁ b₁ x₁ ho1, pd'.D_cap_core_outer k₂ b₂ x₂ ho2] at hEq
        have hx1_out : ∀ j₁, pd'.ρ₀ k₁ b₁ j₁ < ‖(x₁ : Euc 2) - (pd'.x_hit k₁ b₁ j₁).1‖ := fun j₁ => by
          by_contra hle; push Not at hle
          exact Set.disjoint_left.mp (pd'.rloc_disj_K k₁ b₁ j₁)
            (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [pd'.ρ₀_lt_rloc k₁ b₁ j₁])
            (Or.inl (Or.inr ⟨x₁, rfl, k₂, b₂, x₂, hne, hEq⟩))
        have hx2_out : ∀ j₂, pd'.ρ₀ k₂ b₂ j₂ < ‖(x₂ : Euc 2) - (pd'.x_hit k₂ b₂ j₂).1‖ := fun j₂ => by
          by_contra hle; push Not at hle
          exact Set.disjoint_left.mp (pd'.rloc_disj_K k₂ b₂ j₂)
            (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [pd'.ρ₀_lt_rloc k₂ b₂ j₂])
            (Or.inl (Or.inr ⟨x₂, rfl, k₁, b₁, x₁, hne.symm, hEq.symm⟩))
        have hlt1 : ‖(x₁ : Euc 2)‖ < 1 := by
          by_contra hge; push Not at hge
          have h12 : (1 / 2 : ℝ) ≤ ‖(x₁ : Euc 2)‖ := by linarith
          let p₀ : StandardHandle := (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)
          let q₀ : StandardHandle := (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hxr : swarmV5FinalUCore fb k₁ b₁ x₁ = fb.B.S3.pkg.rawMeridianFraming k₁ b₁ p₀ := by
            cases b₁; exact fb.U.meridianA_tubed_outer_eq k₁ p₀ h12; exact fb.U.meridianB_tubed_outer_eq k₁ p₀ h12
          rcases fb.U.cap_cases k₂ b₂ q₀ with hr | ha
          · have hq : (if b₂ then (fb.U.meridianB_tubed k₂).framing else (fb.U.meridianA_tubed k₂).framing) q₀ =
                swarmV5FinalUCore fb k₂ b₂ x₂ := by cases b₂ <;> rfl
            rw [hq, ← hEq, hxr] at hr
            by_cases hk : k₁ = k₂
            · subst hk; by_cases hb : b₁ = b₂
              · subst hb; have hpq : p₀ = q₀ := by
                  cases b₁; exact fb.B.S3.pkg.meridianA_framing_injective k₁ hr
                  exact fb.B.S3.pkg.meridianB_framing_injective k₁ hr
                exact hne (by have : x₁ = x₂ := congrArg Prod.fst hpq; subst this; rfl)
              · cases b₁ <;> cases b₂ <;> try exact hb rfl
                · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k₁).meridians_disjoint ⟨p₀, rfl⟩ ⟨q₀, hr.symm⟩
                · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k₁).meridians_disjoint ⟨q₀, hr.symm⟩ ⟨p₀, rfl⟩
            · exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hk)
                (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k₁ b₁ ⟨p₀, rfl⟩)
                (hr ▸ fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k₂ b₂ ⟨q₀, rfl⟩)
          · have hq : (if b₂ then (fb.U.meridianB_tubed k₂).framing else (fb.U.meridianA_tubed k₂).framing) q₀ =
                swarmV5FinalUCore fb k₂ b₂ x₂ := by cases b₂ <;> rfl
            rw [hq, ← hEq, hxr] at ha
            exact Set.disjoint_left.mp (fb.U.added_outer_meridian k₂ k₁ b₂ b₁) ha ⟨p₀, h12, rfl⟩
        have hlt2 : ‖(x₂ : Euc 2)‖ < 1 := by
          by_contra hge; push Not at hge
          have h12 : (1 / 2 : ℝ) ≤ ‖(x₂ : Euc 2)‖ := by linarith
          let p₀ : StandardHandle := (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)
          let q₀ : StandardHandle := (x₁, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hxr : swarmV5FinalUCore fb k₂ b₂ x₂ = fb.B.S3.pkg.rawMeridianFraming k₂ b₂ p₀ := by
            cases b₂; exact fb.U.meridianA_tubed_outer_eq k₂ p₀ h12; exact fb.U.meridianB_tubed_outer_eq k₂ p₀ h12
          rcases fb.U.cap_cases k₁ b₁ q₀ with hr | ha
          · have hq : (if b₁ then (fb.U.meridianB_tubed k₁).framing else (fb.U.meridianA_tubed k₁).framing) q₀ =
                swarmV5FinalUCore fb k₁ b₁ x₁ := by cases b₁ <;> rfl
            rw [hq, hEq, hxr] at hr
            by_cases hk : k₂ = k₁
            · subst hk; by_cases hb : b₂ = b₁
              · subst hb; have hpq : p₀ = q₀ := by
                  cases b₂; exact fb.B.S3.pkg.meridianA_framing_injective k₂ hr
                  exact fb.B.S3.pkg.meridianB_framing_injective k₂ hr
                exact hne (by have : x₂ = x₁ := congrArg Prod.fst hpq; subst this; rfl)
              · cases b₂ <;> cases b₁ <;> try exact hb rfl
                · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k₂).meridians_disjoint ⟨p₀, rfl⟩ ⟨q₀, hr.symm⟩
                · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k₂).meridians_disjoint ⟨q₀, hr.symm⟩ ⟨p₀, rfl⟩
            · exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hk)
                (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k₂ b₂ ⟨p₀, rfl⟩)
                (hr ▸ fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k₁ b₁ ⟨q₀, rfl⟩)
          · have hq : (if b₁ then (fb.U.meridianB_tubed k₁).framing else (fb.U.meridianA_tubed k₁).framing) q₀ =
                swarmV5FinalUCore fb k₁ b₁ x₁ := by cases b₁ <;> rfl
            rw [hq, hEq, hxr] at ha
            exact Set.disjoint_left.mp (fb.U.added_outer_meridian k₁ k₂ b₁ b₂) ha ⟨p₀, h12, rfl⟩
        rw [manifoldTransverseSign4D_congr_nhds P.orient
          (pd'.D_cap_map_outer_ev k₁ b₁ x₁ hlt1 hx1_out) (pd'.D_cap_map_outer_ev k₂ b₂ x₂ hlt2 hx2_out)]
        refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient ?_).mpr ?_
        · rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, swarmV5SealUCapDisc_core, swarmV5SealUCapDisc_core]; exact hEq
        · rw [swarmV5SealUCapDisc_map, swarmV5SealUCapDisc_map]; exact fb.U.cap_transverse k₁ k₂ b₁ b₂ x₁ x₂ hne
      · push Not at ho2; obtain ⟨j₂, hj₂⟩ := ho2
        by_cases hi2 : ‖(x₂ : Euc 2) - (pd'.x_hit k₂ b₂ j₂).1‖ ≤ 1 / 2 * pd'.ρ₀ k₂ b₂ j₂
        · -- outer × inner
          rw [pd'.D_cap_core_outer k₁ b₁ x₁ ho1, pd'.D_cap_core_inner k₂ b₂ j₂ x₂ hi2] at hEq
          obtain ⟨hx1_r, hx1_h, hdu2, htr⟩ := hUS_hit_info k₁ _ b₁ _ x₁ _ hEq
          have hi2_lt : ‖(x₂ : Euc 2) - (pd'.x_hit k₂ b₂ j₂).1‖ < 1 / 2 * pd'.ρ₀ k₂ b₂ j₂ := by
            refine lt_of_le_of_ne hi2 fun heq => ?_
            have hs := swarmV5Seal_innerCap_seam_dist_lt_gen (pd'.c_in_pos k₂ b₂ j₂) (pd'.ρ₀_pos k₂ b₂ j₂)
              (by linarith [hdpole_pos (pd'.l_hit k₂ b₂ j₂)])
              (lt_of_lt_of_le (pd'.seam_small k₂ b₂ j₂) (by exact (min_le_right _ _).trans (by linarith [hdpole_pos (pd'.l_hit k₂ b₂ j₂)])))
              heq
            linarith
          have hev1 := pd'.D_cap_map_outer_ev k₁ b₁ x₁ (by linarith) fun j₁ => (pd'.ρ₀_lt_rloc k₁ b₁ j₁).trans (hx1_r j₁)
          have hev2 := pd'.D_cap_map_inner_ev k₂ b₂ j₂ x₂ hi2_lt
          obtain ⟨σ₂, hσ₂, hfac₂⟩ := swarmV5Seal_inner_cap_transverseSign_factor_at (M := M) (K := K)
            P.orient (pd'.u_g _ (pd'.i_hit k₂ b₂ j₂)) (pd'.flip_b k₂ b₂ j₂)
          rw [← manifoldTransverseSign4D_swap P.orient hEq_map.symm,
            hfac₂ _ _ _ (pd'.c_in_pos k₂ b₂ j₂) _ _ x₂.1 x₁.1 hev2,
            manifoldTransverseSign4D_congr_nhds P.orient Filter.EventuallyEq.rfl hev1,
            manifoldTransverseSign4D_swap P.orient (by
              rw [swarmW12_sphereLocalParam4D_coord, (m2.sym _).sphere.extMap_eq,
                discCoreMap4D_eq_core, swarmV5SealUCapDisc_core]; exact hEq.symm)]
          exact mul_ne_zero (by rcases hσ₂ with rfl | rfl <;> decide) htr
        · exact False.elim (pd'.D_cap_tube_disj k₂ k₁ b₂ b₁ j₂ x₂ x₁ (le_of_not_ge hi2) hj₂ hne.symm hEq.symm)
    · push Not at ho1; obtain ⟨j₁, hj₁⟩ := ho1
      by_cases hi1 : ‖(x₁ : Euc 2) - (pd'.x_hit k₁ b₁ j₁).1‖ ≤ 1 / 2 * pd'.ρ₀ k₁ b₁ j₁
      · by_cases ho2 : ∀ j₂, pd'.ρ₀ k₂ b₂ j₂ ≤ ‖(x₂ : Euc 2) - (pd'.x_hit k₂ b₂ j₂).1‖
        · -- inner × outer
          rw [pd'.D_cap_core_inner k₁ b₁ j₁ x₁ hi1, pd'.D_cap_core_outer k₂ b₂ x₂ ho2] at hEq
          obtain ⟨hx2_r, hx2_h, hdu1, htr⟩ := hUS_hit_info k₂ _ b₂ _ x₂ _ hEq.symm
          have hi1_lt : ‖(x₁ : Euc 2) - (pd'.x_hit k₁ b₁ j₁).1‖ < 1 / 2 * pd'.ρ₀ k₁ b₁ j₁ := by
            refine lt_of_le_of_ne hi1 fun heq => ?_
            have hs := swarmV5Seal_innerCap_seam_dist_lt_gen (pd'.c_in_pos k₁ b₁ j₁) (pd'.ρ₀_pos k₁ b₁ j₁)
              (by linarith [hdpole_pos (pd'.l_hit k₁ b₁ j₁)])
              (lt_of_lt_of_le (pd'.seam_small k₁ b₁ j₁) ((min_le_right _ _).trans (by linarith [hdpole_pos (pd'.l_hit k₁ b₁ j₁)])))
              heq
            linarith
          have hev1 := pd'.D_cap_map_inner_ev k₁ b₁ j₁ x₁ hi1_lt
          have hev2 := pd'.D_cap_map_outer_ev k₂ b₂ x₂ (by linarith) fun j₂ => (pd'.ρ₀_lt_rloc k₂ b₂ j₂).trans (hx2_r j₂)
          obtain ⟨σ₁, hσ₁, hfac₁⟩ := swarmV5Seal_inner_cap_transverseSign_factor_at (M := M) (K := K)
            P.orient (pd'.u_g _ (pd'.i_hit k₁ b₁ j₁)) (pd'.flip_b k₁ b₁ j₁)
          rw [hfac₁ _ _ _ (pd'.c_in_pos k₁ b₁ j₁) _ _ x₁.1 x₂.1 hev1,
            manifoldTransverseSign4D_congr_nhds P.orient Filter.EventuallyEq.rfl hev2,
            manifoldTransverseSign4D_swap P.orient (by
              rw [swarmW12_sphereLocalParam4D_coord, (m2.sym _).sphere.extMap_eq,
                discCoreMap4D_eq_core, swarmV5SealUCapDisc_core]; exact hEq)]
          exact mul_ne_zero (by rcases hσ₁ with rfl | rfl <;> decide) htr
        · push Not at ho2; obtain ⟨j₂, hj₂⟩ := ho2
          by_cases hi2 : ‖(x₂ : Euc 2) - (pd'.x_hit k₂ b₂ j₂).1‖ ≤ 1 / 2 * pd'.ρ₀ k₂ b₂ j₂
          · -- inner × inner
            rw [pd'.D_cap_core_inner k₁ b₁ j₁ x₁ hi1, pd'.D_cap_core_inner k₂ b₂ j₂ x₂ hi2] at hEq
            have hne_s : (pd'.l_hit k₁ b₁ j₁, (pd'.i_hit k₁ b₁ j₁).1,
                swarmW12SphereFlipHomeo _ (pd'.flip_b k₁ b₁ j₁)
                  (swarmW10StereoAtInv _ (pd'.c_in k₁ b₁ j₁ • (x₁.1 - (pd'.x_hit k₁ b₁ j₁).1)))) ≠
                (pd'.l_hit k₂ b₂ j₂, (pd'.i_hit k₂ b₂ j₂).1,
                swarmW12SphereFlipHomeo _ (pd'.flip_b k₂ b₂ j₂)
                  (swarmW10StereoAtInv _ (pd'.c_in k₂ b₂ j₂ • (x₂.1 - (pd'.x_hit k₂ b₂ j₂).1)))) := by
              intro h; injection h with hl hiu; injection hiu with hi hu
              have hkbx := pd'.li_inj hl hi
              injection hkbx with hk hbx; subst hk; injection hbx with hb hx; subst hb
              have hjeq : j₁ = j₂ := pd'.x_hit_inj k₁ b₁ hx; subst hjeq
              have hinv := congrArg (swarmV5SealInnerCapInv (pd'.u_g _ (pd'.i_hit k₁ b₁ j₁))
                (pd'.flip_b k₁ b₁ j₁) (pd'.c_in k₁ b₁ j₁)) hu
              rw [swarmV5Seal_innerCap_left_inv_gen _ _ (pd'.c_in_pos k₁ b₁ j₁),
                  swarmV5Seal_innerCap_left_inv_gen _ _ (pd'.c_in_pos k₁ b₁ j₁)] at hinv
              exact hne (by have : x₁ = x₂ := Subtype.ext (sub_left_inj.mp hinv); subst this; rfl)
            obtain ⟨hdu1, hdu2, htr⟩ := hSS_hit_info _ _ _ _ _ _ hne_s hEq
            have hi1_lt : ‖(x₁ : Euc 2) - (pd'.x_hit k₁ b₁ j₁).1‖ < 1 / 2 * pd'.ρ₀ k₁ b₁ j₁ := by
              refine lt_of_le_of_ne hi1 fun heq => ?_
              have hs := swarmV5Seal_innerCap_seam_dist_lt_gen (pd'.c_in_pos k₁ b₁ j₁) (pd'.ρ₀_pos k₁ b₁ j₁)
                (by linarith [hdpole_pos (pd'.l_hit k₁ b₁ j₁)])
                (lt_of_lt_of_le (pd'.seam_small k₁ b₁ j₁) ((min_le_right _ _).trans (by linarith [hdpole_pos (pd'.l_hit k₁ b₁ j₁)])))
                heq
              linarith
            have hi2_lt : ‖(x₂ : Euc 2) - (pd'.x_hit k₂ b₂ j₂).1‖ < 1 / 2 * pd'.ρ₀ k₂ b₂ j₂ := by
              refine lt_of_le_of_ne hi2 fun heq => ?_
              have hs := swarmV5Seal_innerCap_seam_dist_lt_gen (pd'.c_in_pos k₂ b₂ j₂) (pd'.ρ₀_pos k₂ b₂ j₂)
                (by linarith [hdpole_pos (pd'.l_hit k₂ b₂ j₂)])
                (lt_of_lt_of_le (pd'.seam_small k₂ b₂ j₂) ((min_le_right _ _).trans (by linarith [hdpole_pos (pd'.l_hit k₂ b₂ j₂)])))
                heq
              linarith
            obtain ⟨σ₁, hσ₁, hfac₁⟩ := swarmV5Seal_inner_cap_transverseSign_factor_at (M := M) (K := K)
              P.orient (pd'.u_g _ (pd'.i_hit k₁ b₁ j₁)) (pd'.flip_b k₁ b₁ j₁)
            obtain ⟨σ₂, hσ₂, hfac₂⟩ := swarmV5Seal_inner_cap_transverseSign_factor_at (M := M) (K := K)
              P.orient (pd'.u_g _ (pd'.i_hit k₂ b₂ j₂)) (pd'.flip_b k₂ b₂ j₂)
            have heq_mid : (m2.sym (pd'.l_hit k₁ b₁ j₁)).sphere.extMap
                (sphereLocalParam4D _ (sphereLocalCoord4D _), (pd'.off _ (pd'.i_hit k₁ b₁ j₁)).1) =
                discCoreMap4D (pd'.D_cap k₂ b₂) x₂.1 := by
              rw [swarmW12_sphereLocalParam4D_coord, (m2.sym _).sphere.extMap_eq,
                discCoreMap4D_eq_core, pd'.D_cap_core_inner k₂ b₂ j₂ x₂ hi2]; exact hEq
            have heq_fin : (m2.sym (pd'.l_hit k₂ b₂ j₂)).sphere.extMap
                (sphereLocalParam4D _ (sphereLocalCoord4D _), (pd'.off _ (pd'.i_hit k₂ b₂ j₂)).1) =
                (m2.sym (pd'.l_hit k₁ b₁ j₁)).sphere.extMap
                (sphereLocalParam4D _ (sphereLocalCoord4D _), (pd'.off _ (pd'.i_hit k₁ b₁ j₁)).1) := by
              rw [swarmW12_sphereLocalParam4D_coord, swarmW12_sphereLocalParam4D_coord,
                (m2.sym _).sphere.extMap_eq, (m2.sym _).sphere.extMap_eq]; exact hEq.symm
            rw [hfac₁ _ _ _ (pd'.c_in_pos k₁ b₁ j₁) _ _ x₁.1 x₂.1 (pd'.D_cap_map_inner_ev k₁ b₁ j₁ x₁ hi1_lt),
              ← manifoldTransverseSign4D_swap P.orient heq_mid.symm,
              hfac₂ _ _ _ (pd'.c_in_pos k₂ b₂ j₂) _ _ x₂.1 _ (pd'.D_cap_map_inner_ev k₂ b₂ j₂ x₂ hi2_lt),
              manifoldTransverseSign4D_swap P.orient heq_fin]
            exact mul_ne_zero (by rcases hσ₁ with rfl | rfl <;> decide)
              (mul_ne_zero (by rcases hσ₂ with rfl | rfl <;> decide) htr)
          · exact False.elim (pd'.D_cap_tube_disj k₂ k₁ b₂ b₁ j₂ x₂ x₁ (le_of_not_ge hi2) hj₂ hne.symm hEq.symm)
      · exact False.elim (pd'.D_cap_tube_disj k₁ k₂ b₁ b₂ j₁ x₁ x₂ (le_of_not_ge hi1) hj₁ hne hEq)
  · intro k l b i x u hEq
    obtain ⟨h1, h2, h3, _⟩ := hUS_hit_info k l b i x u hEq
    refine ⟨h1, h2, fun k' b' j' hl hi => ?_⟩
    have hs : 4 / (pd'.c_in k' b' j' * pd'.ρ₀ k' b' j') < d_pole l / 4 := by
      have := lt_of_lt_of_le (pd'.seam_small k' b' j') (min_le_right _ _)
      rwa [hl] at this
    linarith [hdpole_pos l]
  · intro l₁ l₂ i₁ i₂ u₁ u₂ hne hEq
    obtain ⟨h1, h2, _⟩ := hSS_hit_info l₁ l₂ i₁ i₂ u₁ u₂ hne hEq
    refine ⟨fun k₁ b₁ j₁ hl₁ _ => ?_, fun k₂ b₂ j₂ hl₂ _ => ?_⟩
    · have hs := lt_of_lt_of_le (pd'.seam_small k₁ b₁ j₁) (min_le_right _ _)
      rw [hl₁] at hs; linarith [hdpole_pos l₁]
    · have hs := lt_of_lt_of_le (pd'.seam_small k₂ b₂ j₂) (min_le_right _ _)
      rw [hl₂] at hs; linarith [hdpole_pos l₂]

end CapTransversality

#print axioms swarmV5Seal_sphereCoreAt_transverseSign_ne_zero_iff
#print axioms swarmV5Seal_inner_cap_transverseSign_factor_at
#print axioms swarmV5Seal_confined_pipe_step
#print axioms swarmV5Seal_exists_clean_piped_caps
#print axioms swarmV5Seal_exists_m3_piped_transverse_caps

end Poincare4DModern.Core
