import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_06B_M3GlobalVoronoiArcsA14D

/-!
# AGY #73 — Frontier #2 Witness-Form M3.4 Part 01: Piped-Cap Atlas, Inner-Cap Signs & Hit Partition (`SwarmV5FinalM3Fill_01_PipedHitPartitionA14D`)

Provides the Amendment-**A1** (`SwarmV5FinalM2_A1`) geometric interface and exact 4-block hit
partition for Clause-6 algebraic triviality and filling discs (`distinct_pair_fill` and
`self_pair_fill`):

1. **Blockwise Involution Gluing & Sign-Flip Arithmetic**:
   - `swarmV5FinalM3Fill_glue_block_involution`: glues per-block fixed-point-free involutions
     preserving any binary relation `R` (used for opposite signs + filling discs).
   - `swarmV5FinalM3Fill_decide_mul_sign_flip`: multiplying two opposite-sign nonzero integers by
     a common constant `σ ∈ {1, -1}` preserves `decide (0 < ·)` reversal.
2. **Inner-Cap Stereographic Inverse & Constant Orientation Sign Factors**:
   - `swarmV5FinalM3FillInnerCapInv`, `_left_inv`, `_right_inv`, `_norm_lt`, `_seam_dist_lt`.
   - `swarmV5FinalM3FillInnerSign` (`∈ {1, -1}`), `_left`, `_right`, `_both`.
3. **Minimal Piped-Cap Atlas (`SwarmV5FinalM3PipedAtlas`)**:
   - Matches `#68`'s `04B2a`/`04B2` and `#70`'s `A1_06B` constant-offset pushoff spheres verbatim
     directly on `m2 : SwarmV5FinalM2_A1 fb pre`, plus `swarmV5FinalM3Fill_no_tube_hit_of_voronoi`
     discharging zero neck hits from Voronoi-separated tube neighborhoods.
4. **Exact Disjoint 4-Block Partition (`UU ⊔ SU ⊔ US ⊔ SS`)**:
   - Classifies every distinct-pair hit and every self-pair hit into a unique
     `SwarmV5FinalM3HitBlock` (`uu`, `su i₁`, `us i₂`, `ss i₁ i₂`) with zero neck hits.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Abstract Blockwise Involution Gluing & Sign-Flip Helpers -/

section BlockInvolutionAndSign

/-- Glue per-block fixed-point-free involutions carrying any binary property `R` into a single
global fixed-point-free involution on `α`. -/
lemma swarmV5FinalM3Fill_glue_block_involution
    {α β : Type*} (blk : α → β) (R : α → α → Prop)
    (hblk : ∀ b : β, ∃ invb : {a : α // blk a = b} → {a : α // blk a = b},
      Function.Involutive invb ∧ (∀ x, invb x ≠ x) ∧ ∀ x, R x.1 (invb x).1) :
    ∃ inv : α → α, Function.Involutive inv ∧ (∀ a, inv a ≠ a) ∧ ∀ a, R a (inv a) := by
  classical
  choose invb hinv hne hR using hblk
  refine ⟨fun a => (invb (blk a) ⟨a, rfl⟩).1, ?_, ?_, fun a => hR (blk a) ⟨a, rfl⟩⟩
  · intro a
    have hcast : ∀ (b₁ b₂ : β) (hb : b₁ = b₂) (z : α) (hz : blk z = b₁),
        (invb b₁ ⟨z, hz⟩).1 = (invb b₂ ⟨z, hz.trans hb⟩).1 := by
      rintro _ _ rfl _ _; rfl
    set y := invb (blk a) ⟨a, rfl⟩
    change (invb (blk y.1) ⟨y.1, rfl⟩).1 = a
    rw [hcast (blk y.1) (blk a) y.2 y.1 rfl]
    exact congrArg Subtype.val (hinv (blk a) ⟨a, rfl⟩)
  · intro a heq
    exact hne (blk a) ⟨a, rfl⟩ (Subtype.ext heq)

/-- Multiplying two opposite-sign nonzero integers by the same unit `σ ∈ {1, -1}` preserves
`decide (0 < ·)` reversal. -/
lemma swarmV5FinalM3Fill_decide_mul_sign_flip
    {σ s₁ s₂ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hflip : decide (0 < s₂) = !(decide (0 < s₁))) :
    decide (0 < σ * s₂) = !(decide (0 < σ * s₁)) := by
  rcases hσ with rfl | rfl
  · simpa using hflip
  · by_cases h1 : 0 < s₁
    · simp only [h1, decide_true, Bool.not_true, decide_eq_false_iff_not, not_lt] at hflip
      have h2neg : s₂ < 0 := lt_of_le_of_ne hflip hs₂
      have hm1 : ¬ 0 < (-1 : ℤ) * s₁ := by omega
      have hm2 : 0 < (-1 : ℤ) * s₂ := by omega
      rw [decide_eq_true hm2, decide_eq_false hm1]; rfl
    · simp only [h1, decide_false, Bool.not_false, decide_eq_true_eq] at hflip
      have h1neg : s₁ < 0 := lt_of_le_of_ne (not_lt.mp h1) hs₁
      have hm1 : 0 < (-1 : ℤ) * s₁ := by omega
      have hm2 : ¬ 0 < (-1 : ℤ) * s₂ := by omega
      rw [decide_eq_false hm2, decide_eq_true hm1]; rfl

/-- Two-element unit sign closure: if `σ₁, σ₂ ∈ {1, -1}` then `σ₁ * σ₂ ∈ {1, -1}`. -/
lemma swarmV5FinalM3Fill_pm_one_mul {σ₁ σ₂ : ℤ}
    (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) :
    σ₁ * σ₂ = 1 ∨ σ₁ * σ₂ = -1 := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide

/-- Transport a fixed-point-free opposite-sign involution across a bijection `e : α ≃ β` when
signs scale by a uniform unit `σ ∈ {1, -1}`. -/
lemma swarmV5FinalM3Fill_transport_involution
    {α β : Type*} (e : α ≃ β) (sgnA : α → ℤ) (sgnB : β → ℤ)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hsA_ne : ∀ a, sgnA a ≠ 0)
    (hs_eq : ∀ a, sgnB (e a) = σ * sgnA a)
    (invA : α → α) (hinv : Function.Involutive invA) (hne : ∀ a, invA a ≠ a)
    (hflip : ∀ a, decide (0 < sgnA (invA a)) = !(decide (0 < sgnA a))) :
    let invB : β → β := fun b => e (invA (e.symm b))
    Function.Involutive invB ∧ (∀ b, invB b ≠ b) ∧
      ∀ b, decide (0 < sgnB (invB b)) = !(decide (0 < sgnB b)) := by
  intro invB
  refine ⟨fun b => by dsimp only [invB]; simp [hinv (e.symm b)],
    fun b hb => hne (e.symm b) (e.injective (hb.trans (e.apply_symm_apply b).symm)),
    fun b => ?_⟩
  set a := e.symm b
  have hbe : b = e a := (e.apply_symm_apply b).symm
  simp only [invB, hs_eq]
  have h1 : sgnB b = σ * sgnA a := by rw [hbe, hs_eq a]
  simp only [h1]
  exact swarmV5FinalM3Fill_decide_mul_sign_flip hσ (hsA_ne a) (hsA_ne (invA a)) (hflip a)

/-- Compact finite-set `min` fold positivity and lower-bound helper. -/
lemma swarmV5FinalM3Fill_finset_fold_min_pos
    {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ)
    (hinit : 0 < init) (hf : ∀ a ∈ s, 0 < f a) :
    0 < s.fold min init f ∧ s.fold min init f ≤ init ∧ ∀ a ∈ s, s.fold min init f ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hinit, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert x t hx ih =>
    have hxt := ih (fun a ha => hf a (Finset.mem_insert_of_mem ha))
    rw [Finset.fold_insert hx]
    refine ⟨lt_min (hf x (Finset.mem_insert_self x t)) hxt.1,
      (min_le_right _ _).trans hxt.2.1, fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | hat
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hxt.2.2 a hat)

end BlockInvolutionAndSign

/-! ## Section 2: Inner-Cap Stereographic Inverse & Constant Orientation Sign Factors -/

section InnerCapInverseAndSigns

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Forward stereographic inner-cap sphere map `v ↦ flipHomeo u₀ flip_b (stereoAtInv u₀ (c • v))`. -/
def swarmV5FinalM3FillInnerCapMap (u₀ : SphereS2) (flip_b : Bool) (c : ℝ) (v : Euc 2) : SphereS2 :=
  swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • v))

/-- Closed-form inverse of `swarmV5FinalM3FillInnerCapMap u₀ flip_b c` away from `u₀`. -/
def swarmV5FinalM3FillInnerCapInv (u₀ : SphereS2) (flip_b : Bool) (c : ℝ) (y : SphereS2) : Euc 2 :=
  c⁻¹ • flipEuc2 flip_b (swarmW10StereoAt u₀ y)

lemma swarmV5FinalM3Fill_innerCap_right_inv (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c)
    {y : SphereS2} (hy : y ≠ u₀) :
    swarmV5FinalM3FillInnerCapMap u₀ flip_b c (swarmV5FinalM3FillInnerCapInv u₀ flip_b c y) = y := by
  unfold swarmV5FinalM3FillInnerCapMap swarmV5FinalM3FillInnerCapInv
  rw [swarmW12_sphereFlipHomeo_stereoAtInv, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
    flipEuc2_involutive]
  exact swarmW10_stereoAt_right_inv u₀ hy

lemma swarmV5FinalM3Fill_innerCap_left_inv (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c)
    (v : Euc 2) :
    swarmV5FinalM3FillInnerCapInv u₀ flip_b c (swarmV5FinalM3FillInnerCapMap u₀ flip_b c v) = v := by
  unfold swarmV5FinalM3FillInnerCapMap swarmV5FinalM3FillInnerCapInv
  rw [swarmW12_sphereFlipHomeo_stereoAtInv, swarmW10_stereoAt_left_inv, flipEuc2_involutive,
    smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

lemma swarmV5FinalM3Fill_innerCap_injective (u₀ : SphereS2) (flip_b : Bool) {c : ℝ} (hc : 0 < c) :
    Function.Injective (swarmV5FinalM3FillInnerCapMap u₀ flip_b c) := fun v₁ v₂ h => by
  have := congrArg (swarmV5FinalM3FillInnerCapInv u₀ flip_b c) h
  rwa [swarmV5FinalM3Fill_innerCap_left_inv u₀ flip_b hc v₁,
       swarmV5FinalM3Fill_innerCap_left_inv u₀ flip_b hc v₂] at this

lemma swarmV5FinalM3Fill_innerCap_ne_pole (u₀ : SphereS2) (flip_b : Bool) (c : ℝ) (v : Euc 2) :
    swarmV5FinalM3FillInnerCapMap u₀ flip_b c v ≠ u₀ := by
  unfold swarmV5FinalM3FillInnerCapMap
  rw [swarmW12_sphereFlipHomeo_stereoAtInv]
  exact swarmW10_stereoAtInv_ne u₀ _

lemma swarmV5FinalM3Fill_innerCapInv_norm_lt {u₀ : SphereS2} {flip_b : Bool} {c ρ₀ δ_pole : ℝ}
    (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ_pole) (hsmall : 2 / (c * ρ₀) < δ_pole / 2)
    {y : SphereS2} (hy : δ_pole ≤ dist y u₀) :
    ‖swarmV5FinalM3FillInnerCapInv u₀ flip_b c y‖ < 1 / 2 * ρ₀ := by
  unfold swarmV5FinalM3FillInnerCapInv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), flipEuc2_norm]
  have hst : ‖swarmW10StereoAt u₀ y‖ ≤ 2 / δ_pole := swarmW12_stereoAt_norm_le_of_dist_ge hδ hy
  have h4 : 4 < δ_pole * (c * ρ₀) := by
    have h2 : 2 < (δ_pole / 2) * (c * ρ₀) := (div_lt_iff₀ (mul_pos hc hρ₀)).mp hsmall
    linarith
  have hlt : 2 / δ_pole < c * (1 / 2 * ρ₀) := by
    rw [div_lt_iff₀ hδ]; linarith
  calc c⁻¹ * ‖swarmW10StereoAt u₀ y‖
      ≤ c⁻¹ * (2 / δ_pole) := mul_le_mul_of_nonneg_left hst (inv_nonneg.mpr hc.le)
    _ < c⁻¹ * (c * (1 / 2 * ρ₀)) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc)
    _ = 1 / 2 * ρ₀ := by field_simp [hc.ne']

lemma swarmV5FinalM3Fill_innerCap_seam_dist_lt {u₀ : SphereS2} {flip_b : Bool} {c ρ₀ δ_pole : ℝ}
    (hc : 0 < c) (hρ₀ : 0 < ρ₀) (hδ : 0 < δ_pole) (hsmall : 2 / (c * ρ₀) < δ_pole / 2)
    {v : Euc 2} (hv : 1 / 2 * ρ₀ ≤ ‖v‖) :
    dist (swarmV5FinalM3FillInnerCapMap u₀ flip_b c v) u₀ < δ_pole := by
  by_contra hge; push Not at hge
  have hlt := swarmV5FinalM3Fill_innerCapInv_norm_lt (flip_b := flip_b) hc hρ₀ hδ hsmall hge
  rw [swarmV5FinalM3Fill_innerCap_left_inv u₀ flip_b hc v] at hlt
  linarith

private lemma swarmV5FinalM3Fill_sign_shift_left
    (orient : SmoothOrientation4D M) (α β : Euc 2 → M) (c x y : Euc 2)
    (hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (x - c)) ∘ α) (x - c)) :
    manifoldTransverseSign4D orient (fun z => α (z - c)) β x y =
      manifoldTransverseSign4D orient α β (x - c) y := by
  have hsub_hf : HasFDerivAt (fun z : Euc 2 => z - c) (ContinuousLinearMap.id ℝ (Euc 2)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := Euc 2) x).sub_const c
  have hdet : LinearMap.det (fderiv ℝ (fun z : Euc 2 => z - c) x).toLinearMap = 1 := by
    rw [hsub_hf.fderiv]; exact LinearMap.det_id
  change manifoldTransverseSign4D orient (α ∘ fun z => z - c) β x y = _
  rw [manifoldTransverseSign4D_comp_diffeo_left (h := fun z : Euc 2 => z - c) orient hα_diff
    hsub_hf.differentiableAt (by rw [hdet]; exact one_ne_zero), hdet]
  simp

private lemma swarmV5FinalM3Fill_inner_cap_sign_exists
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ {K : Set M} (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ}, 0 < c →
        ∀ (ctr : Euc 2) (fMap β : Euc 2 → M) (x y : Euc 2),
        (fMap =ᶠ[𝓝 x] fun z =>
          G.extMap ((swarmV5FinalM3FillInnerCapMap u₀ flip_b c (z - ctr)).1, v)) →
        let p : SphereS2 := swarmV5FinalM3FillInnerCapMap u₀ flip_b c (x - ctr)
        manifoldTransverseSign4D orient fMap β x y =
          σ * manifoldTransverseSign4D orient
            (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
            (sphereLocalCoord4D p) y := by
  obtain ⟨σ, hσ, hfac⟩ := swarmW12_inner_cap_transverseSign_factor (K := (∅ : Set M)) orient u₀ flip_b
  refine ⟨σ, hσ, fun {K} G v {c} hc ctr fMap β x y hev => ?_⟩
  let G0 : CInfFramedSphere M (∅ : Set M) := { G with disjoint_K := Set.disjoint_empty _ }
  let α : Euc 2 → M := fun w =>
    G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1, v)
  have hcongr : manifoldTransverseSign4D orient fMap β x y =
      manifoldTransverseSign4D orient (fun z => α (z - ctr)) β x y :=
    swarmV5FinalM3_sign_congr_nhds orient hev Filter.EventuallyEq.rfl
  have hrhs_cd : ContDiff ℝ ∞ (fun w : Euc 2 =>
      (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1) := by
    have heq : (fun w : Euc 2 =>
        (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • w))).1) =
        fun w : Euc 2 => sphereReflectTo u₀ (sphereS2HemisphereMinus (flipEuc2 flip_b (c • w))) := by
      funext w; rw [swarmW12_sphereFlipHomeo_stereoAtInv]; rfl
    rw [heq]
    exact (contDiff_sphereReflectTo u₀).comp
      (contDiff_sphereS2HemisphereMinus.comp ((flipEuc2_contDiff flip_b).comp
        (contDiff_id.const_smul c)))
  have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
    G.contMDiff_extMap.comp (hrhs_cd.prodMk contDiff_const).contMDiff
  have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (x - ctr)) ∘ α) (x - ctr) :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (α (x - ctr))).open_source.mem_nhds (mem_chart_source _ _))).comp
        (x - ctr) hα_sm.contMDiffAt)).differentiableAt (by simp)
  rw [hcongr, swarmV5FinalM3Fill_sign_shift_left orient α β ctr x y hα_diff]
  exact hfac G0 v hc α β (x - ctr) y Filter.EventuallyEq.rfl

/-- Canonical constant inner-cap orientation sign `∈ {1, -1}` depending only on `(orient, u₀, flip_b)`. -/
def swarmV5FinalM3FillInnerSign
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) : ℤ :=
  (swarmV5FinalM3Fill_inner_cap_sign_exists orient u₀ flip_b).choose

lemma swarmV5FinalM3FillInnerSign_pm_one
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) :
    swarmV5FinalM3FillInnerSign orient u₀ flip_b = 1 ∨
      swarmV5FinalM3FillInnerSign orient u₀ flip_b = -1 :=
  (swarmV5FinalM3Fill_inner_cap_sign_exists orient u₀ flip_b).choose_spec.1

lemma swarmV5FinalM3Fill_inner_cap_sign_left
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool)
    {K : Set M} (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ} (hc : 0 < c)
    (ctr : Euc 2) (fMap β : Euc 2 → M) (x y : Euc 2)
    (hev : fMap =ᶠ[𝓝 x] fun z =>
      G.extMap ((swarmV5FinalM3FillInnerCapMap u₀ flip_b c (z - ctr)).1, v)) :
    let p : SphereS2 := swarmV5FinalM3FillInnerCapMap u₀ flip_b c (x - ctr)
    manifoldTransverseSign4D orient fMap β x y =
      swarmV5FinalM3FillInnerSign orient u₀ flip_b *
        manifoldTransverseSign4D orient
          (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
          (sphereLocalCoord4D p) y :=
  (swarmV5FinalM3Fill_inner_cap_sign_exists orient u₀ flip_b).choose_spec.2 G v hc ctr fMap β x y hev

lemma swarmV5FinalM3Fill_inner_cap_sign_right
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool)
    {K : Set M} (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ} (hc : 0 < c)
    (ctr : Euc 2) (α gMap : Euc 2 → M) (x y : Euc 2)
    (hEq : α x = gMap y)
    (hev : gMap =ᶠ[𝓝 y] fun z =>
      G.extMap ((swarmV5FinalM3FillInnerCapMap u₀ flip_b c (z - ctr)).1, v)) :
    let p : SphereS2 := swarmV5FinalM3FillInnerCapMap u₀ flip_b c (y - ctr)
    manifoldTransverseSign4D orient α gMap x y =
      swarmV5FinalM3FillInnerSign orient u₀ flip_b *
        manifoldTransverseSign4D orient α
          (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v))
          x (sphereLocalCoord4D p) := by
  intro p
  have hp_eq : G.extMap (sphereLocalParam4D p (sphereLocalCoord4D p), v) = α x := by
    rw [sphereLocalParam4D_sphereLocalCoord4D p]
    exact hev.self_of_nhds.symm.trans hEq.symm
  rw [manifoldTransverseSign4D_swap orient hEq.symm,
      swarmV5FinalM3Fill_inner_cap_sign_left orient u₀ flip_b G v hc ctr gMap α y x hev,
      manifoldTransverseSign4D_swap orient hp_eq.symm]

lemma swarmV5FinalM3Fill_inner_cap_sign_both
    (orient : SmoothOrientation4D M)
    (u₁ u₂ : SphereS2) (fl₁ fl₂ : Bool)
    {K₁ K₂ : Set M} (G₁ : CInfFramedSphere M K₁) (G₂ : CInfFramedSphere M K₂)
    (v₁ v₂ : Euc 2) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ctr₁ ctr₂ : Euc 2) (fMap gMap : Euc 2 → M) (x y : Euc 2)
    (hEq : fMap x = gMap y)
    (hev₁ : fMap =ᶠ[𝓝 x] fun z =>
      G₁.extMap ((swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ (z - ctr₁)).1, v₁))
    (hev₂ : gMap =ᶠ[𝓝 y] fun z =>
      G₂.extMap ((swarmV5FinalM3FillInnerCapMap u₂ fl₂ c₂ (z - ctr₂)).1, v₂)) :
    let p₁ := swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ (x - ctr₁)
    let p₂ := swarmV5FinalM3FillInnerCapMap u₂ fl₂ c₂ (y - ctr₂)
    manifoldTransverseSign4D orient fMap gMap x y =
      (swarmV5FinalM3FillInnerSign orient u₁ fl₁ * swarmV5FinalM3FillInnerSign orient u₂ fl₂) *
        manifoldTransverseSign4D orient
          (fun u : Euc 2 => G₁.extMap (sphereLocalParam4D p₁ u, v₁))
          (fun u : Euc 2 => G₂.extMap (sphereLocalParam4D p₂ u, v₂))
          (sphereLocalCoord4D p₁) (sphereLocalCoord4D p₂) := by
  intro p₁ p₂
  have hp1_eq : G₁.extMap (sphereLocalParam4D p₁ (sphereLocalCoord4D p₁), v₁) = gMap y := by
    rw [sphereLocalParam4D_sphereLocalCoord4D p₁]
    exact hev₁.self_of_nhds.symm.trans hEq
  rw [swarmV5FinalM3Fill_inner_cap_sign_left orient u₁ fl₁ G₁ v₁ hc₁ ctr₁ fMap gMap x y hev₁,
      swarmV5FinalM3Fill_inner_cap_sign_right orient u₂ fl₂ G₂ v₂ hc₂ ctr₂ _ gMap _ y hp1_eq hev₂,
      mul_assoc]

end InnerCapInverseAndSigns

/-! ## Section 3: Minimal A1 Piped-Cap Atlas & Exact `UU ⊔ SU ⊔ US ⊔ SS` Hit Partition -/

section PipedAtlasAndPartition

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Finite set of all `U(k, b) ∩ W'` hits on Amendment **A1**. -/
def swarmV5FinalM3FillHitsOnU_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) (b : Bool) :
    Set (fb.B.S3.S.κ × (ClosedD2 × ClosedD2)) :=
  {h | swarmV5FinalUCore fb k b h.2.1 = (m2.W' h.1).core h.2.2}

/-- Reindex a hit on cap `(k, b)` as a hit on Whitney disc `m2.W' h.1.1`. -/
abbrev swarmV5FinalM3FillHitUToW'_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {k : fb.B.S3.S.κ} {b : Bool}
    (h : swarmV5FinalM3FillHitsOnU_A1 m2 k b) : swarmV5FinalM3HitsOnW'_A1 m2 h.1.1 :=
  ⟨((k, b), h.1.2), h.2⟩

/-- Unified `C(ClosedD2, M)` core selector for a pair of cap families `(D_capA, D_capB)`. -/
abbrev swarmV5FinalM3FillCapCore
    {fb : SwarmV5FinalBase η_fill P A}
    (D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (k : fb.B.S3.S.κ) (b : Bool) : C(ClosedD2, M) :=
  if b then (D_capB k).core else (D_capA k).core

/-- Unified `Euc 2 → M` smooth core-map selector for a pair of cap families `(D_capA, D_capB)`. -/
abbrev swarmV5FinalM3FillCapMap
    {fb : SwarmV5FinalBase η_fill P A}
    (D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (k : fb.B.S3.S.κ) (b : Bool) : Euc 2 → M :=
  if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k)

/-- Unified `Euc 2 → M` smooth core-map selector for `fb.U.meridian{A,B}_tubed`. -/
abbrev swarmV5FinalM3FillUMap
    (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ) (b : Bool) : Euc 2 → M :=
  if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k)

/-- Any homeomorphism `ψ : Euc 2 ≃ₜ Euc 2` fixing `{‖u‖ ≥ 1/2}` preserves `ClosedD2`. -/
lemma swarmV5FinalM3Fill_diffeo_maps_closedD2
    (ψ : Euc 2 ≃ₜ Euc 2) (hfix : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u)
    (x : ClosedD2) : ψ x.1 ∈ ClosedD2 := by
  rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
  have hb := (hfix (ψ x.1) (by linarith)).2
  rw [ψ.symm_apply_apply] at hb
  have hx := norm_le_one_of_closedD2 x
  rw [hb] at hx; linarith

/-- Continuous restriction of an outer-fixing homeomorphism `ψ : Euc 2 ≃ₜ Euc 2` to `ClosedD2`. -/
def swarmV5FinalM3FillDiffeoOnD2
    (ψ : Euc 2 ≃ₜ Euc 2) (hfix : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u) :
    C(ClosedD2, ClosedD2) :=
  ⟨fun x => ⟨ψ x.1, swarmV5FinalM3Fill_diffeo_maps_closedD2 ψ hfix x⟩,
   (ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- **Minimal 3-Zone Piped-Cap Atlas (`SwarmV5FinalM3PipedAtlas`)** on frozen Amendment **A1**:
matches both `#68`'s `SwarmV5FinalM3SingleCapData` (where `Idx k b = swarmV5FinalM3FillHitsOnU_A1 m2 k b`)
and finite-indexed `Fin (nCap k b)` per-cap piping outputs. -/
structure SwarmV5FinalM3PipedAtlas
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    (D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S))) where
  ψ : fb.B.S3.S.κ → Bool → (Euc 2 ≃ₜ Euc 2)
  ψ_cd : ∀ k b, ContDiff ℝ ∞ (ψ k b) ∧ ContDiff ℝ ∞ (ψ k b).symm
  ψ_fix_outer : ∀ k b (u : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ψ k b u = u ∧ (ψ k b).symm u = u
  Idx : fb.B.S3.S.κ → Bool → Type
  l_hit : ∀ k b, Idx k b → fb.B.S3.S.κ
  x_hit : ∀ k b, Idx k b → ClosedD2
  hit_on_W' : ∀ k b i, ∃ y : ClosedD2,
    swarmV5FinalUCore fb k b (x_hit k b i) = (m2.W' (l_hit k b i)).core y
  vOff : ∀ k b, Idx k b → ClosedD2
  vOff_inj_global : ∀ {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool} {i₁ : Idx k₁ b₁} {i₂ : Idx k₂ b₂},
    l_hit k₁ b₁ i₁ = l_hit k₂ b₂ i₂ → vOff k₁ b₁ i₁ = vOff k₂ b₂ i₂ →
    (⟨(k₁, b₁), i₁⟩ : Σ kb : fb.B.S3.S.κ × Bool, Idx kb.1 kb.2) = ⟨(k₂, b₂), i₂⟩
  u_g : ∀ k b, Idx k b → SphereS2
  flip_b : ∀ k b, Idx k b → Bool
  ρ_exc : ∀ k b, Idx k b → ℝ
  c_cap : ∀ k b, Idx k b → ℝ
  ρ_pos : ∀ k b i, 0 < ρ_exc k b i
  c_pos : ∀ k b i, 0 < c_cap k b i
  in_half : ∀ k b i,
    Metric.closedBall ((ψ k b).symm (x_hit k b i).1) (ρ_exc k b i) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  pw : ∀ k b, Pairwise fun i j : Idx k b =>
    Disjoint (Metric.closedBall ((ψ k b).symm (x_hit k b i).1) (ρ_exc k b i))
             (Metric.closedBall ((ψ k b).symm (x_hit k b j).1) (ρ_exc k b j))
  core_outer : ∀ k b (x : ClosedD2),
    (∀ i, ρ_exc k b i ≤ ‖x.1 - (ψ k b).symm (x_hit k b i).1‖) →
    swarmV5FinalM3FillCapCore D_capA D_capB k b x =
      swarmV5FinalUCore fb k b (swarmV5FinalM3FillDiffeoOnD2 (ψ k b) (ψ_fix_outer k b) x)
  coreMap_outer_ev : ∀ k b (x : ClosedD2), ‖x.1‖ < 1 →
    (∀ i, ρ_exc k b i < ‖x.1 - (ψ k b).symm (x_hit k b i).1‖) →
    swarmV5FinalM3FillCapMap D_capA D_capB k b =ᶠ[𝓝 x.1]
      fun z => swarmV5FinalM3FillUMap fb k b (ψ k b z)
  core_inner : ∀ k b (i : Idx k b) (x : ClosedD2),
    ‖x.1 - (ψ k b).symm (x_hit k b i).1‖ ≤ 1 / 2 * ρ_exc k b i →
    swarmV5FinalM3FillCapCore D_capA D_capB k b x =
      (m2.sym (l_hit k b i)).sphere.parallelPushoff (vOff k b i)
        (swarmV5FinalM3FillInnerCapMap (u_g k b i) (flip_b k b i) (c_cap k b i)
          (x.1 - (ψ k b).symm (x_hit k b i).1))
  coreMap_inner_ev : ∀ k b (i : Idx k b) (x : ClosedD2),
    ‖x.1 - (ψ k b).symm (x_hit k b i).1‖ < 1 / 2 * ρ_exc k b i →
    swarmV5FinalM3FillCapMap D_capA D_capB k b =ᶠ[𝓝 x.1]
      fun z => (m2.sym (l_hit k b i)).sphere.extMap
        ((swarmV5FinalM3FillInnerCapMap (u_g k b i) (flip_b k b i) (c_cap k b i)
          (z - (ψ k b).symm (x_hit k b i).1)).1, (vOff k b i).1)
  no_tube_hit : ∀ {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool} {x₁ x₂ : ClosedD2},
    (k₁, b₁, x₁) ≠ (k₂, b₂, x₂) →
    ∀ i : Idx k₁ b₁,
      1 / 2 * ρ_exc k₁ b₁ i ≤ ‖x₁.1 - (ψ k₁ b₁).symm (x_hit k₁ b₁ i).1‖ →
      ‖x₁.1 - (ψ k₁ b₁).symm (x_hit k₁ b₁ i).1‖ < ρ_exc k₁ b₁ i →
      swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁ x₁ ≠
        swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂ x₂

/-- Center `ctr k b i = (ψ k b).symm (x_hit k b i).1` of excised subdisc `i` on cap `(k, b)`. -/
abbrev SwarmV5FinalM3PipedAtlas.ctr
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (k : fb.B.S3.S.κ) (b : Bool) (i : at_.Idx k b) : Euc 2 :=
  (at_.ψ k b).symm (at_.x_hit k b i).1

/-- Outer zone predicate on cap `(k, b)`. -/
def SwarmV5FinalM3PipedAtlas.IsOuter
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) : Prop :=
  ∀ i : at_.Idx k b, at_.ρ_exc k b i ≤ ‖x.1 - at_.ctr k b i‖

/-- Strict inner stereographic-disc predicate for subdisc `i` on cap `(k, b)`. -/
def SwarmV5FinalM3PipedAtlas.IsInner
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (k : fb.B.S3.S.κ) (b : Bool) (i : at_.Idx k b) (x : ClosedD2) : Prop :=
  ‖x.1 - at_.ctr k b i‖ < 1 / 2 * at_.ρ_exc k b i

/-- Half-open neck/tube annulus predicate for subdisc `i` on cap `(k, b)`. -/
def SwarmV5FinalM3PipedAtlas.IsTube
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (k : fb.B.S3.S.κ) (b : Bool) (i : at_.Idx k b) (x : ClosedD2) : Prop :=
  1 / 2 * at_.ρ_exc k b i ≤ ‖x.1 - at_.ctr k b i‖ ∧ ‖x.1 - at_.ctr k b i‖ < at_.ρ_exc k b i

lemma SwarmV5FinalM3PipedAtlas.inner_unique
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    {k : fb.B.S3.S.κ} {b : Bool} {i j : at_.Idx k b} {x : ClosedD2}
    (hi : at_.IsInner k b i x) (hj : at_.IsInner k b j x) : i = j := by
  unfold SwarmV5FinalM3PipedAtlas.IsInner at hi hj
  by_contra hne
  have h1 : x.1 ∈ Metric.closedBall (at_.ctr k b i) (at_.ρ_exc k b i) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hi, at_.ρ_pos k b i]
  have h2 : x.1 ∈ Metric.closedBall (at_.ctr k b j) (at_.ρ_exc k b j) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hj, at_.ρ_pos k b j]
  exact Set.disjoint_left.mp (at_.pw k b hne) h1 h2

lemma SwarmV5FinalM3PipedAtlas.not_outer_and_inner
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    {k : fb.B.S3.S.κ} {b : Bool} {i : at_.Idx k b} {x : ClosedD2}
    (ho : at_.IsOuter k b x) (hi : at_.IsInner k b i x) : False := by
  have := ho i; unfold SwarmV5FinalM3PipedAtlas.IsInner at hi; linarith [at_.ρ_pos k b i]

/-- Standard Voronoi-separated tube-disjointness constructor matching `#68`'s `04B2` and `#70`'s
`A1_06B` `GlobalArcPlan_A1`. -/
lemma swarmV5FinalM3Fill_no_tube_hit_of_voronoi
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre}
    {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (capCore : fb.B.S3.S.κ → Bool → ClosedD2 → M)
    (ctr : ∀ k b, swarmV5FinalM3FillHitsOnU_A1 m2 k b → Euc 2)
    (ρ_exc : ∀ k b, swarmV5FinalM3FillHitsOnU_A1 m2 k b → ℝ)
    (imgBall : ∀ k b, swarmV5FinalM3FillHitsOnU_A1 m2 k b → Set M)
    (hsubV : ∀ k b h, imgBall k b h ⊆ plan.V_open h.1.1 (swarmV5FinalM3FillHitUToW'_A1 h))
    (hforS : ∀ k b h m, m ≠ h.1.1 → Disjoint (imgBall k b h) (Set.range (m2.sym m).sphere.framing))
    (hothG : ∀ k b h (h' : swarmV5FinalM3HitsOnW'_A1 m2 h.1.1),
      h' ≠ swarmV5FinalM3FillHitUToW'_A1 h →
      Disjoint (imgBall k b h) (Set.range (plan.gSphere h.1.1 h').core))
    (hothU : ∀ k b h k' b', (k', b') ≠ (k, b) →
      Disjoint (imgBall k b h) (Set.range (swarmV5FinalUCore fb k' b')))
    (hcore_out_mem : ∀ k b x, (∀ h, ρ_exc k b h ≤ ‖x.1 - ctr k b h‖) →
      capCore k b x ∈ Set.range (swarmV5FinalUCore fb k b))
    (hcore_in_mem : ∀ k b h x, ‖x.1 - ctr k b h‖ < 1 / 2 * ρ_exc k b h →
      capCore k b x ∈ Set.range (plan.gSphere h.1.1 (swarmV5FinalM3FillHitUToW'_A1 h)).core)
    (htube_mem : ∀ k b h x, 1 / 2 * ρ_exc k b h ≤ ‖x.1 - ctr k b h‖ →
      ‖x.1 - ctr k b h‖ < ρ_exc k b h → capCore k b x ∈ imgBall k b h)
    (htube_inj : ∀ k b h, Set.InjOn (capCore k b)
      {x : ClosedD2 | 1 / 2 * ρ_exc k b h ≤ ‖x.1 - ctr k b h‖ ∧ ‖x.1 - ctr k b h‖ < ρ_exc k b h})
    (htube_own_out : ∀ k b h x₁ x₂,
      1 / 2 * ρ_exc k b h ≤ ‖x₁.1 - ctr k b h‖ → ‖x₁.1 - ctr k b h‖ < ρ_exc k b h →
      (∀ h', ρ_exc k b h' ≤ ‖x₂.1 - ctr k b h'‖) → capCore k b x₁ ≠ capCore k b x₂)
    (htube_own_in : ∀ k b h x₁ x₂,
      1 / 2 * ρ_exc k b h ≤ ‖x₁.1 - ctr k b h‖ → ‖x₁.1 - ctr k b h‖ < ρ_exc k b h →
      ‖x₂.1 - ctr k b h‖ < 1 / 2 * ρ_exc k b h → capCore k b x₁ ≠ capCore k b x₂)
    {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool} {x₁ x₂ : ClosedD2}
    (hne : (k₁, b₁, x₁) ≠ (k₂, b₂, x₂))
    (h : swarmV5FinalM3FillHitsOnU_A1 m2 k₁ b₁)
    (h1 : 1 / 2 * ρ_exc k₁ b₁ h ≤ ‖x₁.1 - ctr k₁ b₁ h‖)
    (h2 : ‖x₁.1 - ctr k₁ b₁ h‖ < ρ_exc k₁ b₁ h) :
    capCore k₁ b₁ x₁ ≠ capCore k₂ b₂ x₂ := by
  intro hEq
  have hmem : capCore k₁ b₁ x₁ ∈ imgBall k₁ b₁ h := htube_mem k₁ b₁ h x₁ h1 h2
  by_cases yout : ∀ h' : swarmV5FinalM3FillHitsOnU_A1 m2 k₂ b₂, ρ_exc k₂ b₂ h' ≤ ‖x₂.1 - ctr k₂ b₂ h'‖
  · by_cases hkb : (k₁, b₁) = (k₂, b₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
      exact htube_own_out k₁ b₁ h x₁ x₂ h1 h2 yout hEq
    · exact Set.disjoint_left.mp (hothU k₁ b₁ h k₂ b₂ (Ne.symm hkb)) hmem
        (hEq ▸ hcore_out_mem k₂ b₂ x₂ yout)
  · push Not at yout; obtain ⟨h', yh'⟩ := yout
    by_cases yt : 1 / 2 * ρ_exc k₂ b₂ h' ≤ ‖x₂.1 - ctr k₂ b₂ h'‖
    · by_cases hsame : (⟨h.1.1, swarmV5FinalM3FillHitUToW'_A1 h⟩ :
            Σ m, swarmV5FinalM3HitsOnW'_A1 m2 m) =
          ⟨h'.1.1, swarmV5FinalM3FillHitUToW'_A1 h'⟩
      · have hkb : (k₁, b₁) = (k₂, b₂) :=
          congrArg (fun p : Σ m, swarmV5FinalM3HitsOnW'_A1 m2 m => p.2.1.1) hsame
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
        have hheq : h = h' := Subtype.ext (Prod.ext (congrArg Sigma.fst hsame)
          (congrArg (fun p : Σ m, swarmV5FinalM3HitsOnW'_A1 m2 m => p.2.1.2) hsame))
        subst hheq
        exact hne (by rw [htube_inj k₁ b₁ h ⟨h1, h2⟩ ⟨yt, yh'⟩ hEq])
      · exact Set.disjoint_left.mp (plan.V_pw hsame)
          (hsubV k₁ b₁ h hmem) (hsubV k₂ b₂ h' (hEq ▸ htube_mem k₂ b₂ h' x₂ yt yh'))
    · push Not at yt
      obtain ⟨w, hw⟩ := hcore_in_mem k₂ b₂ h' x₂ yt
      have hEq' : capCore k₁ b₁ x₁ =
          (m2.sym h'.1.1).sphere.parallelPushoff (plan.vOff h'.1.1 (swarmV5FinalM3FillHitUToW'_A1 h')) w := by
        rw [hEq, ← hw, plan.gSphere_core]
      by_cases hll : h'.1.1 = h.1.1
      · let hW' : swarmV5FinalM3HitsOnW'_A1 m2 h.1.1 := ⟨((k₂, b₂), h'.1.2), hll ▸ h'.2⟩
        by_cases hhh : hW' = swarmV5FinalM3FillHitUToW'_A1 h
        · have hkb : (k₂, b₂) = (k₁, b₁) := congrArg (fun t => t.1.1) hhh
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkb
          have hheq : h' = h := Subtype.ext (Prod.ext hll (congrArg (fun t => t.1.2) hhh))
          subst hheq
          exact htube_own_in k₂ b₂ h' x₁ x₂ h1 h2 yt hEq
        · have htr : ∀ (m : fb.B.S3.S.κ) (hm : m = h.1.1) (hu : swarmV5FinalM3HitsOnW'_A1 m2 m),
              (m2.sym m).sphere.parallelPushoff (plan.vOff m hu) w =
              (plan.gSphere h.1.1 ⟨hu.1, hm ▸ hu.2⟩).core w := by
            rintro m rfl hu; exact (plan.gSphere_core _ hu w).symm
          rw [htr h'.1.1 hll (swarmV5FinalM3FillHitUToW'_A1 h')] at hEq'
          exact Set.disjoint_left.mp (hothG k₁ b₁ h hW' hhh) hmem ⟨w, hEq'.symm⟩
      · exact Set.disjoint_left.mp (hforS k₁ b₁ h h'.1.1 hll) hmem ⟨(w, _), hEq'.symm⟩

/-- The 4 disjoint block types partitioning every transverse piped-cap intersection set (`UU ⊔ SU ⊔ US ⊔ SS`). -/
inductive SwarmV5FinalM3HitBlock (I₁ I₂ : Type) where
  | uu : SwarmV5FinalM3HitBlock I₁ I₂
  | su : I₁ → SwarmV5FinalM3HitBlock I₁ I₂
  | us : I₂ → SwarmV5FinalM3HitBlock I₁ I₂
  | ss : I₁ → I₂ → SwarmV5FinalM3HitBlock I₁ I₂
  deriving DecidableEq

/-- Membership predicate of a pair `(x₁, x₂)` in a given `SwarmV5FinalM3HitBlock`. -/
def SwarmV5FinalM3PipedAtlas.InBlock
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (k₁ k₂ : fb.B.S3.S.κ) (b₁ b₂ : Bool)
    (blk : SwarmV5FinalM3HitBlock (at_.Idx k₁ b₁) (at_.Idx k₂ b₂))
    (p : ClosedD2 × ClosedD2) : Prop :=
  match blk with
  | .uu => at_.IsOuter k₁ b₁ p.1 ∧ at_.IsOuter k₂ b₂ p.2
  | .su i₁ => at_.IsInner k₁ b₁ i₁ p.1 ∧ at_.IsOuter k₂ b₂ p.2
  | .us i₂ => at_.IsOuter k₁ b₁ p.1 ∧ at_.IsInner k₂ b₂ i₂ p.2
  | .ss i₁ i₂ => at_.IsInner k₁ b₁ i₁ p.1 ∧ at_.IsInner k₂ b₂ i₂ p.2

/-- Every point pair `(x₁, x₂)` belongs to at most one `SwarmV5FinalM3HitBlock`. -/
lemma SwarmV5FinalM3PipedAtlas.inBlock_unique
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool}
    {B₁ B₂ : SwarmV5FinalM3HitBlock (at_.Idx k₁ b₁) (at_.Idx k₂ b₂)}
    {p : ClosedD2 × ClosedD2}
    (h₁ : at_.InBlock k₁ k₂ b₁ b₂ B₁ p) (h₂ : at_.InBlock k₁ k₂ b₁ b₂ B₂ p) :
    B₁ = B₂ := by
  cases B₁ <;> cases B₂
  · rfl
  · exact (at_.not_outer_and_inner h₁.1 h₂.1).elim
  · exact (at_.not_outer_and_inner h₁.2 h₂.2).elim
  · exact (at_.not_outer_and_inner h₁.1 h₂.1).elim
  · exact (at_.not_outer_and_inner h₂.1 h₁.1).elim
  · exact congrArg _ (at_.inner_unique h₁.1 h₂.1)
  · exact (at_.not_outer_and_inner h₂.1 h₁.1).elim
  · exact (at_.not_outer_and_inner h₁.2 h₂.2).elim
  · exact (at_.not_outer_and_inner h₂.2 h₁.2).elim
  · exact (at_.not_outer_and_inner h₁.1 h₂.1).elim
  · exact congrArg _ (at_.inner_unique h₁.2 h₂.2)
  · exact (at_.not_outer_and_inner h₁.1 h₂.1).elim
  · exact (at_.not_outer_and_inner h₂.1 h₁.1).elim
  · exact (at_.not_outer_and_inner h₂.2 h₁.2).elim
  · exact (at_.not_outer_and_inner h₂.1 h₁.1).elim
  · exact congrArg₂ _ (at_.inner_unique h₁.1 h₂.1) (at_.inner_unique h₁.2 h₂.2)

/-- Every genuine hit `(k₁, b₁, x₁) ≠ (k₂, b₂, x₂)` lies in a unique `SwarmV5FinalM3HitBlock`
(zero neck hits!). -/
lemma SwarmV5FinalM3PipedAtlas.existsUnique_block
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool} {p : ClosedD2 × ClosedD2}
    (hne : (k₁, b₁, p.1) ≠ (k₂, b₂, p.2))
    (hEq : swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁ p.1 =
           swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂ p.2) :
    ∃! B : SwarmV5FinalM3HitBlock (at_.Idx k₁ b₁) (at_.Idx k₂ b₂),
      at_.InBlock k₁ k₂ b₁ b₂ B p := by
  have h1 : at_.IsOuter k₁ b₁ p.1 ∨ ∃ i₁, at_.IsInner k₁ b₁ i₁ p.1 := by
    by_cases ho : at_.IsOuter k₁ b₁ p.1
    · exact Or.inl ho
    · unfold SwarmV5FinalM3PipedAtlas.IsOuter at ho; push Not at ho
      obtain ⟨i₁, hi₁⟩ := ho
      by_cases ht : 1 / 2 * at_.ρ_exc k₁ b₁ i₁ ≤ ‖p.1.1 - at_.ctr k₁ b₁ i₁‖
      · exact (at_.no_tube_hit hne i₁ ht hi₁ hEq).elim
      · exact Or.inr ⟨i₁, not_le.mp ht⟩
  have h2 : at_.IsOuter k₂ b₂ p.2 ∨ ∃ i₂, at_.IsInner k₂ b₂ i₂ p.2 := by
    by_cases ho : at_.IsOuter k₂ b₂ p.2
    · exact Or.inl ho
    · unfold SwarmV5FinalM3PipedAtlas.IsOuter at ho; push Not at ho
      obtain ⟨i₂, hi₂⟩ := ho
      by_cases ht : 1 / 2 * at_.ρ_exc k₂ b₂ i₂ ≤ ‖p.2.1 - at_.ctr k₂ b₂ i₂‖
      · exact (at_.no_tube_hit hne.symm i₂ ht hi₂ hEq.symm).elim
      · exact Or.inr ⟨i₂, not_le.mp ht⟩
  rcases h1 with ho1 | ⟨i₁, hi1⟩ <;> rcases h2 with ho2 | ⟨i₂, hi2⟩
  · exact ⟨.uu, ⟨ho1, ho2⟩, fun _ hB => at_.inBlock_unique hB ⟨ho1, ho2⟩⟩
  · exact ⟨.us i₂, ⟨ho1, hi2⟩, fun _ hB => at_.inBlock_unique hB ⟨ho1, hi2⟩⟩
  · exact ⟨.su i₁, ⟨hi1, ho2⟩, fun _ hB => at_.inBlock_unique hB ⟨hi1, ho2⟩⟩
  · exact ⟨.ss i₁ i₂, ⟨hi1, hi2⟩, fun _ hB => at_.inBlock_unique hB ⟨hi1, hi2⟩⟩

/-- Canonical block classifier on the unified hit type
`{p : ClosedD2 × ClosedD2 | (k₁, b₁, p.1) ≠ (k₂, b₂, p.2) ∧ core₁ p.1 = core₂ p.2}`. -/
def SwarmV5FinalM3PipedAtlas.hitBlock
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (k₁ k₂ : fb.B.S3.S.κ) (b₁ b₂ : Bool)
    (p : {p : ClosedD2 × ClosedD2 |
      (k₁, b₁, p.1) ≠ (k₂, b₂, p.2) ∧
      swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁ p.1 =
        swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂ p.2}) :
    SwarmV5FinalM3HitBlock (at_.Idx k₁ b₁) (at_.Idx k₂ b₂) :=
  (at_.existsUnique_block p.2.1 p.2.2).choose

lemma SwarmV5FinalM3PipedAtlas.hitBlock_spec
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool}
    (p : {p : ClosedD2 × ClosedD2 |
      (k₁, b₁, p.1) ≠ (k₂, b₂, p.2) ∧
      swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁ p.1 =
        swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂ p.2}) :
    at_.InBlock k₁ k₂ b₁ b₂ (at_.hitBlock k₁ k₂ b₁ b₂ p) p.1 :=
  (at_.existsUnique_block p.2.1 p.2.2).choose_spec.1

lemma SwarmV5FinalM3PipedAtlas.hitBlock_eq_iff
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool}
    (p : {p : ClosedD2 × ClosedD2 |
      (k₁, b₁, p.1) ≠ (k₂, b₂, p.2) ∧
      swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁ p.1 =
        swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂ p.2})
    (B : SwarmV5FinalM3HitBlock (at_.Idx k₁ b₁) (at_.Idx k₂ b₂)) :
    at_.hitBlock k₁ k₂ b₁ b₂ p = B ↔ at_.InBlock k₁ k₂ b₁ b₂ B p.1 :=
  ⟨fun h => h ▸ at_.hitBlock_spec p,
   fun h => at_.inBlock_unique (at_.hitBlock_spec p) h⟩

/-- Distinct points inside `su i₁` or `us i₂` or `ss i₁ i₂` (`i₁ ≠ i₂`) are automatically unequal
even when `(k₁, b₁) = (k₂, b₂)`. -/
lemma SwarmV5FinalM3PipedAtlas.su_ne
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool} {i₁ : at_.Idx k₁ b₁} {x₁ x₂ : ClosedD2}
    (h₁ : at_.IsInner k₁ b₁ i₁ x₁) (h₂ : at_.IsOuter k₂ b₂ x₂) :
    (k₁, b₁, x₁) ≠ (k₂, b₂, x₂) := fun h => by
  have hk : k₁ = k₂ := congrArg Prod.fst h
  have hb : b₁ = b₂ := congrArg (fun q => q.2.1) h
  subst hk; subst hb
  have hx : x₁ = x₂ := congrArg (fun q => q.2.2) h
  subst hx; exact at_.not_outer_and_inner h₂ h₁

lemma SwarmV5FinalM3PipedAtlas.ss_ne_of_idx
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool} {i₁ : at_.Idx k₁ b₁} {i₂ : at_.Idx k₂ b₂}
    {x₁ x₂ : ClosedD2}
    (h₁ : at_.IsInner k₁ b₁ i₁ x₁) (h₂ : at_.IsInner k₂ b₂ i₂ x₂)
    (hne : (⟨(k₁, b₁), i₁⟩ : Σ kb : fb.B.S3.S.κ × Bool, at_.Idx kb.1 kb.2) ≠ ⟨(k₂, b₂), i₂⟩) :
    (k₁, b₁, x₁) ≠ (k₂, b₂, x₂) := fun h => by
  have hk : k₁ = k₂ := congrArg Prod.fst h
  have hb : b₁ = b₂ := congrArg (fun q => q.2.1) h
  subst hk; subst hb
  have hx : x₁ = x₂ := congrArg (fun q => q.2.2) h
  subst hx; exact hne (by rw [at_.inner_unique h₁ h₂])

end PipedAtlasAndPartition

#print axioms swarmV5FinalM3Fill_glue_block_involution
#print axioms swarmV5FinalM3Fill_inner_cap_sign_both
#print axioms swarmV5FinalM3Fill_no_tube_hit_of_voronoi
#print axioms SwarmV5FinalM3PipedAtlas.existsUnique_block

end Poincare4DModern.Core
