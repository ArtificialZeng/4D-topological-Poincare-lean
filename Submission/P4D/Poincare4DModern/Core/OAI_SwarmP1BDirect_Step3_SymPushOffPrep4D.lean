import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_SymPushOffHelpers4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18WholeCapThinning4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 5A2a: Symmetric Push-Off Preparation & Straightening

Prepares a positive-genus smooth model surface stage `(S, C_A, C_B)` against a finite family of
self-transverse external caps `D : ∀ t : Fin m, SmoothCap4D (b_D t)`:
1. Perturbs `(C_A, C_B)` against fixed `D` (`v2Asm_prep_caps_against_fixed`) and standardizes
   all `2g` handle collars avoiding `Z_ext := ⋃ t, (D t.core ∪ b_D t)` (`p1bStep3_standardize_stage_caps`).
2. Enumerates all hits `(uD_h t i, a_h t i, uC_h t i)`, chooses separated balls `r₀ t i` avoiding
   all self-DPs of `D t`, and builds smooth interior+radial escape arcs `γ₁ t i`, `γ_full t i`.
3. Constructs per-hit compactly supported straightening diffeomorphisms `Ψ_str t i` via
   `p1bStep3_transverse_flatFiber_straighten` fixing `S.thickening`, ALL `(C2 b').core`, and
   `D t.core '' {r₀ / 4 ≤ ‖· - uD‖}`, straightening `D t` onto the flat fiber of `C2 (a_h t i)`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Section 1 — General Utilities -/

section SymPushOffUtils

/-- Re-index a `FramedDiskBoundary M K₁` to any obstacle `K₂` disjoint from `Set.range b.map`. -/
def p1bStep3_bdy_changeObstacle {M : Type*} [TopologicalSpace M] {K₁ K₂ : Set M}
    (b : FramedDiskBoundary M K₁) (hdisj : Disjoint (Set.range b.map) K₂) :
    FramedDiskBoundary M K₂ where
  map := b.map
  isEmbedding := b.isEmbedding
  disjoint_obstacle := hdisj

/-- Re-index a `SmoothCap4D b` to another boundary `b'` with identical `.map` and obstacle `K₂`. -/
def p1bStep3_cap_changeObstacle
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C : SmoothCap4D b₁) (hmap : b₁.map = b₂.map)
    (hdisj : Disjoint (Set.range C.disc.framing) K₂) : SmoothCap4D b₂ where
  disc :=
    { framing := C.disc.framing
      locally_injective := C.disc.locally_injective
      agrees_boundary := fun p => (C.disc.agrees_boundary p).trans (congrFun hmap p)
      disjoint_K := hdisj
      extMap := C.disc.extMap
      contMDiff_extMap := C.disc.contMDiff_extMap
      extMap_eq := C.disc.extMap_eq }
  bij_fderiv := C.bij_fderiv
  open_disj_bdy := by
    change Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b₂.map)
    rw [← hmap]; exact C.open_disj_bdy

/-- Uniform threshold `r ∈ [base, 1)` dominating any `[Fintype ι]` family of `< 1` bounds. -/
lemma p1bStep3_exists_r_in_Ico {ι : Type*} [Fintype ι]
    (r_lo : ι → ℝ) (h_lt : ∀ i, r_lo i < 1) {base : ℝ} (hbase : base < 1) :
    ∃ r : ℝ, base ≤ r ∧ r < 1 ∧ ∀ i, r_lo i ≤ r := by
  classical
  have haux : ∀ s : Finset ι, ∃ r : ℝ, base ≤ r ∧ r < 1 ∧ ∀ i ∈ s, r_lo i ≤ r := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨base, le_rfl, hbase, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    | @insert a s ha ih =>
        obtain ⟨r, hbr, hr1, hrs⟩ := ih
        refine ⟨max r (r_lo a), hbr.trans (le_max_left _ _), max_lt hr1 (h_lt a), fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact le_max_right _ _
        · exact (hrs i his).trans (le_max_left _ _)
  obtain ⟨r, h1, h2, h3⟩ := haux Finset.univ
  exact ⟨r, h1, h2, fun i => h3 i (Finset.mem_univ i)⟩

/-- Uniform positive threshold `ρ ∈ (0, base]` below any `[Fintype ι]` family of positive bounds. -/
lemma p1bStep3_exists_pos_le_all {ι : Type*} [Fintype ι]
    (ρ_hi : ι → ℝ) (h_pos : ∀ i, 0 < ρ_hi i) {base : ℝ} (hbase : 0 < base) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ base ∧ ∀ i, ρ ≤ ρ_hi i := by
  classical
  have haux : ∀ s : Finset ι, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ base ∧ ∀ i ∈ s, ρ ≤ ρ_hi i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨base, hbase, le_rfl, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
    | @insert a s ha ih =>
        obtain ⟨ρ, hρ0, hρb, hρs⟩ := ih
        refine ⟨min ρ (ρ_hi a), lt_min hρ0 (h_pos a), (min_le_left _ _).trans hρb, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hρs i his)
  obtain ⟨ρ, h1, h2, h3⟩ := haux Finset.univ
  exact ⟨ρ, h1, h2, fun i => h3 i (Finset.mem_univ i)⟩

/-- Disjoint compact sets in a metric space admit disjoint open neighborhoods. -/
lemma p1bStep3_disjoint_open_nhds_of_compact {M : Type*} [MetricSpace M]
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ U₁ U₂ : Set M, IsOpen U₁ ∧ IsOpen U₂ ∧ K₁ ⊆ U₁ ∧ K₂ ⊆ U₂ ∧ Disjoint U₁ U₂ := by
  obtain ⟨δ, hδ0, hδ_sub⟩ := hK₁.exists_thickening_subset_open hK₂.isClosed.isOpen_compl hdisj.subset_compl_right
  refine ⟨Metric.thickening (δ / 2) K₁, Metric.thickening (δ / 2) K₂,
    Metric.isOpen_thickening, Metric.isOpen_thickening,
    Metric.self_subset_thickening (half_pos hδ0) K₁,
    Metric.self_subset_thickening (half_pos hδ0) K₂, ?_⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rcases Metric.mem_thickening_iff.mp hx1 with ⟨a, ha, hda⟩
  rcases Metric.mem_thickening_iff.mp hx2 with ⟨b, hb, hdb⟩
  have hba : dist b a < δ := by
    calc dist b a ≤ dist b x + dist x a := dist_triangle b x a
      _ = dist x b + dist x a := by rw [dist_comm b x]
      _ < δ / 2 + δ / 2 := add_lt_add hdb hda
      _ = δ := by ring
  exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨a, ha, hba⟩) hb

/-- Any self-double point `x ≠ y` of a `SmoothCap4D` lies strictly in `OpenD2`. -/
lemma p1bStep3_cap_dp_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (x y : ClosedD2) (hne : x ≠ y) (hEq : D.disc.core x = D.disc.core y) :
    ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1 := by
  have hone : ∀ a c : ClosedD2, a ≠ c → D.disc.core a = D.disc.core c → ‖(a : Euc2)‖ < 1 := by
    intro a c hac hE
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp a.2) fun ha1 => ?_
    let pa : attachingRegion := ⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩
    by_cases hc1 : ‖(c : Euc2)‖ = 1
    · let pc : attachingRegion := ⟨(c, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hc1⟩
      have hbEq : b.map pa = b.map pc := by
        rw [← D.disc.agrees_boundary pa, ← D.disc.agrees_boundary pc]; exact hE
      exact hac (congrArg (fun p : attachingRegion => p.1.1) (b.isEmbedding.injective hbEq))
    · have hclt : ‖(c : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp c.2) hc1
      exact Set.disjoint_left.mp D.open_disj_bdy
        ⟨(c, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hclt,
          hE.symm.trans (D.disc.agrees_boundary pa)⟩
        ⟨pa, rfl⟩
  exact ⟨hone x y hne hEq, hone y x hne.symm hEq.symm⟩

/-- `‖u₁ - u₂‖ ≤ ‖euc2ProdToEuc4 (u₁, w₁) - euc2ProdToEuc4 (u₂, w₂)‖`. -/
lemma p1bStep3_norm_fst_le_euc4 (u₁ w₁ u₂ w₂ : Euc2) :
    ‖u₁ - u₂‖ ≤ ‖euc2ProdToEuc4 (u₁, w₁) - euc2ProdToEuc4 (u₂, w₂)‖ := by
  have hsq : ‖u₁ - u₂‖ ^ 2 ≤ ‖euc2ProdToEuc4 (u₁, w₁) - euc2ProdToEuc4 (u₂, w₂)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply, euc2ProdToEuc4, mkEuc4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [sq_nonneg (w₁ 0 - w₂ 0), sq_nonneg (w₁ 1 - w₂ 1)]
  nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (euc2ProdToEuc4 (u₁, w₁) - euc2ProdToEuc4 (u₂, w₂))]

/-- Local smooth open tube embedding `(W_loc, C.disc.extMap, inv_loc)` around `(u₀, 0)` on any
`SmoothCap4D b`, contained inside `Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_max`. -/
lemma p1bStep3_cap_local_open_emb
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (u₀ : ClosedD2) {r_max : ℝ} (hrmax : 0 < r_max) :
    ∃ (W_loc : Set Euc4) (inv_loc : M → Euc4),
      IsOpen W_loc ∧ IsOpen (C.disc.extMap '' W_loc) ∧
      euc2ProdToEuc4 (u₀.1, 0) ∈ W_loc ∧
      W_loc ⊆ Metric.ball (euc2ProdToEuc4 (u₀.1, 0)) r_max ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.disc.extMap W_loc ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_loc (C.disc.extMap '' W_loc) ∧
      (∀ z ∈ W_loc, inv_loc (C.disc.extMap z) = z) ∧
      (∀ y ∈ C.disc.extMap '' W_loc, C.disc.extMap (inv_loc y) = y) := by
  classical
  let p₀ : StandardHandle := (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  let z₀ : Euc4 := handleToEuc4 p₀
  let y₀ : M := C.disc.extMap z₀
  let ch := chartAt Euc4 y₀
  have hy₀_src : y₀ ∈ ch.source := mem_chart_source Euc4 y₀
  let f : Euc4 → Euc4 := ch ∘ C.disc.extMap
  have hf_at : ContDiffAt ℝ ∞ f z₀ := by
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch y₀ :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds hy₀_src)
    exact (hch_at.comp z₀ C.disc.contMDiff_extMap.contMDiffAt).contDiffAt
  have hbij := C.bij_fderiv p₀
  let f' : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z₀)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hstrict : HasStrictFDerivAt f (f' : Euc4 →L[ℝ] Euc4) z₀ :=
    hf_at.hasStrictFDerivAt_fderiv (by simp)
  let loc := hstrict.toOpenPartialHomeomorph f
  have hz₀_src : z₀ ∈ loc.source := hstrict.mem_toOpenPartialHomeomorph_source
  let U_ch : Set Euc4 := C.disc.extMap ⁻¹' ch.source
  have hUch_open : IsOpen U_ch := ch.open_source.preimage C.disc.contMDiff_extMap.continuous
  have hf_cd_on : ContDiffOn ℝ ∞ f U_ch := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U_ch :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        C.disc.contMDiff_extMap.contMDiffOn (fun _ hz => hz)
    rwa [contMDiffOn_iff_contDiffOn] at h1
  let C_inv : ℝ := 1 + ‖(f'.symm : Euc4 →L[ℝ] Euc4)‖
  have hCinv_pos : 0 < C_inv := by positivity
  let W_loc : Set Euc4 :=
    loc.source ∩ U_ch ∩ Metric.ball z₀ r_max ∩
      (fderiv ℝ f) ⁻¹' Metric.ball (f' : Euc4 →L[ℝ] Euc4) (1 / (2 * C_inv))
  have hWloc_open : IsOpen W_loc :=
    ((hf_cd_on.continuousOn_fderiv_of_isOpen hUch_open (by simp)).mono
      (inter_subset_left.trans inter_subset_right)).isOpen_inter_preimage
      ((loc.open_source.inter hUch_open).inter Metric.isOpen_ball) Metric.isOpen_ball
  have hz₀_W : z₀ ∈ W_loc := by
    refine ⟨⟨⟨hz₀_src, hy₀_src⟩, Metric.mem_ball_self hrmax⟩, ?_⟩
    change fderiv ℝ f z₀ ∈ Metric.ball (f' : Euc4 →L[ℝ] Euc4) (1 / (2 * C_inv))
    have hEq : fderiv ℝ f z₀ = (f' : Euc4 →L[ℝ] Euc4) := rfl
    rw [hEq]; exact Metric.mem_ball_self (by positivity)
  have hWloc_bij : ∀ z ∈ W_loc, Function.Bijective (fderiv ℝ f z) := by
    intro z hz
    have hdist : ‖fderiv ℝ f z - (f' : Euc4 →L[ℝ] Euc4)‖ < 1 / (2 * C_inv) :=
      mem_ball_iff_norm.mp hz.2
    have hinj : Function.Injective (fderiv ℝ f z).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv0 : fderiv ℝ f z v = 0 := hv
      have hv_f : ‖v‖ ≤ C_inv * ‖f' v‖ := by
        have h1 : (f'.symm : Euc4 →L[ℝ] Euc4) (f' v) = v := f'.symm_apply_apply v
        have h2 := ContinuousLinearMap.le_opNorm (f'.symm : Euc4 →L[ℝ] Euc4) (f' v)
        rw [h1] at h2; dsimp only [C_inv]; nlinarith [norm_nonneg (f' v)]
      have hsub : (fderiv ℝ f z - (f' : Euc4 →L[ℝ] Euc4)) v = -(f' v) := by simp [hv0]
      have h3 : ‖f' v‖ ≤ (1 / (2 * C_inv)) * ‖v‖ := by
        have h4 := ContinuousLinearMap.le_opNorm (fderiv ℝ f z - (f' : Euc4 →L[ℝ] Euc4)) v
        rw [hsub, norm_neg] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg v))
      have h4 : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        have h5 : C_inv * ((1 / (2 * C_inv)) * ‖v‖) = (1 / 2 : ℝ) * ‖v‖ := by field_simp [hCinv_pos.ne']
        calc ‖v‖ ≤ C_inv * ‖f' v‖ := hv_f
          _ ≤ C_inv * ((1 / (2 * C_inv)) * ‖v‖) := mul_le_mul_of_nonneg_left h3 hCinv_pos.le
          _ = (1 / 2 : ℝ) * ‖v‖ := h5
      exact norm_eq_zero.mp (by linarith only [h4, norm_nonneg v])
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let inv_loc : M → Euc4 := loc.symm ∘ ch
  have hfW_open : IsOpen (f '' W_loc) := by
    have heq : f '' W_loc = loc.target ∩ loc.symm ⁻¹' W_loc := by
      ext q; constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨loc.map_source hz.1.1.1, ?_⟩
        change loc.symm (loc z) ∈ W_loc; rw [loc.left_inv hz.1.1.1]; exact hz
      · rintro ⟨hq, hqW⟩
        exact ⟨loc.symm q, hqW, loc.right_inv hq⟩
    rw [heq]
    exact loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hWloc_open
  have hFW_eq : C.disc.extMap '' W_loc = ch.source ∩ ch ⁻¹' (f '' W_loc) := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨hz.1.1.2, ⟨z, hz, rfl⟩⟩
    · rintro ⟨hy_src, ⟨z, hz, hfz⟩⟩
      exact ⟨z, hz, ch.injOn hz.1.1.2 hy_src hfz⟩
  have hFW_open : IsOpen (C.disc.extMap '' W_loc) := by
    rw [hFW_eq]
    exact ch.continuousOn.isOpen_inter_preimage ch.open_source hfW_open
  have hleft : ∀ z ∈ W_loc, inv_loc (C.disc.extMap z) = z := fun z hz => loc.left_inv hz.1.1.1
  have hright : ∀ y ∈ C.disc.extMap '' W_loc, C.disc.extMap (inv_loc y) = y := by
    rintro _ ⟨z, hz, rfl⟩; rw [hleft z hz]
  have hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_loc (C.disc.extMap '' W_loc) := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (C.disc.extMap z) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds hz.1.1.2)
    have hfz_at : ContDiffAt ℝ ∞ f z := hf_cd_on.contDiffAt (hUch_open.mem_nhds hz.1.1.2)
    have hbij_z := hWloc_bij z hz
    let fz : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
      (LinearMap.ker_eq_bot.mpr hbij_z.1) (LinearMap.range_eq_top.mpr hbij_z.2)
    have hfz_strict : HasStrictFDerivAt f (fz : Euc4 →L[ℝ] Euc4) z := hfz_at.hasStrictFDerivAt_fderiv (by simp)
    let loc_z := hfz_strict.toOpenPartialHomeomorph f
    have hlocz_cd : ContDiffAt ℝ ∞ loc_z.symm (f z) := hfz_at.to_localInverse hfz_strict.hasFDerivAt (by simp)
    have hz_zsrc : z ∈ loc_z.source := hfz_strict.mem_toOpenPartialHomeomorph_source
    have hfz_ztgt : f z ∈ loc_z.target := loc_z.map_source hz_zsrc
    have hev : loc.symm =ᶠ[𝓝 (f z)] loc_z.symm := by
      have h2 : ∀ᶠ q in 𝓝 (f z), loc_z.symm q ∈ loc.source := by
        have h0 : loc_z.symm (f z) = z := loc_z.left_inv hz_zsrc
        exact hlocz_cd.continuousAt.preimage_mem_nhds (loc.open_source.mem_nhds (h0.symm ▸ hz.1.1.1))
      filter_upwards [loc_z.open_target.mem_nhds hfz_ztgt, h2] with q hq1 hq2
      have h3 := loc.left_inv hq2
      have h4 : f (loc_z.symm q) = q := loc_z.right_inv hq1
      change loc.symm (f (loc_z.symm q)) = loc_z.symm q at h3
      rwa [h4] at h3
    have hloc_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ loc.symm (ch (C.disc.extMap z)) :=
      (hlocz_cd.congr_of_eventuallyEq hev).contMDiffAt
    exact (hloc_cd.comp (C.disc.extMap z) hch_at).contMDiffWithinAt
  exact ⟨W_loc, inv_loc, hWloc_open, hFW_open, hz₀_W,
    inter_subset_left.trans inter_subset_right,
    C.disc.contMDiff_extMap.contMDiffOn, hinv_cd, hleft, hright⟩

end SymPushOffUtils

/-! ## Section 2 — Packaged Preparation & Straightening Data (`P1BStep3SymPushOffPrep`) -/

section SymPushOffPrep

/-- Prepared standardized caps, enumerated hits, escape arcs, and per-hit flat-fiber
straightening diffeomorphisms for symmetric contraction push-off. -/
structure P1BStep3SymPushOffPrep
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (V_room : Set M)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t)) where
  C2 : ∀ a : Fin S.toThickened.genus × Bool,
    SmoothCap4D (if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1)
  δ : Fin S.toThickened.genus × Bool → ℝ
  Λ : Fin S.toThickened.genus × Bool → ℝ
  hδΛ : ∀ a, 0 < δ a ∧ δ a ≤ 1 / 8 ∧ 0 < Λ a ∧ Λ a ≤ 1 / 2
  hC2_col : ∀ a (p : StandardHandle), 1 - δ a / 4 ≤ ‖(p.1 : Euc2)‖ →
    (C2 a).disc.framing p = S.torusMap a.1 (extBasisModel4D a.2 (collarLinMap (Λ a) (handleToEuc4 p)))
  hC2_V : ∀ a, (C2 a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room
  hC2_disj : ∀ a, Disjoint ((C2 a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    S.toThickened.thickening
  m_hits : Fin m → ℕ
  uD_h : ∀ t, Fin (m_hits t) → ClosedD2
  a_h : ∀ t, Fin (m_hits t) → Fin S.toThickened.genus × Bool
  uC_h : ∀ t, Fin (m_hits t) → ClosedD2
  hhit_eq : ∀ t i, (D t).disc.core (uD_h t i) = (C2 (a_h t i)).disc.core (uC_h t i)
  hhit_uC_lt : ∀ t i, ‖(uC_h t i : Euc2)‖ < 1 - δ (a_h t i)
  hhit_complete : ∀ t (x : ClosedD2) (b' : Fin S.toThickened.genus × Bool) (z : ClosedD2),
    (D t).disc.core x = (C2 b').disc.core z → ∃ i : Fin (m_hits t), uD_h t i = x
  r₀ : ∀ t, Fin (m_hits t) → ℝ
  hr0_pos : ∀ t i, 0 < r₀ t i
  hr0_in : ∀ t i, ‖(uD_h t i : Euc2)‖ + 2 * r₀ t i < 1
  hr0_sep : ∀ t, Pairwise fun i j => 2 * r₀ t i + 2 * r₀ t j < ‖(uD_h t i : Euc2) - (uD_h t j : Euc2)‖
  hr0_V : ∀ t i (u : ClosedD2), ‖(u : Euc2) - (uD_h t i : Euc2)‖ ≤ 2 * r₀ t i → (D t).disc.core u ∈ V_room
  hr0_nodp : ∀ t i (u : ClosedD2), ‖(u : Euc2) - (uD_h t i : Euc2)‖ ≤ 2 * r₀ t i →
    ∀ v : ClosedD2, u ≠ v → (D t).disc.core u ≠ (D t).disc.core v
  r₁ : Fin S.toThickened.genus × Bool → ℝ
  hr1_bounds : ∀ a, 0 < r₁ a ∧ 1 - δ a < r₁ a ∧ r₁ a < 1 - δ a / 4 ∧ r₁ a < 1
  γ₁ : ∀ t, Fin (m_hits t) → ℝ → Euc2
  γ_full : ∀ t, Fin (m_hits t) → ℝ → Euc2
  hγ1_cd : ∀ t i, ContDiff ℝ ∞ (γ₁ t i)
  hγ1_0 : ∀ t i, γ₁ t i 0 = (uC_h t i : Euc2)
  hγ1_1 : ∀ t i, γ₁ t i 1 = r₁ (a_h t i) • torusAntiE0
  hγ1_inj : ∀ t i, Function.Injective (γ₁ t i)
  hγ1_imm : ∀ t i (τ : ℝ), deriv (γ₁ t i) τ ≠ 0
  hγ1_le : ∀ t i, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ t i τ‖ ≤ r₁ (a_h t i)
  hγfull_props : ∀ t i,
    ContDiff ℝ ∞ (γ_full t i) ∧
    (∀ τ ∈ Set.Ico (0 : ℝ) 1, ‖γ_full t i τ‖ < 1) ∧
    γ_full t i 1 = torusAntiE0 ∧ ‖γ_full t i 1‖ = 1 ∧
    γ_full t i '' Set.Icc (0 : ℝ) 1 =
      (γ₁ t i '' Set.Icc (0 : ℝ) 1) ∪ (v2AsmRadialRay (r₁ (a_h t i)) 1 '' Set.Icc (0 : ℝ) 1)
  hγfull_sub_D2 : ∀ t i τ, τ ∈ Set.Icc (0 : ℝ) 1 → γ_full t i τ ∈ ClosedD2
  hγfull_no_self : ∀ t i, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ ClosedD2, γ_full t i τ ≠ y →
    (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (γ_full t i τ, 0)) ≠
      (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (y, 0))
  hγfull_no_other_core : ∀ t i (b' : Fin S.toThickened.genus × Bool), b' ≠ a_h t i →
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ ClosedD2,
      (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (γ_full t i τ, 0)) ≠
        (C2 b').disc.extMap (euc2ProdToEuc4 (y, 0))
  hγfull_no_Dout : ∀ t i, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ v : ClosedD2,
    r₀ t i / 4 ≤ ‖(v : Euc2) - (uD_h t i : Euc2)‖ →
    (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (γ_full t i τ, 0)) ≠ (D t).disc.core v
  δ_u : ∀ t, Fin (m_hits t) → ℝ
  δ_w : ∀ t, Fin (m_hits t) → ℝ
  δ_w' : ∀ t, Fin (m_hits t) → ℝ
  r_flat' : ∀ t, Fin (m_hits t) → ℝ
  W_loc : ∀ t, Fin (m_hits t) → Set Euc4
  inv_loc : ∀ t, Fin (m_hits t) → M → Euc4
  Ψ_str : ∀ t, Fin (m_hits t) → SmoothDiffeo4D M
  hδu0 : ∀ t i, 0 < δ_u t i
  hδw0 : ∀ t i, 0 < δ_w t i
  hδw'0 : ∀ t i, 0 < δ_w' t i
  hδw'_le : ∀ t i, δ_w' t i ≤ δ_w t i
  hrflat'0 : ∀ t i, 0 < r_flat' t i
  hrflat'_le : ∀ t i, r_flat' t i ≤ r₀ t i / 4
  hWl_left : ∀ t i, ∀ z ∈ W_loc t i, inv_loc t i ((C2 (a_h t i)).disc.extMap z) = z
  hbox_prop : ∀ t i (u w : Euc2), ‖u - (uC_h t i : Euc2)‖ ≤ δ_u t i → ‖w‖ ≤ δ_w t i →
    euc2ProdToEuc4 (u, w) ∈ W_loc t i ∧ ‖u‖ < 1 - δ (a_h t i) ∧
    (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ V_room
  hΨ_out_box : ∀ t i (y : M), y ∉ (C2 (a_h t i)).disc.extMap ''
      (euc2ProdToEuc4 '' (Metric.closedBall (uC_h t i : Euc2) (δ_u t i) ×ˢ Metric.closedBall (0 : Euc2) (δ_w t i))) →
    Ψ_str t i y = y
  hbox_disj_Dout : ∀ t i, Disjoint ((C2 (a_h t i)).disc.extMap ''
      (euc2ProdToEuc4 '' (Metric.closedBall (uC_h t i : Euc2) (δ_u t i) ×ˢ Metric.closedBall (0 : Euc2) (δ_w t i))))
    ((D t).disc.core '' {x : ClosedD2 | r₀ t i / 4 ≤ ‖(x : Euc2) - (uD_h t i : Euc2)‖})
  hΨ_out_V : ∀ t i (y : M), y ∉ V_room → Ψ_str t i y = y
  hΨ_fix_S : ∀ t i, ∀ y ∈ S.toThickened.thickening, Ψ_str t i y = y
  hΨ_fix_C2 : ∀ t i (b' : Fin S.toThickened.genus × Bool) (z : ClosedD2),
    Ψ_str t i ((C2 b').disc.core z) = (C2 b').disc.core z
  hfib_disj : ∀ t i, Disjoint ((C2 (a_h t i)).disc.extMap ''
      (euc2ProdToEuc4 '' ({(uC_h t i : Euc2)} ×ˢ Metric.closedBall (0 : Euc2) (δ_w' t i / 2))))
    (S.toThickened.thickening ∪
      (⋃ b' : {b' : Fin S.toThickened.genus × Bool // b' ≠ a_h t i},
        (Set.range (C2 b'.1).disc.core ∪
          Set.range (if b'.1.2 then S.toThickened.basisB b'.1.1 else S.toThickened.basisA b'.1.1).map)) ∪
      Set.range (if (a_h t i).2 then S.toThickened.basisB (a_h t i).1 else S.toThickened.basisA (a_h t i).1).map ∪
      ((C2 (a_h t i)).disc.core '' {x : ClosedD2 | δ_u t i ≤ ‖(x : Euc2) - (uC_h t i : Euc2)‖}))
  hΨ_flat : ∀ t i (z : ClosedD2), ‖(z : Euc2) - (uD_h t i : Euc2)‖ ≤ r_flat' t i →
    ∃ w : Euc2, ‖w‖ < δ_w' t i / 2 ∧
      Ψ_str t i ((D t).disc.core z) = (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (uC_h t i, w))

set_option maxHeartbeats 1600000 in
/-- Constructs `P1BStep3SymPushOffPrep` (Steps 1–4 of symmetric contraction push-off). -/
theorem p1bStep3_symPushOff_prepare
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_A : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
    (C_B : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j))
    (hCA_disj : ∀ j, Disjoint ((C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCB_disj : ∀ j, Disjoint ((C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (V_room : Set M) (hV_open : IsOpen V_room) (hV_K : Disjoint V_room K)
    (hV_S : S.toThickened.thickening \ Set.range b.map ⊆ V_room)
    (hV_CA : ∀ j, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room)
    (hV_CB : ∀ j, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room)
    {m : ℕ} {K_D : Fin m → Set M} {b_D : ∀ t : Fin m, FramedDiskBoundary M (K_D t)}
    (D : ∀ t : Fin m, SmoothCap4D (b_D t))
    (hD_self : ∀ t (x y : ClosedD2), x ≠ y →
      IsManifoldTransverseAt 4 (discCoreMap4D (D t).disc) (discCoreMap4D (D t).disc) x.1 y.1)
    (hD_disj_S : ∀ t, Disjoint (Set.range (D t).disc.core ∪ Set.range (b_D t).map) S.toThickened.thickening)
    (hV_bD : ∀ t, Disjoint V_room (Set.range (b_D t).map)) :
    Nonempty (P1BStep3SymPushOffPrep S V_room D) := by
  classical
  let g := S.toThickened.genus
  let Idx := Fin g × Bool
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_idx (a : Idx) : FramedDiskBoundary M K :=
    if a.2 then S.toThickened.basisB a.1 else S.toThickened.basisA a.1
  let C_init (a : Idx) : SmoothCap4D (b_idx a) :=
    match a with
    | ⟨j, false⟩ => C_A j
    | ⟨j, true⟩ => C_B j
  have hCinit_disj : ∀ a : Idx,
      Disjoint ((C_init a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening := by
    rintro ⟨j, s⟩; cases s
    · exact hCA_disj j
    · exact hCB_disj j
  have hCinit_V : ∀ a : Idx,
      (C_init a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room := by
    rintro ⟨j, s⟩; cases s
    · exact hV_CA j
    · exact hV_CB j
  have hbidx_sub_th : ∀ a : Idx, Set.range (b_idx a).map ⊆ S.toThickened.thickening := fun a =>
    (p1bStep3_torusBasis_subset_thickening_sdiff_bdy S a.1 a.2).trans sdiff_subset
  -- Step 1: Perturb `C_init` into self/mutually transverse, triple-free `C1` against fixed `D`.
  let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let b_e (i : Fin (Fintype.card Idx)) : FramedDiskBoundary M (∅ : Set M) :=
    p1bStep3_bdy_changeObstacle (b_idx (eIdx i)) (disjoint_empty _)
  let C_e (i : Fin (Fintype.card Idx)) : SmoothCap4D (b_e i) :=
    p1bStep3_cap_changeObstacle (C_init (eIdx i)) rfl (disjoint_empty _)
  let bD_e (t : Fin m) : FramedDiskBoundary M (∅ : Set M) :=
    p1bStep3_bdy_changeObstacle (b_D t) (disjoint_empty _)
  let D_e (t : Fin m) : SmoothCap4D (bD_e t) :=
    p1bStep3_cap_changeObstacle (D t) rfl (disjoint_empty _)
  let B_D_all : Set M := ⋃ t : Fin m, Set.range (b_D t).map
  have hBD_cl : IsClosed B_D_all :=
    isClosed_iUnion_of_finite fun t => (isCompact_range (b_D t).isEmbedding.continuous).isClosed
  let V_prep : Set M := V_room ∩ (S.toThickened.thickening ∪ B_D_all)ᶜ
  have hVprep_open : IsOpen V_prep :=
    hV_open.inter (S.toThickened.isCompact_thickening.isClosed.union hBD_cl).isOpen_compl
  have hDe_self : ∀ t (x y : ClosedD2), x ≠ y → (D_e t).disc.core x = (D_e t).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (D_e t).disc) (discCoreMap4D (D_e t).disc) x.1 y.1 ≠ 0 := by
    intro t x y hne hEq
    have hEq' : discCoreMap4D (D t).disc x.1 = discCoreMap4D (D t).disc y.1 := by
      change (D t).disc.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        (D t).disc.extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [(D t).disc.extMap_eq, (D t).disc.extMap_eq]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq').mpr (hD_self t x y hne)
  obtain ⟨C1_e, hC1e_V, _, hC1e_sfin, _, hC1e_mfin, hC1e_D, hC1e_Dfin,
      _, _, _, hC1e_nsD, hC1e_nmD, hC1e_nDs⟩ :=
    v2Asm_prep_caps_against_fixed orient C_e (fun _ => V_prep) (fun _ => hVprep_open)
      (fun i y hy => ⟨hCinit_V (eIdx i) hy, fun hbad => by
        rcases hbad with hS | hB
        · exact Set.disjoint_left.mp (hCinit_disj (eIdx i)) hy hS
        · rcases mem_iUnion.mp hB with ⟨t, ht⟩
          exact Set.disjoint_left.mp (hV_bD t) (hCinit_V (eIdx i) hy) ht⟩)
      (fun _ => disjoint_empty _)
      (fun _ j => disjoint_compl_left.mono inter_subset_right ((hbidx_sub_th (eIdx j)).trans subset_union_left))
      (fun i₁ i₂ hne => p1bStep3_torusBasis_pw_disjoint S (eIdx.injective.ne hne))
      D_e hDe_self
      (fun t i => (hD_disj_S t).mono subset_union_left (hbidx_sub_th (eIdx i)))
      (fun t i => (hD_disj_S t).mono subset_union_right (hbidx_sub_th (eIdx i)))
      (fun _ t => disjoint_compl_left.mono inter_subset_right
        ((subset_iUnion (fun t' : Fin m => Set.range (b_D t').map) t).trans subset_union_right))
  let C1 : ∀ a : Idx, SmoothCap4D (b_idx a) := fun a =>
    p1bStep3_cap_changeObstacle (C1_e (eIdx.symm a)) (by
      change (b_idx (eIdx (eIdx.symm a))).map = (b_idx a).map; rw [eIdx.apply_symm_apply])
      (by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        by_cases hp : (p.1 : Euc2) ∈ OpenD2
        · exact Set.disjoint_left.mp hV_K (hC1e_V (eIdx.symm a) ⟨p, hp, rfl⟩).1 hK
        · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
          have hq : (C1_e (eIdx.symm a)).disc.framing p = (b_idx a).map q := by
            have := (C1_e (eIdx.symm a)).disc.agrees_boundary q
            change (C1_e (eIdx.symm a)).disc.framing p = (b_idx (eIdx (eIdx.symm a))).map q at this
            rwa [eIdx.apply_symm_apply] at this
          exact Set.disjoint_left.mp (b_idx a).disjoint_obstacle ⟨q, hq.symm⟩ hK)
  have hC1_disj : ∀ a : Idx,
      Disjoint ((C1 a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening := fun a => by
    rw [Set.disjoint_left]; rintro y hy hS
    exact (hC1e_V (eIdx.symm a) hy).2 (Or.inl hS)
  have hC1_V : ∀ a : Idx,
      (C1 a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_room := fun a y hy =>
    (hC1e_V (eIdx.symm a) hy).1
  -- Step 2: Standardize collars of `C1` avoiding `Z_ext := ⋃ t, (D t.core ∪ b_D t)`.
  let Z_ext : Set M := ⋃ t : Fin m, (Set.range (D t).disc.core ∪ Set.range (b_D t).map)
  have hZext_cl : IsClosed Z_ext := isClosed_iUnion_of_finite fun t =>
    (isCompact_range (D t).disc.core.continuous).isClosed.union
      (isCompact_range (b_D t).isEmbedding.continuous).isClosed
  have hZext_bdy : ∀ a : Idx, Disjoint Z_ext (Set.range (b_idx a).map) := fun a =>
    disjoint_iUnion_left.mpr fun t => (hD_disj_S t).mono_right (hbidx_sub_th a)
  obtain ⟨C2, δ, Λ, hδΛ, hC2_in, hC2_col, hC2_V, hC2_disj, _, _,
      hC2_dp_iff, hC2_dp_lt, hC2_mut_lt, hC2_Z_lt⟩ :=
    p1bStep3_standardize_stage_caps S C1 hC1_disj V_room hV_open hV_K hV_S hC1_V Z_ext hZext_cl hZext_bdy
  have hC2_sfin : ∀ a : Idx,
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C2 a).disc.core p.1 = (C2 a).disc.core p.2}.Finite := fun a => by
    have hsub : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C2 a).disc.core p.1 = (C2 a).disc.core p.2} =
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C1_e (eIdx.symm a)).disc.core p.1 = (C1_e (eIdx.symm a)).disc.core p.2} := by
      ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun hne => hC2_dp_iff a x y hne
    rw [hsub]; exact hC1e_sfin (eIdx.symm a)
  have hC2_mfin : ∀ a b' : Idx, a ≠ b' →
      {p : ClosedD2 × ClosedD2 | (C2 a).disc.core p.1 = (C2 b').disc.core p.2}.Finite := fun a b' hab => by
    refine (hC1e_mfin (eIdx.symm a) (eIdx.symm b') (eIdx.symm.injective.ne hab)).subset ?_
    rintro ⟨x, y⟩ hEq
    have h := hC2_mut_lt a b' hab x y hEq
    change (C1 a).disc.core x = (C1 b').disc.core y
    rw [← h.2.2.1, ← h.2.2.2]; exact hEq
  have hC2_Dfin : ∀ a : Idx, ∀ t : Fin m,
      {p : ClosedD2 × ClosedD2 | (C2 a).disc.core p.1 = (D t).disc.core p.2}.Finite := fun a t => by
    refine (hC1e_Dfin (eIdx.symm a) t).subset ?_
    rintro ⟨x, y⟩ hEq
    have h := hC2_Z_lt a x (mem_iUnion.mpr ⟨t, Or.inl ⟨y, hEq.symm⟩⟩)
    change (C1 a).disc.core x = (D t).disc.core y
    rw [← h.2]; exact hEq
  have hC2_D_transv : ∀ a : Idx, ∀ t : Fin m, ∀ x y : ClosedD2,
      (C2 a).disc.core x = (D t).disc.core y →
      IsManifoldTransverseAt 4 (discCoreMap4D (C2 a).disc) (discCoreMap4D (D t).disc) x.1 y.1 := by
    intro a t x y hEq
    have hZ := hC2_Z_lt a x (mem_iUnion.mpr ⟨t, Or.inl ⟨y, hEq.symm⟩⟩)
    have htr1 := hC1e_D (eIdx.symm a) t x y
    have hev : discCoreMap4D (C2 a).disc =ᶠ[𝓝 x.1] discCoreMap4D (C1_e (eIdx.symm a)).disc := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hZ.1] with u hu
      have hu1 : ‖u‖ ≤ 1 := (le_of_lt hu).trans (by linarith [(hδΛ a).1])
      let ux : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1⟩
      change (C2 a).disc.extMap (handleToEuc4 (ux, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        (C1 a).disc.extMap (handleToEuc4 (ux, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [(C2 a).disc.extMap_eq, (C1 a).disc.extMap_eq]
      exact hC2_in a (ux, ⟨0, mem_closedBall_self zero_le_one⟩) hu.le
    intro hHit
    have hHit1 : discCoreMap4D (C1_e (eIdx.symm a)).disc x.1 = discCoreMap4D (D_e t).disc y.1 := by
      rw [← hev.self_of_nhds]; exact hHit
    have hch_ev : (chartAt Euc4 (discCoreMap4D (C2 a).disc x.1) ∘ discCoreMap4D (C2 a).disc) =ᶠ[𝓝 x.1]
        (chartAt Euc4 (discCoreMap4D (C1_e (eIdx.symm a)).disc x.1) ∘ discCoreMap4D (C1_e (eIdx.symm a)).disc) := by
      rw [hev.self_of_nhds]; exact hev.fun_comp _
    have h1 := htr1 hHit1
    rw [← hev.self_of_nhds] at h1
    change LinearMap.range (fderiv ℝ (chartAt Euc4 _ ∘ discCoreMap4D (C2 a).disc) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 _ ∘ discCoreMap4D (D t).disc) y.1).toLinearMap = ⊤
    rwa [hch_ev.fderiv_eq, ← hev.self_of_nhds]
  have hC2_nsD : ∀ a : Idx, ∀ t : Fin m, ∀ x y z : ClosedD2, x ≠ y →
      (C2 a).disc.core x = (C2 a).disc.core y → (C2 a).disc.core x ≠ (D t).disc.core z := by
    intro a t x y z hne hdp hhit
    have h1 := (hC2_dp_iff a x y hne).mp hdp
    have h2 := hC2_Z_lt a x (mem_iUnion.mpr ⟨t, Or.inl ⟨z, hhit.symm⟩⟩)
    exact hC1e_nsD (eIdx.symm a) t x y z hne h1 (h2.2.symm.trans hhit)
  have hC2_nmD : ∀ a b' : Idx, a ≠ b' → ∀ t : Fin m, ∀ x y z : ClosedD2,
      (C2 a).disc.core x = (C2 b').disc.core y → (C2 a).disc.core x ≠ (D t).disc.core z := by
    intro a b' hab t x y z hmut hhit
    have hm := hC2_mut_lt a b' hab x y hmut
    exact hC1e_nmD (eIdx.symm a) (eIdx.symm b') (eIdx.symm.injective.ne hab) t x y z
      (hm.2.2.1.symm.trans (hmut.trans hm.2.2.2)) (hm.2.2.1.symm.trans hhit)
  have hC2_nDs : ∀ a : Idx, ∀ t : Fin m, ∀ x y z : ClosedD2, y ≠ z →
      (D t).disc.core y = (D t).disc.core z → (C2 a).disc.core x ≠ (D t).disc.core y := by
    intro a t x y z hne hdp hhit
    have h2 := hC2_Z_lt a x (mem_iUnion.mpr ⟨t, Or.inl ⟨y, hhit.symm⟩⟩)
    exact hC1e_nDs (eIdx.symm a) t x y z hne hdp (h2.2.symm.trans hhit)
  -- Step 3: Enumerate hits, choose balls `r₀`, build arcs `γ₁`, `γ_full`.
  let H_set (t : Fin m) : Set (ClosedD2 × (Idx × ClosedD2)) :=
    {h | (D t).disc.core h.1 = (C2 h.2.1).disc.core h.2.2}
  have hH_fin : ∀ t : Fin m, (H_set t).Finite := fun t => by
    have heq : H_set t = ⋃ a : Idx,
        (fun p : ClosedD2 × ClosedD2 => (p.2, (a, p.1))) ''
          {p : ClosedD2 × ClosedD2 | (C2 a).disc.core p.1 = (D t).disc.core p.2} := by
      ext ⟨uD, a, uC⟩; constructor
      · intro h; exact mem_iUnion.mpr ⟨a, (uC, uD), h.symm, rfl⟩
      · intro h; rcases mem_iUnion.mp h with ⟨a', ⟨uC', uD'⟩, hEq, hP⟩
        rcases Prod.mk.inj hP with ⟨rfl, hP2⟩
        rcases Prod.mk.inj hP2 with ⟨rfl, rfl⟩
        exact hEq.symm
    rw [heq]; exact Set.finite_iUnion fun a => (hC2_Dfin a t).image _
  let m_hits (t : Fin m) : ℕ := (hH_fin t).toFinset.card
  let hit_e (t : Fin m) : Fin (m_hits t) ≃ {h // h ∈ (hH_fin t).toFinset} :=
    (hH_fin t).toFinset.equivFin.symm
  let uD_h (t : Fin m) (i : Fin (m_hits t)) : ClosedD2 := (hit_e t i).1.1
  let a_h (t : Fin m) (i : Fin (m_hits t)) : Idx := (hit_e t i).1.2.1
  let uC_h (t : Fin m) (i : Fin (m_hits t)) : ClosedD2 := (hit_e t i).1.2.2
  have hhit_eq : ∀ t i, (D t).disc.core (uD_h t i) = (C2 (a_h t i)).disc.core (uC_h t i) := fun t i =>
    ((hH_fin t).mem_toFinset).mp (hit_e t i).2
  have hhit_complete : ∀ t (x : ClosedD2) (b' : Idx) (z : ClosedD2),
      (D t).disc.core x = (C2 b').disc.core z → ∃ i : Fin (m_hits t), uD_h t i = x := fun t x b' z hEq => by
    have hmem : (x, (b', z)) ∈ (hH_fin t).toFinset := ((hH_fin t).mem_toFinset).mpr hEq
    refine ⟨(hit_e t).symm ⟨(x, (b', z)), hmem⟩, ?_⟩
    dsimp only [uD_h]; rw [(hit_e t).apply_symm_apply]
  have hhit_uC_lt : ∀ t i, ‖(uC_h t i : Euc2)‖ < 1 - δ (a_h t i) := fun t i =>
    (hC2_Z_lt (a_h t i) (uC_h t i) (mem_iUnion.mpr ⟨t, Or.inl ⟨uD_h t i, hhit_eq t i⟩⟩)).1
  have hhit_uD_lt : ∀ t i, ‖(uD_h t i : Euc2)‖ < 1 := fun t i => by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp (uD_h t i).2) fun h1 => ?_
    let q : attachingRegion :=
      ⟨(uD_h t i, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hmem_bD : (D t).disc.core (uD_h t i) ∈ Set.range (b_D t).map :=
      ⟨q, ((D t).disc.agrees_boundary q).symm⟩
    have hmem_V : (C2 (a_h t i)).disc.core (uC_h t i) ∈ V_room :=
      hC2_V (a_h t i) ⟨(uC_h t i, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (lt_of_lt_of_le (hhit_uC_lt t i) (by linarith [(hδΛ (a_h t i)).1])), rfl⟩
    exact Set.disjoint_left.mp (hV_bD t) hmem_V (hhit_eq t i ▸ hmem_bD)
  have hhit_uD_inj : ∀ t, Function.Injective (uD_h t) := fun t i₁ i₂ hEq => by
    by_contra hne
    have h1 := hhit_eq t i₁
    have h2 := hhit_eq t i₂
    rw [hEq] at h1
    have hCeq : (C2 (a_h t i₁)).disc.core (uC_h t i₁) = (C2 (a_h t i₂)).disc.core (uC_h t i₂) :=
      h1.symm.trans h2
    by_cases ha : a_h t i₁ = a_h t i₂
    · by_cases hu : uC_h t i₁ = uC_h t i₂
      · exact hne ((hit_e t).injective (Subtype.ext (Prod.ext hEq (Prod.ext ha hu))))
      · exact hC2_nsD (a_h t i₁) t (uC_h t i₁) (uC_h t i₂) (uD_h t i₂) hu (ha ▸ hCeq) h1.symm
    · exact hC2_nmD (a_h t i₁) (a_h t i₂) ha t (uC_h t i₁) (uC_h t i₂) (uD_h t i₂) hCeq h1.symm
  have hD_sfin : ∀ t : Fin m,
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D t).disc.core p.1 = (D t).disc.core p.2}.Finite := fun t =>
    (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant
      (D_e t).disc (D_e t).bij_fderiv (p1bStep3_cap_dp_open (D_e t)) (hDe_self t)).1
  have hr₀_ex : ∀ t : Fin m, ∃ r₀ : Fin (m_hits t) → ℝ,
      (∀ i, 0 < r₀ i) ∧
      (∀ i, ‖(uD_h t i : Euc2)‖ + 2 * r₀ i < 1) ∧
      (Pairwise fun i j => 2 * r₀ i + 2 * r₀ j < ‖(uD_h t i : Euc2) - (uD_h t j : Euc2)‖) ∧
      (∀ i (u : ClosedD2), ‖(u : Euc2) - (uD_h t i : Euc2)‖ ≤ 2 * r₀ i → (D t).disc.core u ∈ V_room) ∧
      (∀ i (u : ClosedD2), ‖(u : Euc2) - (uD_h t i : Euc2)‖ ≤ 2 * r₀ i →
        ∀ v : ClosedD2, u ≠ v → (D t).disc.core u ≠ (D t).disc.core v) := fun t => by
    let S_dp : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D t).disc.core p.1 = (D t).disc.core p.2}
    have hSdp_fin : S_dp.Finite := (hD_sfin t).image _
    have hper : ∀ i : Fin (m_hits t), ∃ ρ > 0,
        ‖(uD_h t i : Euc2)‖ + 2 * ρ < 1 ∧
        (∀ j, j ≠ i → 4 * ρ < ‖(uD_h t i : Euc2) - (uD_h t j : Euc2)‖) ∧
        (∀ u : ClosedD2, ‖(u : Euc2) - (uD_h t i : Euc2)‖ ≤ 2 * ρ → (D t).disc.core u ∈ V_room) ∧
        (∀ u : ClosedD2, ‖(u : Euc2) - (uD_h t i : Euc2)‖ ≤ 2 * ρ →
          ∀ v : ClosedD2, u ≠ v → (D t).disc.core u ≠ (D t).disc.core v) := fun i => by
      have hu_V : (D t).disc.core (uD_h t i) ∈ V_room := by
        rw [hhit_eq t i]
        exact hC2_V (a_h t i) ⟨(uC_h t i, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (lt_of_lt_of_le (hhit_uC_lt t i) (by linarith [(hδΛ (a_h t i)).1])), rfl⟩
      obtain ⟨rV, hrV0, hrV_sub⟩ := Metric.isOpen_iff.mp
        (hV_open.preimage (D t).disc.core.continuous) (uD_h t i) hu_V
      have hu_not_dp : (uD_h t i : Euc2) ∉ S_dp := by
        rintro ⟨⟨x, y⟩, ⟨hne, hdp⟩, hxEq⟩
        have hxu : x = uD_h t i := Subtype.ext hxEq; subst hxu
        exact hC2_nDs (a_h t i) t (uC_h t i) (uD_h t i) y hne hdp (hhit_eq t i).symm
      obtain ⟨r_dp, hrdp0, hrdp_sub⟩ := Metric.isOpen_iff.mp
        hSdp_fin.isClosed.isOpen_compl (uD_h t i : Euc2) hu_not_dp
      let sep_j (j : {j : Fin (m_hits t) // j ≠ i}) : ℝ := ‖(uD_h t i : Euc2) - (uD_h t j.1 : Euc2)‖ / 5
      have hsep_pos : ∀ j, 0 < sep_j j := fun ⟨j, hj⟩ => by
        dsimp only [sep_j]
        have hne : (uD_h t i : Euc2) ≠ (uD_h t j : Euc2) := fun h => hj (hhit_uD_inj t (Subtype.ext h)).symm
        exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
      obtain ⟨ρ, hρ0, hρ_le_base, hρ_le_j⟩ :=
        p1bStep3_exists_pos_le_all sep_j hsep_pos
          (base := min ((1 - ‖(uD_h t i : Euc2)‖) / 4) (min (rV / 4) (r_dp / 4)))
          (lt_min (by linarith [hhit_uD_lt t i]) (lt_min (by positivity) (by positivity)))
      have hρ1 : ρ ≤ (1 - ‖(uD_h t i : Euc2)‖) / 4 := hρ_le_base.trans (min_le_left _ _)
      have hρV : ρ ≤ rV / 4 := hρ_le_base.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hρdp : ρ ≤ r_dp / 4 := hρ_le_base.trans ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨ρ, hρ0, by linarith [hhit_uD_lt t i], fun j hj => ?_, fun u hu => ?_, fun u hu v huv hEq => ?_⟩
      · have hj' := hρ_le_j ⟨j, hj⟩; dsimp only [sep_j] at hj'
        have hpos : 0 < ‖(uD_h t i : Euc2) - (uD_h t j : Euc2)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hj (hhit_uD_inj t (Subtype.ext h)).symm)
        linarith
      · exact hrV_sub (by change dist u (uD_h t i) < rV; rw [Subtype.dist_eq, dist_eq_norm]; linarith)
      · exact hrdp_sub (mem_ball_iff_norm.mpr (by linarith)) ⟨(u, v), ⟨huv, hEq⟩, rfl⟩
    choose r₀_raw hr0_pos hr0_in hr0_sep hr0_V hr0_nodp using hper
    obtain ⟨r_min, hrmin0, _, hrmin_le⟩ := p1bStep3_exists_pos_le_all r₀_raw hr0_pos (base := 1) zero_lt_one
    refine ⟨fun _ => r_min, fun _ => hrmin0,
      fun i => by linarith [hrmin_le i, hr0_in i],
      fun i j hij => by have := hr0_sep i j hij.symm; linarith [hrmin_le i, hrmin_le j],
      fun i u hu => hr0_V i u (by linarith [hrmin_le i]),
      fun i u hu => hr0_nodp i u (by linarith [hrmin_le i])⟩
  choose r₀ hr0_pos hr0_in hr0_sep hr0_V hr0_nodp using hr₀_ex
  let r₁ (a : Idx) : ℝ := 1 - (5 / 8 : ℝ) * δ a
  have hr1_bounds : ∀ a : Idx, 0 < r₁ a ∧ 1 - δ a < r₁ a ∧ r₁ a < 1 - δ a / 4 ∧ r₁ a < 1 := fun a => by
    rcases hδΛ a with ⟨h1, h2, _, _⟩
    dsimp only [r₁]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let F_bad (t : Fin m) (i : Fin (m_hits t)) : Set Euc2 :=
    let a := a_h t i
    ((fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C2 a).disc.core p.1 = (C2 a).disc.core p.2}) ∪
    (⋃ b' : {b' : Idx // b' ≠ a}, (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
      {p : ClosedD2 × ClosedD2 | (C2 a).disc.core p.1 = (C2 b'.1).disc.core p.2}) ∪
    ((fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ uC_h t i ∧ (C2 a).disc.core p.1 = (D t).disc.core p.2})
  have hFbad_fin : ∀ t i, (F_bad t i).Finite := fun t i =>
    (((hC2_sfin (a_h t i)).image _).union
      (Set.finite_iUnion fun ⟨b', hb'⟩ => (hC2_mfin (a_h t i) b' hb'.symm).image _)).union
      (((hC2_Dfin (a_h t i) t).subset (fun _ hp => (by exact hp.2))).image _)
  have hγ1_ex : ∀ t i, ∃ γ₁ : ℝ → Euc2,
      ContDiff ℝ ∞ γ₁ ∧ γ₁ 0 = (uC_h t i : Euc2) ∧ γ₁ 1 = r₁ (a_h t i) • torusAntiE0 ∧
      Function.Injective γ₁ ∧ (∀ τ : ℝ, deriv γ₁ τ ≠ 0) ∧
      (∀ τ ∈ Set.Ico (0 : ℝ) 1, ‖γ₁ τ‖ < r₁ (a_h t i)) ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖γ₁ τ‖ ≤ r₁ (a_h t i)) ∧
      Disjoint (γ₁ '' Set.Icc (0 : ℝ) 1) (F_bad t i) := fun t i => by
    let a := a_h t i
    have huC_not : (uC_h t i : Euc2) ∉ F_bad t i := by
      rintro ((⟨⟨x, y⟩, ⟨hne, hdp⟩, hx⟩ | hm) | ⟨⟨x, y⟩, ⟨hne, _⟩, hx⟩)
      · have hxu : x = uC_h t i := Subtype.ext hx; subst hxu
        exact hC2_nsD a t (uC_h t i) y (uD_h t i) hne hdp (hhit_eq t i).symm
      · rcases mem_iUnion.mp hm with ⟨⟨b', hb'⟩, ⟨x, y⟩, hmut, hx⟩
        have hxu : x = uC_h t i := Subtype.ext hx; subst hxu
        exact hC2_nmD a b' hb'.symm t (uC_h t i) y (uD_h t i) hmut (hhit_eq t i).symm
      · exact hne (Subtype.ext hx)
    have hend_not : r₁ a • torusAntiE0 ∉ F_bad t i := by
      have hnorm : ‖r₁ a • torusAntiE0‖ = r₁ a := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr1_bounds a).1, v2Asm_norm_torusAntiE0, mul_one]
      rintro ((⟨⟨x, y⟩, ⟨hne, hdp⟩, hx⟩ | hm) | ⟨⟨x, y⟩, ⟨_, hhit⟩, hx⟩)
      · have hlt := (hC2_dp_lt a x y hne ((hC2_dp_iff a x y hne).mp hdp)).1
        change (x : Euc2) = r₁ a • torusAntiE0 at hx
        rw [hx, hnorm] at hlt; linarith [(hr1_bounds a).2.1]
      · rcases mem_iUnion.mp hm with ⟨⟨b', hb'⟩, ⟨x, y⟩, hmut, hx⟩
        have hlt := (hC2_mut_lt a b' hb'.symm x y hmut).1
        change (x : Euc2) = r₁ a • torusAntiE0 at hx
        rw [hx, hnorm] at hlt; linarith [(hr1_bounds a).2.1]
      · have hlt := (hC2_Z_lt a x (mem_iUnion.mpr ⟨t, Or.inl ⟨y, hhit.symm⟩⟩)).1
        change (x : Euc2) = r₁ a • torusAntiE0 at hx
        rw [hx, hnorm] at hlt; linarith [(hr1_bounds a).2.1]
    exact v2Asm_scaled_quad_arc (hr1_bounds a).1
      (lt_trans (hhit_uC_lt t i) (hr1_bounds a).2.1) (hFbad_fin t i) huC_not hend_not
  choose γ₁ hγ1_cd hγ1_0 hγ1_1 hγ1_inj hγ1_imm _ hγ1_le hγ1_disj using hγ1_ex
  let γ_full (t : Fin m) (i : Fin (m_hits t)) : ℝ → Euc2 :=
    v2AsmConcatArc (γ₁ t i) (v2AsmRadialRay (r₁ (a_h t i)) 1)
  have hγfull_props : ∀ t i,
      ContDiff ℝ ∞ (γ_full t i) ∧
      (∀ τ ∈ Set.Ico (0 : ℝ) 1, ‖γ_full t i τ‖ < 1) ∧
      γ_full t i 1 = torusAntiE0 ∧ ‖γ_full t i 1‖ = 1 ∧
      γ_full t i '' Set.Icc (0 : ℝ) 1 =
        (γ₁ t i '' Set.Icc (0 : ℝ) 1) ∪ (v2AsmRadialRay (r₁ (a_h t i)) 1 '' Set.Icc (0 : ℝ) 1) := fun t i => by
    have hray := v2AsmRadialRay_props (hr1_bounds (a_h t i)).1 (hr1_bounds (a_h t i)).2.2.2
    have h1 := v2AsmConcatArc_props (hγ1_cd t i) hray.1 ((hγ1_1 t i).trans hray.2.1.symm)
      (fun τ hτ => lt_of_le_of_lt (hγ1_le t i τ hτ) (hr1_bounds (a_h t i)).2.2.2)
      (fun τ hτ => by
        have h := hray.2.2.2.2.2 τ ⟨hτ.1, hτ.2.le⟩
        rw [h.1]; nlinarith [hτ.2, (hr1_bounds (a_h t i)).2.2.2])
      (by rw [hray.2.2.1, one_smul, v2Asm_norm_torusAntiE0])
    refine ⟨h1.1, h1.2.1, ?_, h1.2.2.2.1, h1.2.2.2.2⟩
    change v2AsmConcatArc (γ₁ t i) (v2AsmRadialRay (r₁ (a_h t i)) 1) 1 = torusAntiE0
    rw [h1.2.2.1, hray.2.2.1, one_smul]
  have hγfull_sub_D2 : ∀ t i τ, τ ∈ Set.Icc (0 : ℝ) 1 → γ_full t i τ ∈ ClosedD2 := fun t i τ hτ => by
    rw [mem_closedBall_zero_iff]
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · exact (hγfull_props t i).2.2.2.1.le
    · exact ((hγfull_props t i).2.1 τ ⟨hτ.1, hlt⟩).le
  have hγfull_no_self : ∀ t i, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ ClosedD2, γ_full t i τ ≠ y →
      (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (γ_full t i τ, 0)) ≠
        (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (y, 0)) := by
    intro t i τ hτ y hy hne hEq
    let x : ClosedD2 := ⟨γ_full t i τ, hγfull_sub_D2 t i τ hτ⟩
    let yc : ClosedD2 := ⟨y, hy⟩
    have hxy : x ≠ yc := fun h => hne (congrArg Subtype.val h)
    have hcoreEq : (C2 (a_h t i)).disc.core x = (C2 (a_h t i)).disc.core yc := by
      have hx_e := (C2 (a_h t i)).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hy_e := (C2 (a_h t i)).disc.extMap_eq (yc, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact hx_e.symm.trans (hEq.trans hy_e)
    have hx_mem : x.1 ∈ γ_full t i '' Set.Icc (0 : ℝ) 1 := ⟨τ, hτ, rfl⟩
    rw [(hγfull_props t i).2.2.2.2] at hx_mem
    rcases hx_mem with hx1 | ⟨s, hs, hxs⟩
    · exact Set.disjoint_left.mp (hγ1_disj t i) hx1 (Or.inl (Or.inl ⟨(x, yc), ⟨hxy, hcoreEq⟩, rfl⟩))
    · have hray := (v2AsmRadialRay_props (hr1_bounds (a_h t i)).1 (hr1_bounds (a_h t i)).2.2.2).2.2.2.2.2 s hs
      have hlt := (hC2_dp_lt (a_h t i) x yc hxy ((hC2_dp_iff (a_h t i) x yc hxy).mp hcoreEq)).1
      rw [← hxs] at hlt; linarith [hray.2.1, (hr1_bounds (a_h t i)).2.1]
  have hγfull_no_other_core : ∀ t i (b' : Idx), b' ≠ a_h t i →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ ClosedD2,
        (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (γ_full t i τ, 0)) ≠
          (C2 b').disc.extMap (euc2ProdToEuc4 (y, 0)) := by
    intro t i b' hb' τ hτ y hy hEq
    let x : ClosedD2 := ⟨γ_full t i τ, hγfull_sub_D2 t i τ hτ⟩
    let yc : ClosedD2 := ⟨y, hy⟩
    have hcoreEq : (C2 (a_h t i)).disc.core x = (C2 b').disc.core yc := by
      have hx_e := (C2 (a_h t i)).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hy_e := (C2 b').disc.extMap_eq (yc, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact hx_e.symm.trans (hEq.trans hy_e)
    have hx_mem : x.1 ∈ γ_full t i '' Set.Icc (0 : ℝ) 1 := ⟨τ, hτ, rfl⟩
    rw [(hγfull_props t i).2.2.2.2] at hx_mem
    rcases hx_mem with hx1 | ⟨s, hs, hxs⟩
    · exact Set.disjoint_left.mp (hγ1_disj t i) hx1
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b', hb'⟩, (x, yc), hcoreEq, rfl⟩)))
    · have hray := (v2AsmRadialRay_props (hr1_bounds (a_h t i)).1 (hr1_bounds (a_h t i)).2.2.2).2.2.2.2.2 s hs
      have hlt := (hC2_mut_lt (a_h t i) b' hb'.symm x yc hcoreEq).1
      rw [← hxs] at hlt; linarith [hray.2.1, (hr1_bounds (a_h t i)).2.1]
  have hγfull_no_Dout : ∀ t i, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ v : ClosedD2,
      r₀ t i / 4 ≤ ‖(v : Euc2) - (uD_h t i : Euc2)‖ →
      (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (γ_full t i τ, 0)) ≠ (D t).disc.core v := by
    intro t i τ hτ v hv hEq
    let x : ClosedD2 := ⟨γ_full t i τ, hγfull_sub_D2 t i τ hτ⟩
    have hcoreEq : (C2 (a_h t i)).disc.core x = (D t).disc.core v :=
      ((C2 (a_h t i)).disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hEq
    by_cases hxu : x = uC_h t i
    · have hdv : (D t).disc.core v = (D t).disc.core (uD_h t i) := by rw [hhit_eq t i, ← hxu, hcoreEq]
      have hvne : v ≠ uD_h t i := fun h => by subst h; rw [sub_self, norm_zero] at hv; linarith [hr0_pos t i]
      exact hr0_nodp t i (uD_h t i) (by rw [sub_self, norm_zero]; linarith [hr0_pos t i]) v hvne.symm hdv.symm
    · have hx_mem : x.1 ∈ γ_full t i '' Set.Icc (0 : ℝ) 1 := ⟨τ, hτ, rfl⟩
      rw [(hγfull_props t i).2.2.2.2] at hx_mem
      rcases hx_mem with hx1 | ⟨s, hs, hxs⟩
      · exact Set.disjoint_left.mp (hγ1_disj t i) hx1 (Or.inr ⟨(x, v), ⟨hxu, hcoreEq⟩, rfl⟩)
      · have hray := (v2AsmRadialRay_props (hr1_bounds (a_h t i)).1 (hr1_bounds (a_h t i)).2.2.2).2.2.2.2.2 s hs
        have hlt := (hC2_Z_lt (a_h t i) x (mem_iUnion.mpr ⟨t, Or.inl ⟨v, hcoreEq.symm⟩⟩)).1
        rw [← hxs] at hlt; linarith [hray.2.1, (hr1_bounds (a_h t i)).2.1]
  -- Step 4: Per-hit flat-fiber straightening `Ψ_str t i`.
  have hstr_ex : ∀ t i,
      ∃ (δ_u δ_w δ_w' r_flat' : ℝ) (W_loc : Set Euc4) (inv_loc : M → Euc4) (Ψ_str : SmoothDiffeo4D M),
        0 < δ_u ∧ 0 < δ_w ∧ 0 < δ_w' ∧ δ_w' ≤ δ_w ∧ 0 < r_flat' ∧ r_flat' ≤ r₀ t i / 4 ∧
        (∀ z ∈ W_loc, inv_loc ((C2 (a_h t i)).disc.extMap z) = z) ∧
        (∀ u w : Euc2, ‖u - (uC_h t i : Euc2)‖ ≤ δ_u → ‖w‖ ≤ δ_w →
          euc2ProdToEuc4 (u, w) ∈ W_loc ∧ ‖u‖ < 1 - δ (a_h t i) ∧
          (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (u, w)) ∈ V_room) ∧
        (∀ y : M, y ∉ (C2 (a_h t i)).disc.extMap ''
            (euc2ProdToEuc4 '' (Metric.closedBall (uC_h t i : Euc2) δ_u ×ˢ Metric.closedBall (0 : Euc2) δ_w)) →
          Ψ_str y = y) ∧
        Disjoint ((C2 (a_h t i)).disc.extMap ''
            (euc2ProdToEuc4 '' (Metric.closedBall (uC_h t i : Euc2) δ_u ×ˢ Metric.closedBall (0 : Euc2) δ_w)))
          ((D t).disc.core '' {x : ClosedD2 | r₀ t i / 4 ≤ ‖(x : Euc2) - (uD_h t i : Euc2)‖}) ∧
        (∀ y : M, y ∉ V_room → Ψ_str y = y) ∧
        (∀ y ∈ S.toThickened.thickening, Ψ_str y = y) ∧
        (∀ b' : Idx, ∀ z : ClosedD2, Ψ_str ((C2 b').disc.core z) = (C2 b').disc.core z) ∧
        Disjoint ((C2 (a_h t i)).disc.extMap ''
            (euc2ProdToEuc4 '' ({(uC_h t i : Euc2)} ×ˢ Metric.closedBall (0 : Euc2) (δ_w' / 2))))
          (S.toThickened.thickening ∪
            (⋃ b' : {b' : Idx // b' ≠ a_h t i}, (Set.range (C2 b'.1).disc.core ∪ Set.range (b_idx b'.1).map)) ∪
            Set.range (b_idx (a_h t i)).map ∪
            ((C2 (a_h t i)).disc.core '' {x : ClosedD2 | δ_u ≤ ‖(x : Euc2) - (uC_h t i : Euc2)‖})) ∧
        (∀ z : ClosedD2, ‖(z : Euc2) - (uD_h t i : Euc2)‖ ≤ r_flat' →
          ∃ w : Euc2, ‖w‖ < δ_w' / 2 ∧
            Ψ_str ((D t).disc.core z) = (C2 (a_h t i)).disc.extMap (euc2ProdToEuc4 (uC_h t i, w))) := by
    intro t i
    let a := a_h t i; let uC := uC_h t i; let uD := uD_h t i
    have hgap : 0 < (1 - δ a - ‖(uC : Euc2)‖) / 2 := by linarith [hhit_uC_lt t i]
    obtain ⟨W_loc, inv_loc, hWl_open, hFWl_open, huC_Wl, hWl_ball, hF_cd, hinv_cd, hleft, hright⟩ :=
      p1bStep3_cap_local_open_emb (C2 a) uC hgap
    obtain ⟨r_loc, hrloc0, hrloc_sub⟩ := Metric.isOpen_iff.mp hWl_open _ huC_Wl
    let K_Cout0 : Set M := (C2 a).disc.core '' {x : ClosedD2 | r_loc / 2 ≤ ‖(x : Euc2) - uC.1‖}
    have hKC0_cl : IsClosed K_Cout0 :=
      ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
        (C2 a).disc.core.continuous).isClosed
    let K_Dout : Set M := (D t).disc.core '' {x : ClosedD2 | r₀ t i / 4 ≤ ‖(x : Euc2) - uD.1‖}
    have hKDout_cl : IsClosed K_Dout :=
      ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
        (D t).disc.core.continuous).isClosed
    let Z_other : Set M :=
      ⋃ b' : {b' : Idx // b' ≠ a}, (Set.range (C2 b'.1).disc.core ∪ Set.range (b_idx b'.1).map)
    have hZoth_cl : IsClosed Z_other := isClosed_iUnion_of_finite fun b' =>
      (isCompact_range (C2 b'.1).disc.core.continuous).isClosed.union
        (isCompact_range (b_idx b'.1).isEmbedding.continuous).isClosed
    let Z_supp : Set M := S.toThickened.thickening ∪ Z_other ∪ Set.range (b_idx a).map ∪ K_Cout0 ∪ K_Dout
    have hZsupp_cl : IsClosed Z_supp :=
      (((S.toThickened.isCompact_thickening.isClosed.union hZoth_cl).union
        (isCompact_range (b_idx a).isEmbedding.continuous).isClosed).union hKC0_cl).union hKDout_cl
    let O_supp : Set M := V_room ∩ Z_suppᶜ
    have hOsupp_open : IsOpen O_supp := hV_open.inter hZsupp_cl.isOpen_compl
    have huC_core_eq : (C2 a).disc.extMap (euc2ProdToEuc4 (uC.1, 0)) = (C2 a).disc.core uC :=
      (C2 a).disc.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)
    have huC_Osupp : (C2 a).disc.extMap (euc2ProdToEuc4 (uC.1, 0)) ∈ O_supp := by
      rw [huC_core_eq]
      have huC_open : (uC : Euc2) ∈ OpenD2 :=
        mem_ball_zero_iff.mpr (lt_of_lt_of_le (hhit_uC_lt t i) (by linarith [(hδΛ a).1]))
      refine ⟨hC2_V a ⟨(uC, ⟨0, mem_closedBall_self zero_le_one⟩), huC_open, rfl⟩, ?_⟩
      rintro ((((hS | hoth) | hba) | ⟨x, hx, hxEq⟩) | ⟨x, hx, hxEq⟩)
      · exact Set.disjoint_left.mp (hC2_disj a)
          ⟨(uC, ⟨0, mem_closedBall_self zero_le_one⟩), huC_open, rfl⟩ hS
      · rcases mem_iUnion.mp hoth with ⟨⟨b', hb'⟩, ⟨y, hy⟩ | hyb⟩
        · exact hC2_nmD a b' hb'.symm t uC y uD hy.symm (hhit_eq t i).symm
        · exact Set.disjoint_left.mp (hC2_disj a)
            ⟨(uC, ⟨0, mem_closedBall_self zero_le_one⟩), huC_open, rfl⟩ (hbidx_sub_th b' hyb)
      · exact Set.disjoint_left.mp (C2 a).open_disj_bdy
          ⟨(uC, ⟨0, mem_closedBall_self zero_le_one⟩), huC_open, rfl⟩ hba
      · have hne : x ≠ uC := fun h => by
          subst h; change r_loc / 2 ≤ ‖(uC : Euc2) - uC.1‖ at hx; rw [sub_self, norm_zero] at hx; linarith
        exact hC2_nsD a t x uC uD hne hxEq (hxEq.trans (hhit_eq t i).symm)
      · have hne : x ≠ uD := fun h => by
          subst h; change r₀ t i / 4 ≤ ‖(uD : Euc2) - uD.1‖ at hx; rw [sub_self, norm_zero] at hx; linarith [hr0_pos t i]
        exact hr0_nodp t i uD (by rw [sub_self, norm_zero]; linarith [hr0_pos t i]) x hne.symm
          ((hhit_eq t i).trans hxEq.symm)
    have hα_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (D t).disc) :=
      (D t).disc.contMDiff_extMap.comp
        ((euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const) :
          ContDiff ℝ ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)))).contMDiff
    have hα_eq : discCoreMap4D (D t).disc uD.1 = (C2 a).disc.extMap (euc2ProdToEuc4 (uC.1, 0)) := by
      rw [huC_core_eq, ← hhit_eq t i]
      exact (D t).disc.extMap_eq (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨δ_u, δ_w, r_flat, Ψ_str, hδu0, hδw0, hrflat0, hbox, hΨ_out_box, hΨ_out_O, hΨ_core, hΨ_flat⟩ :=
      p1bStep3_transverse_flatFiber_straighten hWl_open hFWl_open hF_cd hinv_cd hleft hright huC_Wl
        hα_cd hα_eq (hC2_D_transv a t uC uD (hhit_eq t i).symm) hOsupp_open huC_Osupp
    let K_Cout : Set M := (C2 a).disc.core '' {x : ClosedD2 | δ_u ≤ ‖(x : Euc2) - uC.1‖}
    have hKC_cl : IsClosed K_Cout :=
      ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
        (C2 a).disc.core.continuous).isClosed
    have huC_not_KC : (C2 a).disc.extMap (euc2ProdToEuc4 (uC.1, 0)) ∈ K_Coutᶜ := by
      rw [huC_core_eq]; rintro ⟨x, hx, hxEq⟩
      have hne : x ≠ uC := fun h => by
        subst h; change δ_u ≤ ‖(uC : Euc2) - uC.1‖ at hx; rw [sub_self, norm_zero] at hx; linarith
      exact hC2_nsD a t x uC uD hne hxEq (hxEq.trans (hhit_eq t i).symm)
    have hfw_cont : Continuous (fun w : Euc2 => (C2 a).disc.extMap (euc2ProdToEuc4 (uC.1, w))) :=
      (C2 a).disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨η_w, hηw0, hηw_sub⟩ := Metric.isOpen_iff.mp (hKC_cl.isOpen_compl.preimage hfw_cont) 0 huC_not_KC
    let δ_w' : ℝ := min δ_w η_w
    have hδw'0 : 0 < δ_w' := lt_min hδw0 hηw0
    have hδw'_le : δ_w' ≤ δ_w := min_le_left _ _
    have hg_cont : ContinuousAt (fun z : Euc2 =>
        ‖(euc4ToEuc2Prod (inv_loc (Ψ_str (discCoreMap4D (D t).disc z)))).2‖) uD.1 := by
      have h1 : ContinuousAt (fun z : Euc2 => Ψ_str (discCoreMap4D (D t).disc z)) uD.1 :=
        Ψ_str.toHomeomorph.continuous.continuousAt.comp hα_cd.continuous.continuousAt
      have hval : Ψ_str (discCoreMap4D (D t).disc uD.1) = (C2 a).disc.extMap (euc2ProdToEuc4 (uC.1, 0)) := by
        rw [hα_eq, hΨ_core uC.1 huC_Wl]
      have h2 : ContinuousAt inv_loc (Ψ_str (discCoreMap4D (D t).disc uD.1)) :=
        hinv_cd.continuousOn.continuousAt (hFWl_open.mem_nhds ⟨_, huC_Wl, hval.symm⟩)
      have h21 : ContinuousAt (fun z : Euc2 => inv_loc (Ψ_str (discCoreMap4D (D t).disc z))) uD.1 :=
        ContinuousAt.comp (g := inv_loc) (f := fun z => Ψ_str (discCoreMap4D (D t).disc z)) h2 h1
      exact continuous_norm.continuousAt.comp (euc4SndCLM.continuous.continuousAt.comp h21)
    have hg_0 : ‖(euc4ToEuc2Prod (inv_loc (Ψ_str (discCoreMap4D (D t).disc uD.1)))).2‖ ∈ Set.Iio (δ_w' / 2) := by
      change ‖(euc4ToEuc2Prod (inv_loc (Ψ_str (discCoreMap4D (D t).disc uD.1)))).2‖ < δ_w' / 2
      have hval : Ψ_str (discCoreMap4D (D t).disc uD.1) = (C2 a).disc.extMap (euc2ProdToEuc4 (uC.1, 0)) := by
        rw [hα_eq, hΨ_core uC.1 huC_Wl]
      rw [hval, hleft _ huC_Wl, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; positivity
    obtain ⟨r_w, hrw0, hrw_sub⟩ := Metric.isOpen_iff.mp isOpen_Iio _ hg_0
    obtain ⟨r_f, hrf0, hrf_sub⟩ := Metric.continuousAt_iff.mp hg_cont r_w hrw0
    let r_flat' : ℝ := min (min (r₀ t i / 4) r_flat) (r_f / 2)
    have hrflat'0 : 0 < r_flat' := lt_min (lt_min (by have := hr0_pos t i; positivity) hrflat0) (by positivity)
    refine ⟨δ_u, δ_w, δ_w', r_flat', W_loc, inv_loc, Ψ_str,
      hδu0, hδw0, hδw'0, hδw'_le, hrflat'0, (min_le_left _ _).trans (min_le_left _ _),
      hleft, ?_, hΨ_out_box, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u w hu hw
      have hb := hbox u w hu hw
      refine ⟨hb.1, ?_, hb.2.1⟩
      have hdist := mem_ball_iff_norm.mp (hWl_ball hb.1)
      have hnf := p1bStep3_norm_fst_le_euc4 u w uC.1 0
      have htri : ‖u‖ ≤ ‖uC.1‖ + ‖u - uC.1‖ := by simpa [add_sub_cancel] using norm_add_le uC.1 (u - uC.1)
      linarith only [hdist, hnf, htri, hgap, hhit_uC_lt t i]
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩ hDout
      exact (hbox u w (mem_closedBall_iff_norm.mp hu) (mem_closedBall_zero_iff.mp hw)).2.2 (Or.inr hDout)
    · intro y hyV; exact hΨ_out_O y (fun h => hyV h.1)
    · intro y hyS; exact hΨ_out_O y (fun h => h.2 (Or.inl (Or.inl (Or.inl (Or.inl hyS)))))
    · intro b' z
      by_cases hba : b' = a
      · subst hba
        by_cases hz : ‖(z : Euc2) - uC.1‖ < r_loc / 2
        · have hzW : euc2ProdToEuc4 (z.1, 0) ∈ W_loc := by
            apply hrloc_sub; rw [Metric.mem_ball, dist_eq_norm]
            have h1 := norm_euc2ProdToEuc4_sub_le z.1 0 uC.1 0
            rw [sub_self, norm_zero, add_zero] at h1; linarith
          have hcz : (C2 a).disc.extMap (euc2ProdToEuc4 (z.1, 0)) = (C2 a).disc.core z :=
            (C2 a).disc.extMap_eq (z, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← hcz]; exact hΨ_core z.1 hzW
        · exact hΨ_out_O _ (fun h => h.2 (Or.inl (Or.inr ⟨z, not_lt.mp hz, rfl⟩)))
      · exact hΨ_out_O _ (fun h => h.2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b', hba⟩, Or.inl ⟨z, rfl⟩⟩))))))
    · rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩ hbad
      have huEq : u = uC.1 := hu; subst huEq
      have hw_le : ‖w‖ ≤ δ_w' / 2 := mem_closedBall_zero_iff.mp hw
      have hO : (C2 a).disc.extMap (euc2ProdToEuc4 (uC.1, w)) ∈ O_supp :=
        (hbox uC.1 w (by rw [sub_self, norm_zero]; exact hδu0.le) (by linarith)).2
      rcases hbad with ((hS | hoth) | hba) | hKC
      · exact hO.2 (Or.inl (Or.inl (Or.inl (Or.inl hS))))
      · exact hO.2 (Or.inl (Or.inl (Or.inl (Or.inr hoth))))
      · exact hO.2 (Or.inl (Or.inl (Or.inr hba)))
      · exact hηw_sub (mem_ball_zero_iff.mpr (by have : δ_w' ≤ η_w := min_le_right _ _; linarith)) hKC
    · intro z hz
      have hzf : ‖(z : Euc2) - uD.1‖ ≤ r_flat := hz.trans ((min_le_left _ _).trans (min_le_right _ _))
      obtain ⟨w, hw_big, hΨz⟩ := hΨ_flat z.1 hzf
      refine ⟨w, ?_, ?_⟩
      · have hdist : dist z.1 uD.1 < r_f := by
          rw [dist_eq_norm]; have : r_flat' ≤ r_f / 2 := min_le_right _ _; linarith
        have hlt := hrw_sub (hrf_sub hdist)
        have hwW : euc2ProdToEuc4 (uC.1, w) ∈ W_loc :=
          (hbox uC.1 w (by rw [sub_self, norm_zero]; exact hδu0.le) (by linarith)).1
        rw [hΨz, hleft _ hwW, euc4ToEuc2Prod_euc2ProdToEuc4] at hlt; exact hlt
      · have hdz : discCoreMap4D (D t).disc z.1 = (D t).disc.core z :=
          (D t).disc.extMap_eq (z, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← hdz]; exact hΨz
  choose δ_u δ_w δ_w' r_flat' W_loc inv_loc Ψ_str hδu0 hδw0 hδw'0 hδw'_le hrflat'0 hrflat'_le
    hWl_left hbox_prop hΨ_out_box hbox_disj_Dout hΨ_out_V hΨ_fix_S hΨ_fix_C2 hfib_disj hΨ_flat using hstr_ex
  exact ⟨{
    C2 := C2, δ := δ, Λ := Λ, hδΛ := hδΛ, hC2_col := hC2_col, hC2_V := hC2_V, hC2_disj := hC2_disj,
    m_hits := m_hits, uD_h := uD_h, a_h := a_h, uC_h := uC_h,
    hhit_eq := hhit_eq, hhit_uC_lt := hhit_uC_lt, hhit_complete := hhit_complete,
    r₀ := r₀, hr0_pos := hr0_pos, hr0_in := hr0_in, hr0_sep := hr0_sep, hr0_V := hr0_V, hr0_nodp := hr0_nodp,
    r₁ := r₁, hr1_bounds := hr1_bounds, γ₁ := γ₁, γ_full := γ_full,
    hγ1_cd := hγ1_cd, hγ1_0 := hγ1_0, hγ1_1 := hγ1_1, hγ1_inj := hγ1_inj, hγ1_imm := hγ1_imm, hγ1_le := hγ1_le,
    hγfull_props := hγfull_props, hγfull_sub_D2 := hγfull_sub_D2, hγfull_no_self := hγfull_no_self,
    hγfull_no_other_core := hγfull_no_other_core, hγfull_no_Dout := hγfull_no_Dout,
    δ_u := δ_u, δ_w := δ_w, δ_w' := δ_w', r_flat' := r_flat', W_loc := W_loc, inv_loc := inv_loc, Ψ_str := Ψ_str,
    hδu0 := hδu0, hδw0 := hδw0, hδw'0 := hδw'0, hδw'_le := hδw'_le, hrflat'0 := hrflat'0, hrflat'_le := hrflat'_le,
    hWl_left := hWl_left, hbox_prop := hbox_prop, hΨ_out_box := hΨ_out_box, hbox_disj_Dout := hbox_disj_Dout,
    hΨ_out_V := hΨ_out_V, hΨ_fix_S := hΨ_fix_S, hΨ_fix_C2 := hΨ_fix_C2, hfib_disj := hfib_disj, hΨ_flat := hΨ_flat
  }⟩

end SymPushOffPrep

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_symPushOff_prepare
