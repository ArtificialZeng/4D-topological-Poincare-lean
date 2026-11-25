import H2PPocketEuclidean
import H1I1Defining
import B1XCutBands
/-! Coordinate chart embedding of the boundary half-5-ball pocket inside an open
resident neighborhood `interior A ∩ band R lo hi` on side `s` of `W U`. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X H1.Handle H2R5 DifferentialGeometry.Topology
section ChartPocket
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
def otherSide (s : H1.Handle.Side) : H1.Handle.Side := H1.Handle.Side.casesOn s .top .bottom
def vdist (U : Opens P) (s : H1.Handle.Side) (x : W U) : ℝ :=
  H1.Handle.Side.casesOn s (level U x) (1 - level U x)
theorem vdist_nonneg (s : H1.Handle.Side) (x : W U) : 0 ≤ vdist U s x := by
  cases s with | bottom => exact x.val.2.property.1 | top => exact sub_nonneg.2 x.val.2.property.2
theorem vdist_smooth (s : H1.Handle.Side) : ContMDiff nativeModel 𝓘(ℝ) ∞ (vdist U s) := by
  cases s with | bottom => exact level_smooth | top => exact contMDiff_const.sub level_smooth
theorem opens_coe_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (V : Opens M) :
    ContMDiff I I ∞ (Subtype.val : V → M) := fun v =>
  contMDiffAt_iff_target.2 ⟨continuous_subtype_val.continuousAt,
    (contMDiffOn_extChartAt (I := I) (x := v)).contMDiffAt
      (extChartAt_source I v ▸ (chartAt H v).open_source.mem_nhds (mem_chart_source H v))⟩
theorem horiz_smooth : ContMDiff nativeModel 𝓘(ℝ, Euclidean4) ∞ (fun x : W U => x.val.1) :=
  contMDiff_fst.comp (opens_coe_smooth (CappedBoundary.cappedOpen U))
theorem bottom_smooth_map (p : P) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) nativeModel ∞ (fun q : P => bottom (U : Set P) q) p :=
  contMDiffAt_to_opens (V := CappedBoundary.cappedOpen U)
    (bottom (U : Set P)).continuous.continuousAt (contMDiffAt_id.prodMk contMDiffAt_const)
theorem top_smooth_map (u : U) :
    ContMDiffAt 𝓘(ℝ, Euclidean4) nativeModel ∞ (fun q : U => top (U : Set P) q) u :=
  contMDiffAt_to_opens (V := CappedBoundary.cappedOpen U)
    ((top (U : Set P)).continuous.comp continuous_id).continuousAt
    ((opens_coe_smooth U u).prodMk contMDiffAt_const)
theorem not_critical_of_curve {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {m : M} (hf : ContMDiffAt I 𝓘(ℝ) ∞ f m)
    {γ : ℝ → M} (hγ0 : γ 0 = m) (hγ : ContMDiffAt 𝓘(ℝ) I ∞ γ 0)
    {d : ℝ} (hd : HasDerivAt (f ∘ γ) d 0) (hne : d ≠ 0) :
    ¬ Morse.IsCriticalPointAt I f m := by
  subst hγ0; intro hcrit
  have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := I) (I'' := 𝓘(ℝ)) (0 : ℝ)
    (hf.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  rw [show mfderiv I 𝓘(ℝ) f (γ 0) = 0 from hcrit, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at hcomp
  have h0 := ContinuousLinearMap.congr_fun hcomp ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, map_eq_zero_iff _ (NormedSpace.fromTangentSpace _).symm.injective] at h0
  rw [hd.hasFDerivAt.fderiv] at h0
  exact hne (by simpa using h0)
private theorem norm_sq_smooth : ContDiff ℝ ∞ (fun v : Euclidean4 => ‖v‖ ^ 2) := by
  rw [show (fun v : Euclidean4 => ‖v‖ ^ 2) = fun v => ∑ i : Fin 4, (v i) ^ 2 from
    funext fun v => by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  exact ContDiff.sum fun i _ => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
structure RawChartPocket (R : OriginalRealization U) (A : Set (W U)) (s : H1.Handle.Side) (lo hi : ℕ) where
  p₀ : P
  c₀ : Euclidean4
  r : ℝ
  hr : 0 < r
  V_E : Set Euclidean4
  hVE_open : IsOpen V_E
  v_sub : V_E ⊆ (chartAt Euclidean4 p₀).target
  v_symm_U : s = .top → ∀ y ∈ V_E, (chartAt Euclidean4 p₀).symm y ∈ (U : Set P)
  G : Set (W U)
  hG_open : IsOpen G
  g_src : ∀ x ∈ G, x.val.1 ∈ (chartAt Euclidean4 p₀).source
  g_top_VE : s = .top → ∀ x ∈ G, (chartAt Euclidean4 p₀) x.val.1 ∈ V_E ∧ x.val.1 ∈ (U : Set P)
  g_vdist : ∀ x ∈ G, vdist U s x < 1 / 2
  u : W U → ℝ
  u_def : ∀ x, u x = (r ^ 2)⁻¹ * (‖(chartAt Euclidean4 p₀) x.val.1 - c₀‖ ^ 2 + (vdist U s x) ^ 2)
  hu_sm : ContMDiffOn nativeModel 𝓘(ℝ) ∞ u G
  closedBall4 : Set (W U)
  cb4_def : closedBall4 = {x ∈ G | u x ≤ 4}
  hCB4_comp : IsCompact closedBall4
  hCB4_OG : closedBall4 ⊆ interior A ∩ H1.band R lo hi
  closedPocket : Set (W U)
  openPocket : Set (W U)
  hemiPocket : Set (W U)
  cp_def : closedPocket = {x ∈ G | u x ≤ 1}
  op_def : openPocket = {x ∈ G | u x < 1}
  hp_def : hemiPocket = {x ∈ G | u x = 1}
  closed_isCompact : IsCompact closedPocket
  open_isOpen : IsOpen openPocket
  hemi_isCompact : IsCompact hemiPocket
  off_otherSide : Disjoint closedPocket (sideSet U (otherSide s))
  embHomeo : Half5 ≃ₜ closedPocket
  emb_hemi_iff : ∀ q : Half5, (embHomeo q).val ∈ hemiPocket ↔ q.val ∈ Hemi4
  emb_open_iff : ∀ q : Half5, (embHomeo q).val ∈ openPocket ↔ q.val ∈ Half5Open
  emb_side_iff : ∀ q : Half5, (embHomeo q).val ∈ sideSet U s ↔ q.val.2 = 0

theorem exists_rawChartPocket (R : OriginalRealization U) {A : Set (W U)}
    (s : H1.Handle.Side) {lo hi : ℕ}
    (hz₀ : (interior A ∩ H1.band R lo hi ∩ sideSet U s).Nonempty) :
    Nonempty (RawChartPocket R A s lo hi) := by
  classical
  obtain ⟨z₀, ⟨hz₀_int, hz₀_band⟩, hz₀_side⟩ := hz₀
  let OpenGood : Set (W U) := interior A ∩ H1.band R lo hi
  have hOG_open : IsOpen OpenGood := isOpen_interior.inter
    ((isOpen_lt continuous_const (H1.function_continuous R)).inter (isOpen_lt (H1.function_continuous R) continuous_const))
  let p₀ : P := z₀.val.1; let e := chartAt Euclidean4 p₀; let c₀ : Euclidean4 := e p₀
  let S_P : Set P := H1.Handle.Side.casesOn s e.source (e.source ∩ (U : Set P))
  have hSP_open : IsOpen S_P := by
    cases s with | bottom => exact e.open_source | top => exact e.open_source.inter U.isOpen
  have hp₀_SP : p₀ ∈ S_P := by
    cases s
    · exact mem_chart_source Euclidean4 p₀
    · obtain ⟨u', hu'⟩ := hz₀_side
      exact ⟨mem_chart_source Euclidean4 p₀, (show p₀ = u'.val by change z₀.val.1 = u'.val; rw [← hu']; rfl) ▸ u'.property⟩
  let V_E : Set Euclidean4 := e.target ∩ e.symm ⁻¹' S_P
  have hVE_open : IsOpen V_E := e.continuousOn_symm.isOpen_inter_preimage e.open_target hSP_open
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 hVE_open c₀
    ⟨e.map_source (mem_chart_source _ _), by change e.symm (e p₀) ∈ S_P; rw [e.left_inv (mem_chart_source _ _)]; exact hp₀_SP⟩
  let r₁ : ℝ := min (1 / 8) (δ₁ / 2)
  have hr₁ : 0 < r₁ := lt_min (by norm_num) (by positivity)
  have hB₁_VE : Metric.closedBall c₀ r₁ ⊆ V_E := fun y hy =>
    hball₁ (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) ((min_le_right _ _).trans_lt (by linarith)))
  let Dom₁ := Metric.closedBall c₀ r₁ × Icc (0 : ℝ) (1 / 2)
  let liftW : Dom₁ → W U := fun q =>
    if hs : s = .bottom then
      ⟨(e.symm q.1.val, ⟨q.2.val, q.2.property.1, q.2.property.2.trans (by norm_num)⟩),
        Or.inl (q.2.property.2.trans_lt (by norm_num))⟩
    else
      ⟨(e.symm q.1.val, ⟨1 - q.2.val, by linarith [q.2.property.2], by linarith [q.2.property.1]⟩),
        Or.inr (by cases s with | bottom => exact absurd rfl hs | top => exact (hB₁_VE q.1.property).2.2)⟩
  have hlift_cont : Continuous liftW := by
    have he_cont : Continuous (fun q : Dom₁ => e.symm q.1.val) :=
      e.continuousOn_symm.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => (hB₁_VE q.1.property).1
    have ht_cont : Continuous (fun q : Dom₁ => q.2.val) := continuous_subtype_val.comp continuous_snd
    cases s
    · exact (he_cont.prodMk (ht_cont.subtype_mk fun q => ⟨q.2.property.1, q.2.property.2.trans (by norm_num)⟩)).subtype_mk
        fun q => Or.inl (q.2.property.2.trans_lt (by norm_num))
    · exact (he_cont.prodMk ((continuous_const.sub ht_cont).subtype_mk
        fun q => ⟨by linarith [q.2.property.2], by linarith [q.2.property.1]⟩)).subtype_mk
        (fun q => Or.inr (hB₁_VE q.1.property).2.2)
  let q₀ : Dom₁ := (⟨c₀, Metric.mem_closedBall_self hr₁.le⟩, ⟨0, left_mem_Icc.2 (by norm_num)⟩)
  have hlift_q₀ : liftW q₀ = z₀ := by
    cases s
    · obtain ⟨p', hp'⟩ := hz₀_side; have hp : p₀ = p' := by change z₀.val.1 = p'; rw [← hp']; rfl
      rw [← hp']; exact Subtype.ext (Prod.ext (by change e.symm c₀ = p'; rw [← hp]; exact e.left_inv (mem_chart_source _ _)) rfl)
    · obtain ⟨u', hu'⟩ := hz₀_side; have hp : p₀ = u'.val := by change z₀.val.1 = u'.val; rw [← hu']; rfl
      rw [← hu']; exact Subtype.ext (Prod.ext (by change e.symm c₀ = u'.val; rw [← hp]; exact e.left_inv (mem_chart_source _ _))
        (Subtype.ext (by change (1 : ℝ) - 0 = 1; ring)))
  obtain ⟨δ₂, hδ₂, hnhds⟩ := Metric.isOpen_iff.1 (hOG_open.preimage hlift_cont) q₀
    (by change liftW q₀ ∈ OpenGood; rw [hlift_q₀]; exact ⟨hz₀_int, hz₀_band⟩)
  let r : ℝ := min (r₁ / 3) (min (δ₂ / 4) (1 / 16))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hr_r₁ : 3 * r ≤ r₁ := by have := min_le_left (r₁ / 3) (min (δ₂ / 4) (1 / 16)); linarith
  have hr_δ₂ : 2 * r < δ₂ := by have := (min_le_right (r₁ / 3) _).trans (min_le_left (δ₂ / 4) (1 / 16)); linarith
  let G : Set (W U) := {x : W U | x.val.1 ∈ S_P ∧ vdist U s x < 1 / 2}
  have hG_open : IsOpen G := (hSP_open.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_Iio.preimage (vdist_smooth s).continuous)
  let u : W U → ℝ := fun x => (r ^ 2)⁻¹ * (‖e x.val.1 - c₀‖ ^ 2 + (vdist U s x) ^ 2)
  have he_src : ∀ x ∈ G, x.val.1 ∈ e.source := fun x hx => by
    cases s with | bottom => exact hx.1 | top => exact hx.1.1
  have hu_sm : ContMDiffOn nativeModel 𝓘(ℝ) ∞ u G :=
    contMDiffOn_const.mul (((norm_sq_smooth.contMDiff.comp_contMDiffOn
      ((contMDiffOn_chart.comp horiz_smooth.contMDiffOn he_src).sub contMDiffOn_const))).add
      ((vdist_smooth s).contMDiffOn.pow 2))
  let B4_model : Set (Euclidean4 × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 4 ∧ 0 ≤ q.2}
  have hB4_comp : IsCompact B4_model :=
    (isCompact_closedBall (0 : Euclidean4 × ℝ) 2).of_isClosed_subset
      ((isClosed_le (((continuous_fst.norm).pow 2).add (continuous_snd.pow 2)) continuous_const).inter
        (isClosed_le continuous_const continuous_snd))
      fun q hq => mem_closedBall_zero_iff.2 (by
        rw [Prod.norm_def]
        exact max_le ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg q.2]))
          (by rw [Real.norm_of_nonneg hq.2]; exact (sq_le_sq₀ hq.2 (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg ‖q.1‖])))
  have q_in_dom {q : Euclidean4 × ℝ} (hq : q ∈ B4_model) :
      c₀ + r • q.1 ∈ Metric.closedBall c₀ r₁ ∧ r * q.2 ∈ Icc (0 : ℝ) (1 / 2) := by
    have hq1 : ‖q.1‖ ≤ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg q.2])
    have hq2 : q.2 ≤ 2 := (sq_le_sq₀ hq.2 (by norm_num)).1 (by nlinarith [hq.1, sq_nonneg ‖q.1‖])
    have hr_16 : r ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨?_, ⟨mul_nonneg hr.le hq.2, by nlinarith⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
  let uncoords : B4_model → W U := fun q =>
    liftW (⟨c₀ + r • q.val.1, (q_in_dom q.property).1⟩, ⟨r * q.val.2, (q_in_dom q.property).2⟩)
  have hunc_cont : Continuous uncoords := hlift_cont.comp
    (((continuous_const.add ((continuous_fst.comp continuous_subtype_val).const_smul r)).subtype_mk
        fun q => (q_in_dom q.property).1).prodMk
      ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).subtype_mk fun q => (q_in_dom q.property).2))
  have hunc_OG (q : B4_model) : uncoords q ∈ OpenGood := by
    apply hnhds
    have hq1 : ‖q.val.1‖ ≤ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by nlinarith [q.property.1, sq_nonneg q.val.2])
    have hq2 : q.val.2 ≤ 2 := (sq_le_sq₀ q.property.2 (by norm_num)).1 (by nlinarith [q.property.1, sq_nonneg ‖q.val.1‖])
    rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq]
    exact max_lt (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]; linarith)
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr.le q.property.2)]; linarith)
  have hunc_read (q : B4_model) :
      uncoords q ∈ G ∧ e (uncoords q).val.1 - c₀ = r • q.val.1 ∧
      vdist U s (uncoords q) = r * q.val.2 ∧ u (uncoords q) = ‖q.val.1‖ ^ 2 + q.val.2 ^ 2 := by
    have hVE := hB₁_VE (q_in_dom q.property).1
    have hq2 : q.val.2 ≤ 2 := (sq_le_sq₀ q.property.2 (by norm_num)).1 (by nlinarith [q.property.1, sq_nonneg ‖q.val.1‖])
    have hr_16 : r ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
    have hv : vdist U s (uncoords q) = r * q.val.2 := by
      cases s with | bottom => rfl | top => change 1 - (1 - r * q.val.2) = r * q.val.2; ring
    have hx1 : (uncoords q).val.1 = e.symm (c₀ + r • q.val.1) := by cases s <;> rfl
    have he1 : e (uncoords q).val.1 - c₀ = r • q.val.1 := by rw [hx1, e.right_inv hVE.1, add_sub_cancel_left]
    refine ⟨⟨by rw [hx1]; exact hVE.2, by rw [hv]; linarith⟩, he1, hv, ?_⟩
    dsimp only [u]; rw [he1, hv, norm_smul, Real.norm_of_nonneg hr.le]
    have hsq : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'; field_simp [hsq]; ring
  let coords : W U → Euclidean4 × ℝ := fun x => (r⁻¹ • (e x.val.1 - c₀), r⁻¹ * vdist U s x)
  have hleft_unc {x : W U} (hxG : x ∈ G) (hux : u x ≤ 4) :
      ∃ hm : coords x ∈ B4_model, uncoords ⟨coords x, hm⟩ = x := by
    have hm : coords x ∈ B4_model := ⟨by
      change ‖r⁻¹ • (e x.val.1 - c₀)‖ ^ 2 + (r⁻¹ * vdist U s x) ^ 2 ≤ 4
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      calc (r⁻¹ * ‖e x.val.1 - c₀‖) ^ 2 + (r⁻¹ * vdist U s x) ^ 2 = u x := by dsimp [u]; ring
        _ ≤ 4 := hux, mul_nonneg (inv_nonneg.2 hr.le) (vdist_nonneg s x)⟩
    refine ⟨hm, Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))⟩
    · have hx1 : (uncoords ⟨coords x, hm⟩).val.1 = e.symm (c₀ + r • (r⁻¹ • (e x.val.1 - c₀))) := by cases s <;> rfl
      rw [hx1, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel, e.left_inv (he_src x hxG)]
    · cases s
      · change r * (r⁻¹ * level U x) = level U x; field_simp [hr.ne']
      · change 1 - r * (r⁻¹ * (1 - level U x)) = level U x; field_simp [hr.ne']; ring
  let closedBall4 : Set (W U) := {x ∈ G | u x ≤ 4}
  have hCB4_eq : closedBall4 = range uncoords := Set.ext fun x =>
    ⟨fun ⟨hxG, hux⟩ => by obtain ⟨hm, heq⟩ := hleft_unc hxG hux; exact ⟨⟨coords x, hm⟩, heq⟩,
     fun ⟨q, hq⟩ => hq ▸ ⟨(hunc_read q).1, (hunc_read q).2.2.2.trans_le q.property.1⟩⟩
  have hCB4_comp : IsCompact closedBall4 := by
    let : CompactSpace B4_model := isCompact_iff_compactSpace.mp hB4_comp
    rw [hCB4_eq]; exact isCompact_range hunc_cont
  let closedPocket : Set (W U) := {x ∈ G | u x ≤ 1}
  let openPocket : Set (W U) := {x ∈ G | u x < 1}
  let hemiPocket : Set (W U) := {x ∈ G | u x = 1}
  have hopen_isOpen : IsOpen openPocket := hu_sm.continuousOn.isOpen_inter_preimage hG_open isOpen_Iio
  let embRaw : Half5 → W U := fun q => uncoords ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
  have hemb_cont : Continuous embRaw := hunc_cont.comp
    (continuous_subtype_val.subtype_mk fun q => ⟨q.property.1.trans (by norm_num), q.property.2⟩)
  have hemb_inj : Injective embRaw := fun q₁ q₂ h => by
    have r1 := hunc_read ⟨q₁.val, ⟨q₁.property.1.trans (by norm_num), q₁.property.2⟩⟩
    have r2 := hunc_read ⟨q₂.val, ⟨q₂.property.1.trans (by norm_num), q₂.property.2⟩⟩
    exact Subtype.ext (Prod.ext ((smul_right_injective _ hr.ne')
      (r1.2.1.symm.trans ((congrArg (fun x : W U => e x.val.1 - c₀) h).trans r2.2.1)))
      (by have := r1.2.2.1.symm.trans ((congrArg (vdist U s) h).trans r2.2.2.1); nlinarith [hr]))
  have hemb_range : range embRaw = closedPocket := Set.ext fun x =>
    ⟨by rintro ⟨q, rfl⟩; have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
        exact ⟨rd.1, rd.2.2.2.trans_le q.property.1⟩,
     by rintro ⟨hxG, hux⟩; obtain ⟨hm, heq⟩ := hleft_unc hxG (hux.trans (by norm_num))
        refine ⟨⟨coords x, ?_, hm.2⟩, heq⟩
        change ‖r⁻¹ • (e x.val.1 - c₀)‖ ^ 2 + (r⁻¹ * vdist U s x) ^ 2 ≤ 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        calc (r⁻¹ * ‖e x.val.1 - c₀‖) ^ 2 + (r⁻¹ * vdist U s x) ^ 2 = u x := by dsimp [u]; ring
          _ ≤ 1 := hux⟩
  let : CompactSpace Half5 := isCompact_iff_compactSpace.mp (hB4_comp.of_isClosed_subset
    ((isClosed_le (((continuous_fst.norm).pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      (isClosed_le continuous_const continuous_snd)) fun q hq => ⟨hq.1.trans (by norm_num), hq.2⟩)
  let embHomeo : Half5 ≃ₜ closedPocket :=
    (hemb_cont.isClosedEmbedding hemb_inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hemb_range)
  have hclosed_comp : IsCompact closedPocket := hemb_range ▸ isCompact_range hemb_cont
  have hhemi_comp : IsCompact hemiPocket := hclosed_comp.of_isClosed_subset
    (by rw [show hemiPocket = closedPocket ∩ openPocketᶜ from Set.ext fun x =>
          ⟨fun hx => ⟨⟨hx.1, hx.2.le⟩, fun h => hx.2.not_lt h.2⟩,
           fun ⟨⟨hxG, hle⟩, hn⟩ => ⟨hxG, le_antisymm hle (not_lt.1 fun hlt => hn ⟨hxG, hlt⟩)⟩⟩]
        exact hclosed_comp.isClosed.inter hopen_isOpen.isClosed_compl) fun x hx => ⟨hx.1, hx.2.le⟩
  refine ⟨⟨p₀, c₀, r, hr, V_E, hVE_open, inter_subset_left, fun hs y hy => by subst hs; exact hy.2.2,
    G, hG_open, he_src,
    fun hs x hx => by subst hs; exact ⟨⟨e.map_source hx.1.1, by change e.symm (e x.val.1) ∈ _; rw [e.left_inv hx.1.1]; exact hx.1⟩, hx.1.2⟩,
    fun _ hx => hx.2, u, fun _ => rfl, hu_sm, closedBall4, rfl, hCB4_comp,
    by rw [hCB4_eq]; rintro _ ⟨q, rfl⟩; exact hunc_OG q,
    closedPocket, openPocket, hemiPocket, rfl, rfl, rfl, hclosed_comp, hopen_isOpen, hhemi_comp,
    disjoint_left.2 (fun x hx hs_oth => by
      have hvlt : vdist U s x < 1 / 2 := hx.1.2
      cases s
      · obtain ⟨u', hu'⟩ := hs_oth; have : level U x = 1 := by rw [← hu']; rfl
        change level U x < 1 / 2 at hvlt; linarith
      · obtain ⟨p', hp'⟩ := hs_oth; have : level U x = 0 := by rw [← hp']; rfl
        change 1 - level U x < 1 / 2 at hvlt; linarith),
    embHomeo,
    fun q => by
      have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
      exact ⟨fun h => ⟨rd.2.2.2.symm.trans h.2, q.property.2⟩, fun h => ⟨rd.1, rd.2.2.2.trans h.1⟩⟩,
    fun q => by
      have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
      exact ⟨fun h => ⟨rd.2.2.2.symm.trans_lt h.2, q.property.2⟩, fun h => ⟨rd.1, rd.2.2.2.trans_lt h.1⟩⟩,
    fun q => by
      have rd := hunc_read ⟨q.val, ⟨q.property.1.trans (by norm_num), q.property.2⟩⟩
      change embRaw q ∈ sideSet U s ↔ q.val.2 = 0
      cases s
      · exact ⟨fun ⟨p', hp'⟩ => (mul_eq_zero.1 (rd.2.2.1 ▸ show vdist U .bottom (embRaw q) = 0 by rw [← hp']; rfl)).resolve_left hr.ne',
               fun h0 => ⟨(embRaw q).val.1, Subtype.ext (Prod.ext rfl (Subtype.ext (by
                 change 0 = level U (embRaw q); have hv := rd.2.2.1; rw [h0, mul_zero] at hv; exact hv.symm)))⟩⟩
      · exact ⟨fun ⟨u', hu'⟩ => (mul_eq_zero.1 (rd.2.2.1 ▸ show vdist U .top (embRaw q) = 0 by rw [← hu']; exact sub_self 1)).resolve_left hr.ne',
               fun h0 => ⟨⟨(embRaw q).val.1, rd.1.1.2⟩, Subtype.ext (Prod.ext rfl (Subtype.ext (by
                 change 1 = level U (embRaw q); have hv := rd.2.2.1; rw [h0, mul_zero] at hv
                 change 1 - level U (embRaw q) = 0 at hv; linarith)))⟩⟩⟩⟩

end ChartPocket
end Poincare4D.H2N
