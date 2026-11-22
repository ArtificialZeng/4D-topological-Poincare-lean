import A2GSimpleCollar

/-!
# Interior, closed embedding, and frontier of variable-width collars on `W U`

For `collarFun U w δ₀ δ₁ h₀ h₁ : (P ⊕ U) × Icc 0 w → W U`:
* `interior_range_collarFun`: exact interior is `collarFun '' (univ ×ˢ {a | a < w})`,
  hence `bottomFace U ∪ topFace U ⊆ interior (range collarFun)`.
* `isClosed_range_collarFun`, `isClosedEmbedding_collarFun`, `frontier_range_collarFun`:
  when `[T2Space P]` and `δ₁` vanishes at infinity on `U`, `collarFun` is a closed embedding
  whose frontier in `W U` is literally `collarFun '' (univ ×ˢ {w})`.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.A2G
open Section10Skeleton ProperCobordism H2R5

variable {P : Type} [TopologicalSpace P] (U : Opens P)

private theorem projIcc_lt_one_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) :
    Set.projIcc (0 : ℝ) 1 zero_le_one x < 1 := by
  change max (0 : ℝ) (min (1 : ℝ) x) < (1 : ℝ)
  have h1 : min (1 : ℝ) x ≤ 1 / 2 := (min_le_right 1 x).trans hx
  have h2 : max (0 : ℝ) (min (1 : ℝ) x) ≤ 1 / 2 := max_le (by norm_num) h1
  linarith

/-- Exact interior of `range (collarFun ...)` is the open-at-`w` collar `univ ×ˢ [0, w)`. -/
theorem interior_range_collarFun {w : ℝ} (hw : 0 < w) {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (hδ₀ : Continuous δ₀) (hδ₁ : Continuous δ₁)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) :
    interior (range (collarFun U w δ₀ δ₁ h₀ h₁)) =
      collarFun U w δ₀ δ₁ h₀ h₁ '' (univ ×ˢ {a : Set.Icc (0 : ℝ) w | (a : ℝ) < w}) := by
  let f := collarFun U w δ₀ δ₁ h₀ h₁
  let A : Set (W U) := f '' (univ ×ˢ {a : Set.Icc (0 : ℝ) w | (a : ℝ) < w})
  have hA_open : IsOpen A := by
    let O₀ : Set (W U) := {z | (z.val.2 : ℝ) < w * δ₀ z.val.1}
    have hO₀ : IsOpen O₀ :=
      isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        (continuous_const.mul (hδ₀.comp (continuous_fst.comp continuous_subtype_val)))
    let O₁_sub : Set (U × unitInterval) := {q | 1 - w * δ₁ q.1 < (q.2 : ℝ)}
    have hO₁_sub : IsOpen O₁_sub :=
      isOpen_lt (continuous_const.sub (continuous_const.mul (hδ₁.comp continuous_fst)))
        (continuous_subtype_val.comp continuous_snd)
    have hinc_open : IsOpenEmbedding
        (fun q : U × unitInterval => (q.1.val, q.2) : U × unitInterval → P × unitInterval) :=
      U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    let O₁ : Set (W U) :=
      (Subtype.val : W U → P × unitInterval) ⁻¹'
        ((fun q : U × unitInterval => (q.1.val, q.2)) '' O₁_sub)
    have hO₁ : IsOpen O₁ := (hinc_open.isOpenMap _ hO₁_sub).preimage continuous_subtype_val
    have hA_eq : A = O₀ ∪ O₁ := by
      ext z; constructor
      · rintro ⟨⟨p | u, a⟩, ⟨-, ha⟩, rfl⟩
        · exact Or.inl (mul_lt_mul_of_pos_right ha (h₀ p).1)
        · refine Or.inr ⟨(u, ⟨1 - (a : ℝ) * δ₁ u, _⟩), ?_, rfl⟩
          show 1 - w * δ₁ u < 1 - (a : ℝ) * δ₁ u
          linarith [mul_lt_mul_of_pos_right ha (h₁ u).1]
      · rintro (hz | ⟨⟨u, t⟩, ht, hzeq⟩)
        · let a : ℝ := (z.val.2 : ℝ) / δ₀ z.val.1
          have ha0 : 0 ≤ a := div_nonneg z.val.2.property.1 (h₀ z.val.1).1.le
          have haw : a < w := (div_lt_iff₀ (h₀ z.val.1).1).mpr hz
          refine ⟨(Sum.inl z.val.1, ⟨a, ha0, haw.le⟩), ⟨trivial, haw⟩,
            Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
          show ((z.val.2 : ℝ) / δ₀ z.val.1) * δ₀ z.val.1 = (z.val.2 : ℝ)
          exact div_mul_cancel₀ _ (h₀ z.val.1).1.ne'
        · have ht' : 1 - w * δ₁ u < (t : ℝ) := ht
          let a : ℝ := (1 - (t : ℝ)) / δ₁ u
          have ha0 : 0 ≤ a := div_nonneg (by linarith [t.property.2]) (h₁ u).1.le
          have haw : a < w := (div_lt_iff₀ (h₁ u).1).mpr (by linarith [ht'])
          refine ⟨(Sum.inr u, ⟨a, ha0, haw.le⟩), ⟨trivial, haw⟩, Subtype.ext ?_⟩
          rw [← hzeq]; refine Prod.ext rfl (Subtype.ext ?_)
          show 1 - ((1 - (t : ℝ)) / δ₁ u) * δ₁ u = (t : ℝ)
          rw [div_mul_cancel₀ _ (h₁ u).1.ne']; ring
    rw [hA_eq]; exact hO₀.union hO₁
  refine Subset.antisymm ?_ (interior_maximal (image_subset_range _ _) hA_open)
  intro z hz
  obtain ⟨⟨m, a⟩, rfl⟩ := interior_subset hz
  have haw : (a : ℝ) < w := by
    by_contra hnot
    have ha_eq : (a : ℝ) = w := le_antisymm a.property.2 (le_of_not_gt hnot)
    have hmem : range f ∈ nhds (f (m, a)) := mem_interior_iff_mem_nhds.mp hz
    cases m with
    | inl p =>
        let t₀ : ℝ := w * δ₀ p
        have ht₀_pos : 0 < t₀ := mul_pos hw (h₀ p).1
        have ht₀_half : t₀ < 1 / 2 := (h₀ p).2
        let γ : ℝ → W U := fun ε =>
          ⟨(p, Set.projIcc (0 : ℝ) 1 zero_le_one (min (t₀ + ε) (1 / 2))),
            Or.inl (projIcc_lt_one_of_le_half (min_le_right _ _))⟩
        have hγ_cont : Continuous γ :=
          (continuous_const.prodMk (continuous_projIcc.comp
            ((continuous_const.add continuous_id).min continuous_const))).subtype_mk _
        have hγ0 : γ 0 = f (Sum.inl p, a) := by
          apply Subtype.ext; refine Prod.ext rfl (Subtype.ext ?_)
          change max (0 : ℝ) (min (1 : ℝ) (min (t₀ + 0) (1 / 2))) = (a : ℝ) * δ₀ p
          rw [add_zero, min_eq_left ht₀_half.le,
            min_eq_right (by linarith), max_eq_right ht₀_pos.le, ha_eq]
        obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
          (hγ_cont.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hmem))
        let ε : ℝ := min (r / 2) ((1 / 2 - t₀) / 2)
        have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (by linarith)
        have hε_ball : ε ∈ Metric.ball (0 : ℝ) r := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
          linarith [min_le_left (r / 2) ((1 / 2 - t₀) / 2)]
        have hε_half : t₀ + ε < 1 / 2 := by linarith [min_le_right (r / 2) ((1 / 2 - t₀) / 2)]
        have hγ_val : ((γ ε).val.2 : ℝ) = t₀ + ε := by
          change max (0 : ℝ) (min (1 : ℝ) (min (t₀ + ε) (1 / 2))) = t₀ + ε
          rw [min_eq_left hε_half.le, min_eq_right (by linarith), max_eq_right (by linarith)]
        obtain ⟨⟨p' | u', a'⟩, hfeq⟩ := hr hε_ball
        · have hp' : p' = p := congrArg (fun q : W U => q.val.1) hfeq
          have ht' : (a' : ℝ) * δ₀ p' = t₀ + ε :=
            (congrArg (fun q : W U => (q.val.2 : ℝ)) hfeq).trans hγ_val
          rw [hp'] at ht'
          linarith [mul_le_mul_of_nonneg_right a'.property.2 (h₀ p).1.le]
        · have hgt := half_lt_collarTop_snd U h₁ (u', a')
          change (1 / 2 : ℝ) < ((f (Sum.inr u', a')).val.2 : ℝ) at hgt
          rw [hfeq, hγ_val] at hgt; linarith
    | inr u =>
        let t₁ : ℝ := 1 - w * δ₁ u
        have ht₁_half : 1 / 2 < t₁ := by linarith [(h₁ u).2]
        have ht₁_lt : t₁ < 1 := by linarith [mul_pos hw (h₁ u).1]
        let γ : ℝ → W U := fun ε =>
          ⟨(u.val, Set.projIcc (0 : ℝ) 1 zero_le_one (max (t₁ - ε) (1 / 2))), Or.inr u.property⟩
        have hγ_cont : Continuous γ :=
          (continuous_const.prodMk (continuous_projIcc.comp
            ((continuous_const.sub continuous_id).max continuous_const))).subtype_mk _
        have hγ0 : γ 0 = f (Sum.inr u, a) := by
          apply Subtype.ext; refine Prod.ext rfl (Subtype.ext ?_)
          change max (0 : ℝ) (min (1 : ℝ) (max (t₁ - 0) (1 / 2))) = 1 - (a : ℝ) * δ₁ u
          rw [sub_zero, max_eq_left ht₁_half.le,
            min_eq_right ht₁_lt.le, max_eq_right (by linarith), ha_eq]
        obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
          (hγ_cont.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hmem))
        let ε : ℝ := min (r / 2) ((t₁ - 1 / 2) / 2)
        have hε_pos : 0 < ε := lt_min (half_pos hr_pos) (by linarith)
        have hε_ball : ε ∈ Metric.ball (0 : ℝ) r := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
          linarith [min_le_left (r / 2) ((t₁ - 1 / 2) / 2)]
        have hε_half : 1 / 2 < t₁ - ε := by linarith [min_le_right (r / 2) ((t₁ - 1 / 2) / 2)]
        have hγ_val : ((γ ε).val.2 : ℝ) = t₁ - ε := by
          change max (0 : ℝ) (min (1 : ℝ) (max (t₁ - ε) (1 / 2))) = t₁ - ε
          rw [max_eq_left hε_half.le, min_eq_right (by linarith), max_eq_right (by linarith)]
        obtain ⟨⟨p' | u', a'⟩, hfeq⟩ := hr hε_ball
        · have hlt := collarBottom_snd_lt_half U h₀ (p', a')
          change ((f (Sum.inl p', a')).val.2 : ℝ) < 1 / 2 at hlt
          rw [hfeq, hγ_val] at hlt; linarith
        · have hu' : u' = u := Subtype.ext (congrArg (fun q : W U => q.val.1) hfeq)
          have ht' : 1 - (a' : ℝ) * δ₁ u' = t₁ - ε :=
            (congrArg (fun q : W U => (q.val.2 : ℝ)) hfeq).trans hγ_val
          rw [hu'] at ht'
          linarith [mul_le_mul_of_nonneg_right a'.property.2 (h₁ u).1.le]
  exact ⟨(m, a), ⟨trivial, haw⟩, rfl⟩

theorem isClosed_range_collarBottom {w : ℝ} {δ₀ : P → ℝ}
    (hδ₀ : Continuous δ₀) (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2) :
    IsClosed (range (collarBottom U w δ₀ h₀)) := by
  have heq : range (collarBottom U w δ₀ h₀) = {z : W U | (z.val.2 : ℝ) ≤ w * δ₀ z.val.1} := by
    ext z; constructor
    · rintro ⟨⟨p, a⟩, rfl⟩
      exact mul_le_mul_of_nonneg_right a.property.2 (h₀ p).1.le
    · intro hz
      let a : ℝ := (z.val.2 : ℝ) / δ₀ z.val.1
      have ha0 : 0 ≤ a := div_nonneg z.val.2.property.1 (h₀ z.val.1).1.le
      have haw : a ≤ w := (div_le_iff₀ (h₀ z.val.1).1).mpr hz
      refine ⟨(z.val.1, ⟨a, ha0, haw⟩), Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
      show ((z.val.2 : ℝ) / δ₀ z.val.1) * δ₀ z.val.1 = (z.val.2 : ℝ)
      exact div_mul_cancel₀ _ (h₀ z.val.1).1.ne'
  rw [heq]
  exact isClosed_le
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    (continuous_const.mul (hδ₀.comp (continuous_fst.comp continuous_subtype_val)))

theorem isClosed_range_collarTop [T2Space P] {w : ℝ} (hw : 0 < w) {δ₁ : U → ℝ}
    (hδ₁ : Continuous δ₁) (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2)
    (hvanish : ∀ η > 0, ∃ K : Set U, IsCompact K ∧ ∀ u, u ∉ K → δ₁ u < η) :
    IsClosed (range (collarTop U w δ₁ h₁)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  by_cases hu : z.val.1 ∈ U
  · let u : U := ⟨z.val.1, hu⟩
    have hlt : (z.val.2 : ℝ) < 1 - w * δ₁ u := by
      by_contra hge
      let a : ℝ := (1 - (z.val.2 : ℝ)) / δ₁ u
      have ha0 : 0 ≤ a := div_nonneg (by linarith [z.val.2.property.2]) (h₁ u).1.le
      have haw : a ≤ w := (div_le_iff₀ (h₁ u).1).mpr (by linarith [le_of_not_gt hge])
      apply hz
      refine ⟨(u, ⟨a, ha0, haw⟩), Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
      show 1 - ((1 - (z.val.2 : ℝ)) / δ₁ u) * δ₁ u = (z.val.2 : ℝ)
      rw [div_mul_cancel₀ _ (h₁ u).1.ne']; ring
    let O_sub : Set (U × unitInterval) := {q | (q.2 : ℝ) < 1 - w * δ₁ q.1}
    have hO_sub : IsOpen O_sub :=
      isOpen_lt (continuous_subtype_val.comp continuous_snd)
        (continuous_const.sub (continuous_const.mul (hδ₁.comp continuous_fst)))
    have hinc_open : IsOpenEmbedding
        (fun q : U × unitInterval => (q.1.val, q.2) : U × unitInterval → P × unitInterval) :=
      U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    let O : Set (W U) :=
      (Subtype.val : W U → P × unitInterval) ⁻¹'
        ((fun q : U × unitInterval => (q.1.val, q.2)) '' O_sub)
    refine ⟨O, ?_, (hinc_open.isOpenMap _ hO_sub).preimage continuous_subtype_val,
      ⟨(u, z.val.2), hlt, rfl⟩⟩
    rintro y ⟨⟨u', t'⟩, ht', hy⟩ ⟨⟨u'', a''⟩, hy'⟩
    have hu_eq : u' = u'' := Subtype.ext
      ((congrArg Prod.fst hy).trans (congrArg (fun q : W U => q.val.1) hy').symm)
    have ht_eq : (t' : ℝ) = 1 - (a'' : ℝ) * δ₁ u'' :=
      (congrArg (fun q : P × unitInterval => (q.2 : ℝ)) hy).trans
        (congrArg (fun q : W U => (q.val.2 : ℝ)) hy'.symm)
    have ht'' : (t' : ℝ) < 1 - w * δ₁ u'' := hu_eq ▸ ht'
    linarith [mul_le_mul_of_nonneg_right a''.property.2 (h₁ u'').1.le]
  · have ht_lt : (z.val.2 : ℝ) < 1 := z.property.resolve_right hu
    let η : ℝ := (1 - (z.val.2 : ℝ)) / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    obtain ⟨K, hK_comp, hK_small⟩ := hvanish (η / w) (div_pos hη_pos hw)
    have hKP_closed : IsClosed ((Subtype.val : U → P) '' K) :=
      (hK_comp.image continuous_subtype_val).isClosed
    let O : Set (W U) := {y | y.val.1 ∉ (Subtype.val : U → P) '' K ∧ (y.val.2 : ℝ) < 1 - η}
    have hO_open : IsOpen O :=
      (hKP_closed.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (isOpen_Iio.preimage (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)))
    refine ⟨O, ?_, hO_open, ⟨fun ⟨u, _, huz⟩ => hu (huz ▸ u.property), by dsimp [η]; linarith⟩⟩
    rintro y ⟨hyK, hyt⟩ ⟨⟨u, a⟩, rfl⟩
    have hwsmall : w * δ₁ u < η := (lt_div_iff₀' hw).mp (hK_small u fun huK => hyK ⟨u, huK, rfl⟩)
    change 1 - (a : ℝ) * δ₁ u < 1 - η at hyt
    linarith [mul_le_mul_of_nonneg_right a.property.2 (h₁ u).1.le]

theorem isClosed_range_collarFun [T2Space P] {w : ℝ} (hw : 0 < w) {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (hδ₀ : Continuous δ₀) (hδ₁ : Continuous δ₁)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2)
    (hvanish : ∀ η > 0, ∃ K : Set U, IsCompact K ∧ ∀ u, u ∉ K → δ₁ u < η) :
    IsClosed (range (collarFun U w δ₀ δ₁ h₀ h₁)) := by
  rw [range_collarFun_eq_union]
  exact (isClosed_range_collarBottom U hδ₀ h₀).union (isClosed_range_collarTop U hw hδ₁ h₁ hvanish)

theorem isClosedEmbedding_collarFun [T2Space P] {w : ℝ} (hw : 0 < w) {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (hδ₀ : Continuous δ₀) (hδ₁ : Continuous δ₁)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2)
    (hvanish : ∀ η > 0, ∃ K : Set U, IsCompact K ∧ ∀ u, u ∉ K → δ₁ u < η) :
    IsClosedEmbedding (collarFun U w δ₀ δ₁ h₀ h₁) :=
  ⟨isEmbedding_collarFun U hδ₀ hδ₁ h₀ h₁,
    isClosed_range_collarFun U hw hδ₀ hδ₁ h₀ h₁ hvanish⟩

theorem frontier_range_collarFun [T2Space P] {w : ℝ} (hw : 0 < w) {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (hδ₀ : Continuous δ₀) (hδ₁ : Continuous δ₁)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2)
    (hvanish : ∀ η > 0, ∃ K : Set U, IsCompact K ∧ ∀ u, u ∉ K → δ₁ u < η) :
    frontier (range (collarFun U w δ₀ δ₁ h₀ h₁)) =
      collarFun U w δ₀ δ₁ h₀ h₁ '' (univ ×ˢ {⟨w, hw.le, le_rfl⟩}) := by
  have hcl := isClosed_range_collarFun U hw hδ₀ hδ₁ h₀ h₁ hvanish
  have hinj := (isEmbedding_collarFun U hδ₀ hδ₁ h₀ h₁).injective
  rw [frontier, hcl.closure_eq, interior_range_collarFun U hw hδ₀ hδ₁ h₀ h₁]
  ext z; constructor
  · rintro ⟨⟨⟨m, a⟩, rfl⟩, hni⟩
    have ha_eq : a = ⟨w, hw.le, le_rfl⟩ := Subtype.ext (le_antisymm a.property.2
      (by by_contra hlt; exact hni ⟨(m, a), ⟨trivial, lt_of_not_ge hlt⟩, rfl⟩))
    exact ⟨(m, a), ⟨trivial, ha_eq⟩, rfl⟩
  · rintro ⟨⟨m, a⟩, ⟨-, ha⟩, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    rintro ⟨⟨m', a'⟩, ⟨-, hlt⟩, heq⟩
    have ha' : a' = a := congrArg Prod.snd (hinj heq)
    rw [ha', ha] at hlt; exact lt_irrefl w hlt

end Poincare4D.A2G
