import H3YModelContract

/-! # H3YModelSvK — Two-open-set Seifert-van Kampen for simply connected sets (MODEL)
Proves `simplyConnected_of_union`: if open sets `W₁, W₂` are simply connected and
`W₁ ∩ W₂` is path-connected, then `W₁ ∪ W₂` is simply connected (via Lebesgue-number
subdivision). Used ONLY for the T2 B-active MODEL inhabitant. -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

private def pathLeft {X : Type*} [TopologicalSpace X] {a b c : X}
    (γ : Path a c) (r : unitInterval) (hr : γ r = b) : Path a b :=
  ⟨⟨fun t => γ (clamp01 (r.val * t.val)),
    γ.continuous.comp (continuous_clamp01.comp (continuous_const.mul continuous_subtype_val))⟩,
   by change γ (clamp01 (r.val * 0)) = a; rw [clamp01_of_nonpos (by simp), γ.source],
   by change γ (clamp01 (r.val * 1)) = b
      have : clamp01 (r.val * 1) = r := Subtype.ext (by rw [mul_one]; exact clamp01_of_mem r.property.1 r.property.2)
      rw [this, hr]⟩

private def pathRight {X : Type*} [TopologicalSpace X] {a b c : X}
    (γ : Path a c) (r : unitInterval) (hr : γ r = b) : Path b c :=
  ⟨⟨fun t => γ (clamp01 (r.val + (1 - r.val) * t.val)),
    γ.continuous.comp (continuous_clamp01.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩,
   by change γ (clamp01 (r.val + (1 - r.val) * 0)) = b
      have : clamp01 (r.val + (1 - r.val) * 0) = r := Subtype.ext (by simp [clamp01_of_mem r.property.1 r.property.2])
      rw [this, hr],
   by change γ (clamp01 (r.val + (1 - r.val) * 1)) = c
      rw [clamp01_of_ge_one (by linarith), γ.target]⟩

private theorem path_reparam_split {X : Type*} [TopologicalSpace X] {a b c : X}
    (γ : Path a c) (r : unitInterval) (hr : γ r = b) :
    γ.Homotopic ((pathLeft γ r hr).trans (pathRight γ r hr)) := by
  let g2 : unitInterval → ℝ := fun t =>
    if t.val ≤ 1 / 2 then r.val * (2 * t.val) else r.val + (1 - r.val) * (2 * t.val - 1)
  have hg2 : Continuous g2 := by
    apply Continuous.if_le (continuous_const.mul (continuous_const.mul continuous_subtype_val))
      (continuous_const.add (continuous_const.mul ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
      continuous_subtype_val continuous_const
    intro t ht; have ht' : t.val = 1 / 2 := ht; dsimp; rw [ht']; ring
  let F : unitInterval × unitInterval → X := fun st =>
    γ (clamp01 ((1 - st.1.val) * st.2.val + st.1.val * g2 st.2))
  have hF : Continuous F :=
    γ.continuous.comp (continuous_clamp01.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)).add
       ((continuous_subtype_val.comp continuous_fst).mul (hg2.comp continuous_snd))))
  refine mkPathHomotopy ⟨F, hF⟩ ?_ ?_ ?_ ?_
  · intro t; dsimp [F]
    have : clamp01 ((1 - (0 : ℝ)) * t.val + 0 * g2 t) = t := by
      apply Subtype.ext; simp [clamp01_of_mem t.property.1 t.property.2]
    rw [this]
  · intro t; dsimp [F, g2, Path.trans]
    by_cases ht : t.val ≤ 1 / 2
    · rw [if_pos ht]; simp only [sub_self, zero_mul, one_mul, zero_add, if_pos ht]
      change γ (clamp01 (r.val * (2 * t.val))) =
        (pathLeft γ r hr) (Set.projIcc 0 1 zero_le_one (2 * t.val))
      rw [Set.projIcc_of_mem zero_le_one ⟨by linarith [t.property.1], by linarith⟩]; rfl
    · rw [if_neg ht]; simp only [sub_self, zero_mul, one_mul, zero_add, if_neg ht]
      change γ (clamp01 (r.val + (1 - r.val) * (2 * t.val - 1))) =
        (pathRight γ r hr) (Set.projIcc 0 1 zero_le_one (2 * t.val - 1))
      rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.property.2]⟩]; rfl
  · intro s; dsimp [F, g2]; rw [if_pos (by norm_num)]
    have : clamp01 ((1 - s.val) * 0 + s.val * (r.val * (2 * 0))) = 0 := Subtype.ext (by simp [clamp01])
    rw [this, γ.source]
  · intro s; dsimp [F, g2]; rw [if_neg (by norm_num)]
    have : clamp01 ((1 - s.val) * 1 + s.val * (r.val + (1 - r.val) * (2 * 1 - 1))) = 1 := by
      apply Subtype.ext; ring_nf; simp [clamp01]
    rw [this, γ.target]

theorem simplyConnected_of_union {X : Type*} [TopologicalSpace X] {W₁ W₂ : Set X}
    (h₁ : IsOpen W₁) (h₂ : IsOpen W₂)
    (hS₁ : SimplyConnectedSet W₁) (hS₂ : SimplyConnectedSet W₂)
    (hI : IsPathConnected (W₁ ∩ W₂)) : SimplyConnectedSet (W₁ ∪ W₂) := by
  classical
  obtain ⟨x₀, hx₀, hjoinI⟩ := hI
  have hpc : IsPathConnected (W₁ ∪ W₂) := by
    refine ⟨x₀, Or.inl hx₀.1, fun y hy => ?_⟩
    rcases hy with hy1 | hy2
    · obtain ⟨p, hp⟩ := hS₁.1.joinedIn x₀ hx₀.1 y hy1; exact ⟨p, fun t => Or.inl (hp t)⟩
    · obtain ⟨p, hp⟩ := hS₂.1.joinedIn x₀ hx₀.2 y hy2; exact ⟨p, fun t => Or.inr (hp t)⟩
  refine ⟨hpc, fun x γ => ?_⟩
  let base : (W₁ ∪ W₂ : Set X) := ⟨x₀, Or.inl hx₀.1⟩
  suffices hbase : ∀ (α : Path base base), α.Homotopic (Path.refl base) by
    obtain ⟨p0, hp0⟩ := hpc.joinedIn x₀ (Or.inl hx₀.1) x.val x.property
    let p : Path base x := ⟨⟨fun t => ⟨p0 t, hp0 t⟩, p0.continuous.subtype_mk hp0⟩,
      Subtype.ext p0.source, Subtype.ext p0.target⟩
    have hloop := hbase ((p.trans γ).trans p.symm)
    have h1 : γ.Homotopic ((p.symm.trans ((p.trans γ).trans p.symm)).trans p) :=
      ((Path.Homotopic.refl_trans γ).symm.trans
        (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_refl γ).symm)).trans
      ((Path.Homotopic.hcomp (Path.Homotopic.symm_trans p).symm
        (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.symm_trans p).symm)).trans
      ((Path.Homotopic.trans_assoc p.symm p (γ.trans (p.symm.trans p))).trans
        ((Path.Homotopic.hcomp (Path.Homotopic.refl _)
          ((Path.Homotopic.trans_assoc p γ (p.symm.trans p)).symm.trans
            (Path.Homotopic.trans_assoc (p.trans γ) p.symm p).symm)).trans
          (Path.Homotopic.trans_assoc _ _ _).symm)))
    exact h1.trans ((Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) hloop)
      (Path.Homotopic.refl _)).trans
      ((Path.Homotopic.hcomp (Path.Homotopic.trans_refl _) (Path.Homotopic.refl _)).trans
        (Path.Homotopic.symm_trans p)))
  intro α
  let c : Bool → Set unitInterval := fun b =>
    (fun t : unitInterval => (α t).val) ⁻¹' (if b then W₂ else W₁)
  have hc_open : ∀ b, IsOpen (c b) := fun b => by
    cases b <;> exact (by assumption : IsOpen _).preimage (continuous_subtype_val.comp α.continuous)
  have hc_cov : (univ : Set unitInterval) ⊆ ⋃ b, c b := fun t _ => by
    rcases (α t).property with h | h
    · exact mem_iUnion.mpr ⟨false, h⟩
    · exact mem_iUnion.mpr ⟨true, h⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc_open hc_cov
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let N : ℕ := n + 1
  have hNpos : (0 : ℝ) < N := by positivity
  have hNlt : (1 : ℝ) / N < δ := by simpa [N] using hn
  let pt : ℕ → unitInterval := fun k => clamp01 ((k : ℝ) / N)
  have hpt : ∀ {k : ℕ}, k ≤ N → (pt k : ℝ) = (k : ℝ) / N := fun {k} hk =>
    clamp01_of_mem (by positivity) ((div_le_one hNpos).mpr (by exact_mod_cast hk))
  have hstep : ∀ k < N, ∃ b : Bool, ∀ t : unitInterval,
      (k : ℝ) / N ≤ t.val → t.val ≤ ((k + 1 : ℕ) : ℝ) / N →
      (α t).val ∈ (if b then W₂ else W₁) := by
    intro k hk; obtain ⟨b, hb⟩ := hleb (pt k) trivial
    refine ⟨b, fun t ht1 ht2 => hb ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hpt hk.le, abs_of_nonneg (by linarith)]
    calc t.val - (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N := by linarith
      _ = 1 / N := by push_cast; ring
      _ < δ := hNlt
  choose b hb using hstep
  have chosenPathEx : ∀ k ≤ N, ∃ p : Path base (α (pt k)),
      ((α (pt k)).val ∈ W₁ → ∀ t, (p t).val ∈ W₁) ∧
      ((α (pt k)).val ∈ W₂ → ∀ t, (p t).val ∈ W₂) := fun k _ => by
    by_cases h12 : (α (pt k)).val ∈ W₁ ∧ (α (pt k)).val ∈ W₂
    · obtain ⟨p0, hp0⟩ := hjoinI h12
      exact ⟨⟨⟨fun t => ⟨p0 t, Or.inl (hp0 t).1⟩, p0.continuous.subtype_mk (fun t => Or.inl (hp0 t).1)⟩,
        Subtype.ext p0.source, Subtype.ext p0.target⟩, fun _ t => (hp0 t).1, fun _ t => (hp0 t).2⟩
    · rcases (α (pt k)).property with h1 | h2
      · obtain ⟨p0, hp0⟩ := hS₁.1.joinedIn x₀ hx₀.1 (α (pt k)).val h1
        exact ⟨⟨⟨fun t => ⟨p0 t, Or.inl (hp0 t)⟩, p0.continuous.subtype_mk (fun t => Or.inl (hp0 t))⟩,
          Subtype.ext p0.source, Subtype.ext p0.target⟩, fun _ t => hp0 t, fun h2 => (h12 ⟨h1, h2⟩).elim⟩
      · obtain ⟨p0, hp0⟩ := hS₂.1.joinedIn x₀ hx₀.2 (α (pt k)).val h2
        exact ⟨⟨⟨fun t => ⟨p0 t, Or.inr (hp0 t)⟩, p0.continuous.subtype_mk (fun t => Or.inr (hp0 t))⟩,
          Subtype.ext p0.source, Subtype.ext p0.target⟩, fun h1 => (h12 ⟨h1, h2⟩).elim, fun _ t => hp0 t⟩
  choose chP hchP using chosenPathEx
  let pref : ∀ k ≤ N, Path base (α (pt k)) := fun k hk =>
    ⟨⟨fun t => α (clamp01 ((k : ℝ) / N * t.val)),
      α.continuous.comp (continuous_clamp01.comp (continuous_const.mul continuous_subtype_val))⟩,
      by change α (clamp01 ((k : ℝ) / N * 0)) = base; rw [clamp01_of_nonpos (by simp), α.source],
      by change α (clamp01 ((k : ℝ) / N * 1)) = α (pt k); rw [mul_one]⟩
  have hind : ∀ k (hk : k ≤ N), (pref k hk).Homotopic (chP k hk) := by
    intro k; induction k with
    | zero =>
      intro hk
      have hpt0 : pt 0 = 0 := Subtype.ext (by simp [pt, clamp01])
      have h0in : (α (pt 0)).val ∈ W₁ := by rw [hpt0, α.source]; exact hx₀.1
      refine homotopic_in_sub subset_union_left hS₁ (fun t => ?_) ((hchP 0 hk).1 h0in)
      change (α (clamp01 (((0 : ℕ) : ℝ) / N * t.val))).val ∈ W₁
      rw [clamp01_of_nonpos (by simp), α.source]; exact hx₀.1
    | succ k ih =>
      intro hk1
      have hk : k < N := hk1
      let r : unitInterval := clamp01 ((k : ℝ) / (k + 1 : ℕ))
      have hr_val : r.val = (k : ℝ) / (k + 1 : ℕ) :=
        clamp01_of_mem (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_succ k))
      have hpre_r : pref (k + 1) hk1 r = α (pt k) := by
        change α (clamp01 (((k + 1 : ℕ) : ℝ) / N * r.val)) = α (pt k)
        congr 1; apply Subtype.ext; rw [hr_val, hpt hk.le]
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have : ((k + 1 : ℕ) : ℝ) / N * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = (k : ℝ) / N := by field_simp [hkpos]
        rw [this]; exact clamp01_of_mem (by positivity) ((div_le_one hNpos).mpr (by exact_mod_cast hk.le))
      have hsplit := path_reparam_split (pref (k + 1) hk1) r hpre_r
      have hleft_eq : pathLeft (pref (k + 1) hk1) r hpre_r = pref k hk.le := by
        ext t; change (α _).val = (α _).val; congr 2; apply Subtype.ext
        have hrt : (clamp01 (r.val * t.val) : ℝ) = r.val * t.val :=
          clamp01_of_mem (mul_nonneg r.property.1 t.property.1) (mul_le_one₀ r.property.2 t.property.1 t.property.2)
        rw [hrt, hr_val]; have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        congr 1; field_simp [hkpos]
      let sub : Path (α (pt k)) (α (pt (k + 1))) := pathRight (pref (k + 1) hk1) r hpre_r
      have hsub_in : ∀ t, (sub t).val ∈ (if b k hk then W₂ else W₁) := fun t => by
        have h1 : (clamp01 (r.val + (1 - r.val) * t.val) : ℝ) = r.val + (1 - r.val) * t.val :=
          clamp01_of_mem (by nlinarith [r.property.1, r.property.2, t.property.1]) (by nlinarith [r.property.1, r.property.2, t.property.2])
        have h2 : (clamp01 (((k + 1 : ℕ) : ℝ) / N * (r.val + (1 - r.val) * t.val)) : ℝ) =
            ((k + 1 : ℕ) : ℝ) / N * (r.val + (1 - r.val) * t.val) :=
          clamp01_of_mem (mul_nonneg (by positivity) (by nlinarith [r.property.1, r.property.2, t.property.1]))
            (mul_le_one₀ ((div_le_one hNpos).mpr (by exact_mod_cast hk1)) (by nlinarith [r.property.1, r.property.2, t.property.1]) (by nlinarith [r.property.1, r.property.2, t.property.2]))
        have hval : (clamp01 (((k + 1 : ℕ) : ℝ) / N * (clamp01 (r.val + (1 - r.val) * t.val) : ℝ)) : ℝ) =
            (k : ℝ) / N + t.val / N := by
          rw [h1, h2, hr_val]; have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hkpos]; push_cast; ring
        apply hb k hk
        · change (k : ℝ) / N ≤ _; rw [hval]; linarith [div_nonneg t.property.1 hNpos.le]
        · change _ ≤ ((k + 1 : ℕ) : ℝ) / N; rw [hval]; push_cast; rw [add_div]
          linarith [div_le_div_of_nonneg_right t.property.2 hNpos.le]
      have hcomb : ((chP k hk.le).trans sub).Homotopic (chP (k + 1) hk1) := by
        cases hbk : b k hk
        · simp only [hbk, Bool.false_eq_true, ↓reduceIte] at hsub_in
          have hk_in : (α (pt k)).val ∈ W₁ := by simpa [sub.source] using hsub_in 0
          have hk1_in : (α (pt (k + 1))).val ∈ W₁ := by simpa [sub.target] using hsub_in 1
          refine homotopic_in_sub subset_union_left hS₁ (fun t => ?_) ((hchP (k + 1) hk1).1 hk1_in)
          dsimp [Path.trans]; split_ifs
          · exact (hchP k hk.le).1 hk_in _
          · exact hsub_in _
        · simp only [hbk, ↓reduceIte] at hsub_in
          have hk_in : (α (pt k)).val ∈ W₂ := by simpa [sub.source] using hsub_in 0
          have hk1_in : (α (pt (k + 1))).val ∈ W₂ := by simpa [sub.target] using hsub_in 1
          refine homotopic_in_sub subset_union_right hS₂ (fun t => ?_) ((hchP (k + 1) hk1).2 hk1_in)
          dsimp [Path.trans]; split_ifs
          · exact (hchP k hk.le).2 hk_in _
          · exact hsub_in _
      have h1 : (pref (k + 1) hk1).Homotopic ((pref k hk.le).trans sub) := by simpa [hleft_eq] using hsplit
      exact h1.trans ((Path.Homotopic.hcomp (ih hk.le) (Path.Homotopic.refl _)).trans hcomb)
  have hfin := hind N le_rfl
  have hptN : pt N = 1 := Subtype.ext (by change (pt N : ℝ) = 1; rw [hpt le_rfl, div_self hNpos.ne'])
  have hprefN : pref N le_rfl = α.cast rfl (by rw [hptN, α.target]) := by
    ext t; change (α _).val = (α t).val; congr 2; apply Subtype.ext
    rw [div_self hNpos.ne', one_mul]; exact clamp01_of_mem t.property.1 t.property.2
  have hNin : (α (pt N)).val ∈ W₁ := by rw [hptN, α.target]; exact hx₀.1
  have hlast : ((chP N le_rfl).cast rfl (by rw [hptN, α.target])).Homotopic (Path.refl base) :=
    homotopic_in_sub subset_union_left hS₁ (fun t => (hchP N le_rfl).1 hNin t) (fun _ => hx₀.1)
  have hcast : α.Homotopic ((chP N le_rfl).cast rfl (by rw [hptN, α.target])) := by
    have hfin' : (α.cast rfl (by rw [hptN, α.target])).Homotopic (chP N le_rfl) := by rwa [← hprefN]
    rcases hfin' with ⟨F⟩
    exact mkPathHomotopy ⟨fun st => F st, F.continuous⟩ (fun t => F.map_zero_left t)
      (fun t => F.map_one_left t)
      (fun s => (F.prop' s 0 (Or.inl rfl)).trans α.source)
      (fun s => (F.prop' s 1 (Or.inr rfl)).trans α.target)
  exact hcast.trans hlast

#print axioms simplyConnected_of_union
end Poincare4D.H3Y.Model
