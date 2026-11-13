import HA3Flow

/-!
# HA3Collar — PROVED: the level-field supplier gives the compact level collars

`hcCompactLevelCollarsTarget_of_levelField : ha_levelFieldTarget U → hcCompactLevelCollarsTarget U`.

One field `V` (`dρ(V) = 1` near `K`, tangent to the ends) gives all three maps:
`fflow = Φ^V`, `bflow (p,t) = Φ^V ((p,t), ρ(p,0) − ρ(p,t))`, `tflow (u,t) = Φ^V ((u,1−t), ρ(u,1) − ρ(u,1−t))`.
Injectivity of the two boundary collars needs NO inverse function theorem: if two collar points
agree, their base points lie on one flow line, on which `ρ` and the end clock have the same
values, and the clock is strictly monotone along the flow.
The field supplier itself (`ha_levelFieldTarget`) is NOT proved here.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## The reduction -/

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem ha_mem_interiorStratum {w : W U} (h0 : haHeight U w ≠ 0) (h1 : haHeight U w ≠ 1) :
    w ∈ interiorStratum U := by
  change w ∈ (range (bottom (U : Set P)) ∪ range (top (U : Set P)))ᶜ
  rw [ha_range_bottom, ha_range_top]
  exact fun h => h.elim h0 h1

/-- **PROVED.** A level field gives the compact level collars (supplier 1 of HA0a). -/
theorem hcCompactLevelCollarsTarget_of_levelField (h : ha_levelFieldTarget U) :
    hcCompactLevelCollarsTarget U := by
  intro X N K hK hKlevel
  obtain ⟨D⟩ := h X N K hK hKlevel
  obtain ⟨R0, hR0, hKR0, ε0, hε0, F, hF, hF0, hstrata, hcurve, hgrp⟩ :=
    hc_uniform_capped_flow D.V D.smooth D.tangent D.compact K hK
  have hFc : ContinuousOn F (R0 ×ˢ Ioo (-ε0) ε0) := hF.continuousOn
  have hρd : ∀ w : W U, MDifferentiableAt nativeModel 𝓘(ℝ) N.ρ w :=
    fun w => N.smooth.mdifferentiableAt (by simp)
  have hcb : IsClosed (range (bottom (U : Set P))) := by
    rw [ha_range_bottom]
    exact isClosed_eq haHeight_smooth.continuous continuous_const
  have hct : IsClosed (range (top (U : Set P))) := by
    rw [ha_range_top]
    exact isClosed_eq haHeight_smooth.continuous continuous_const
  have hKb : IsCompact (K ∩ range (bottom (U : Set P))) := hK.inter_right hcb
  have hKt : IsCompact (K ∩ range (top (U : Set P))) := hK.inter_right hct
  -- uniform staying times
  obtain ⟨R1, hR1, hKR1, hR10, ε1, hε1, hε10, hst1⟩ :=
    ha_stay hR0 hFc hF0 hε0 hK hKR0 D.N0_open D.K_sub
  obtain ⟨R2, hR2, hKR2, -, ε2, hε2, -, hst2⟩ :=
    ha_stay hR0 hFc hF0 hε0 hKb (inter_subset_left.trans hKR0) (D.Nb_open.inter D.N0_open)
      (fun w hw => ⟨D.Kb_sub hw, D.K_sub hw.1⟩)
  obtain ⟨R3, hR3, hKR3, -, ε3, hε3, -, hst3⟩ :=
    ha_stay hR0 hFc hF0 hε0 hKt (inter_subset_left.trans hKR0) (D.Nt_open.inter D.N0_open)
      (fun w hw => ⟨D.Kt_sub hw, D.K_sub hw.1⟩)
  -- the level law wherever the flow stays in `N0`
  have hlevel : ∀ (A : Set (W U)) (e : ℝ), (∀ w ∈ A, ∀ s ∈ Ioo (-e) e, F (w, s) ∈ D.N0) →
      ∀ w ∈ A, ∀ s ∈ Ioo (-e) e, N.ρ (F (w, s)) = N.ρ w + s := by
    intro A e hA w hw s hs
    have := ha_flow_affine (hcurve w) N.ρ (A := D.N0) (ε := e) (r := 1) (fun y _ => hρd y)
      (hA w hw) D.rate s hs
    simpa [hF0] using this
  have hlevel1 := hlevel R1 ε1 hst1
  have hlevel2 := hlevel R2 ε2 (fun w hw s hs => (hst2 w hw s hs).2)
  have hlevel3 := hlevel R3 ε3 (fun w hw s hs => (hst3 w hw s hs).2)
  have hQb : ContMDiff nativeModel 𝓘(ℝ) ∞ (haQb N) :=
    N.smooth.comp (ha_bottom_smooth.comp haPi_smooth)
  have hmono2 : ∀ w ∈ R2, StrictMonoOn (fun s => haQb N (F (w, s))) (Ioo (-ε2) ε2) :=
    fun w hw => ha_flow_strictMono (hcurve w) (haQb N) (A := D.Nb)
      (fun y _ => hQb.mdifferentiableAt (by simp)) (fun s hs => (hst2 w hw s hs).1) D.b_clock
  have hmono3 : ∀ w ∈ R3, StrictMonoOn (fun s => haQt N (F (w, s))) (Ioo (-ε3) ε3) :=
    fun w hw => ha_flow_strictMono (hcurve w) (haQt N) (A := D.Nt)
      (fun y hy => haQt_mdifferentiableAt N y (D.t_inU y hy))
      (fun s hs => (hst3 w hw s hs).1) D.t_clock
  set η0 : ℝ := min ε1 (min (ε2 / 2) (ε3 / 2)) with hη0
  have hη0pos : 0 < η0 := lt_min hε1 (lt_min (half_pos hε2) (half_pos hε3))
  have hη01 : η0 ≤ ε1 := min_le_left _ _
  have hη02 : η0 ≤ ε2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη03 : η0 ≤ ε3 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- product neighbourhoods of the two ends
  have hbd : Continuous (fun x : W U × ℝ => haIb U (haPi U x.1, haHeight U x.1 + x.2)) :=
    haIb_continuous.comp ((haPi_smooth.continuous.comp continuous_fst).prodMk
      ((haHeight_smooth.continuous.comp continuous_fst).add continuous_snd))
  have hTb : IsOpen {x : W U × ℝ | haIb U (haPi U x.1, haHeight U x.1 + x.2) ∈ R1 ∩ R2 ∧
      |haQb N x.1 - N.ρ (haIb U (haPi U x.1, haHeight U x.1 + x.2))| < η0} :=
    ((hR1.inter hR2).preimage hbd).inter (isOpen_lt
      (((hQb.continuous.comp continuous_fst).sub (N.smooth.continuous.comp hbd)).abs)
      continuous_const)
  obtain ⟨Ob, vb, hOb, hvb, hKOb, h0vb, hOvb⟩ := generalized_tube_lemma hKb
    (isCompact_singleton (x := (0 : ℝ))) hTb (by
      rintro ⟨w, s⟩ ⟨hw, hs⟩
      rw [mem_singleton_iff] at hs
      subst hs
      obtain ⟨p, rfl⟩ := hw.2
      have hib : haIb U (haPi U (bottom (U : Set P) p), haHeight U (bottom (U : Set P) p) + 0) =
          bottom (U : Set P) p := by
        rw [add_zero]; exact haIb_zero p
      change haIb U (haPi U (bottom (U : Set P) p), haHeight U (bottom (U : Set P) p) + 0) ∈ R1 ∩ R2 ∧
        |haQb N (bottom (U : Set P) p) - N.ρ (haIb U (haPi U (bottom (U : Set P) p),
          haHeight U (bottom (U : Set P) p) + 0))| < η0
      rw [hib]
      refine ⟨⟨hKR1 hw.1, hKR2 hw⟩, ?_⟩
      change |N.ρ (bottom (U : Set P) p) - N.ρ (bottom (U : Set P) p)| < η0
      rw [sub_self, abs_zero]; exact hη0pos)
  obtain ⟨ηb, hηb, hballb⟩ := Metric.isOpen_iff.mp hvb 0 (h0vb rfl)
  have hTt : IsOpen {x : W U × ℝ | haTd U x ∈ R1 ∩ R3 ∧ |N.ρ x.1 - N.ρ (haTd U x)| < η0} :=
    ((hR1.inter hR3).preimage haTd_continuous).inter (isOpen_lt
      (((N.smooth.continuous.comp continuous_fst).sub
        (N.smooth.continuous.comp haTd_continuous)).abs) continuous_const)
  obtain ⟨Ot, vt, hOt, hvt, hKOt, h0vt, hOvt⟩ := generalized_tube_lemma hKt
    (isCompact_singleton (x := (0 : ℝ))) hTt (by
      rintro ⟨w, s⟩ ⟨hw, hs⟩
      rw [mem_singleton_iff] at hs
      subst hs
      obtain ⟨u, rfl⟩ := hw.2
      change haTd U (top (U : Set P) u, 0) ∈ R1 ∩ R3 ∧
        |N.ρ (top (U : Set P) u) - N.ρ (haTd U (top (U : Set P) u, 0))| < η0
      rw [haTd_top u le_rfl, haIt_zero]
      exact ⟨⟨hKR1 hw.1, hKR3 hw⟩, by rw [sub_self, abs_zero]; exact hη0pos⟩)
  obtain ⟨ηt, hηt, hballt⟩ := Metric.isOpen_iff.mp hvt 0 (h0vt rfl)
  set η : ℝ := min η0 (min ηb (min ηt (1 / 2))) with hη
  have hηpos : 0 < η := lt_min hη0pos (lt_min hηb (lt_min hηt (by norm_num)))
  have hηη0 : η ≤ η0 := min_le_left _ _
  have hηb' : η ≤ ηb := (min_le_right _ _).trans (min_le_left _ _)
  have hηt' : η ≤ ηt := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηhalf : η ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmemball : ∀ {δ t : ℝ}, η ≤ δ → t ∈ Ico 0 η → t ∈ ball (0 : ℝ) δ := by
    intro δ t hδ ht
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_lt_of_le ht.2 hδ
  let R : Set (W U) := R1 ∩ ({w | haHeight U w ≠ 0} ∪ Ob) ∩ ({w | haHeight U w ≠ 1} ∪ Ot)
  have hRopen : IsOpen R :=
    (hR1.inter ((isOpen_ne_fun haHeight_smooth.continuous continuous_const).union hOb)).inter
      ((isOpen_ne_fun haHeight_smooth.continuous continuous_const).union hOt)
  have hKR : K ⊆ R := by
    intro w hw
    refine ⟨⟨hKR1 hw, ?_⟩, ?_⟩
    · by_cases h0 : haHeight U w = 0
      · exact Or.inr (hKOb ⟨hw, by rw [ha_range_bottom]; exact h0⟩)
      · exact Or.inl h0
    · by_cases h1 : haHeight U w = 1
      · exact Or.inr (hKOt ⟨hw, by rw [ha_range_top]; exact h1⟩)
      · exact Or.inl h1
  -- the base point and the shift of a boundary collar point
  have hb : ∀ p : P, bottom (U : Set P) p ∈ R → ∀ t ∈ Ico 0 η, haIb U (p, t) ∈ R1 ∩ R2 ∧
      |N.ρ (bottom (U : Set P) p) - N.ρ (haIb U (p, t))| < η0 := by
    intro p hp t ht
    have hpO : bottom (U : Set P) p ∈ Ob := hp.1.2.resolve_left (fun h => h rfl)
    have h1 : haIb U (p, 0 + t) ∈ R1 ∩ R2 ∧
        |N.ρ (bottom (U : Set P) p) - N.ρ (haIb U (p, 0 + t))| < η0 :=
      hOvb (mk_mem_prod hpO (hballb (hmemball hηb' ht)))
    rwa [zero_add] at h1
  have ht : ∀ u : U, top (U : Set P) u ∈ R → ∀ t ∈ Ico 0 η, haIt U (u, t) ∈ R1 ∩ R3 ∧
      |N.ρ (top (U : Set P) u) - N.ρ (haIt U (u, t))| < η0 := by
    intro u hu t ht
    have huO : top (U : Set P) u ∈ Ot := hu.2.resolve_left (fun h => h rfl)
    have h1 : haTd U (top (U : Set P) u, t) ∈ R1 ∩ R3 ∧
        |N.ρ (top (U : Set P) u) - N.ρ (haTd U (top (U : Set P) u, t))| < η0 :=
      hOvt (mk_mem_prod huO (hballt (hmemball hηt' ht)))
    rwa [haTd_top u ht.1] at h1
  have hIoo : ∀ {a e : ℝ}, |a| < η0 → η0 ≤ e → a ∈ Ioo (-e) e := by
    intro a e ha he
    have := abs_lt.mp ha
    exact ⟨by linarith, by linarith⟩
  have hQt : ∀ q : U × ℝ, haQt N (haIt U q) = N.ρ (top (U : Set P) q.1) := by
    intro q
    unfold haQt
    split_ifs with hU
    · rfl
    · exact absurd q.1.2 hU
  refine ⟨R, hRopen, hKR, η, hηpos, ⟨{
    fflow := F
    fflow_smooth := hF.mono (prod_mono (fun w hw => hR10 hw.1.1)
      (Ioo_subset_Ioo (by linarith) (by linarith)))
    fflow_zero := fun w _ => hF0 w
    fflow_level := fun w hw s hs => hlevel1 w hw.1.1 s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    fflow_strata := fun w _ s _ e => hstrata w s e
    bflow := fun q => F (haIb U q, N.ρ (bottom (U : Set P) q.1) - N.ρ (haIb U q))
    bflow_smooth := ?_, bflow_zero := ?_, bflow_level := ?_, bflow_off := ?_, bflow_inj := ?_
    tflow := fun q => F (haIt U q, N.ρ (top (U : Set P) q.1) - N.ρ (haIt U q))
    tflow_smooth := ?_, tflow_zero := ?_, tflow_level := ?_, tflow_off := ?_, tflow_inj := ?_ }⟩⟩
  · have hg : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) (nativeModel.prod 𝓘(ℝ)) ∞
        (fun q : P × ℝ => (haIb U q, N.ρ (bottom (U : Set P) q.1) - N.ρ (haIb U q)))
        (univ ×ˢ Ico 0 (1 / 2)) :=
      haIb_smooth.prodMk (((N.smooth.comp (ha_bottom_smooth.comp contMDiff_fst)).contMDiffOn).sub
        (N.smooth.comp_contMDiffOn haIb_smooth))
    exact hF.comp (hg.mono (prod_mono (subset_univ _)
      (Ico_subset_Ico_right hηhalf))) (fun q hq =>
        ⟨hR10 (hb q.1 hq.1 q.2 hq.2).1.1, hIoo (hb q.1 hq.1 q.2 hq.2).2 (hη01.trans hε10)⟩)
  · intro p _
    change F (haIb U (p, 0), N.ρ (bottom (U : Set P) p) - N.ρ (haIb U (p, 0))) = _
    rw [haIb_zero, sub_self, hF0]
  · intro p hp t ht'
    have h := hb p hp t ht'
    have := hlevel1 _ h.1.1 _ (hIoo h.2 hη01)
    change N.ρ (F (haIb U (p, t), N.ρ (bottom (U : Set P) p) - N.ρ (haIb U (p, t)))) = _
    rw [this]; ring
  · intro p hp t ht'
    have hh : haHeight U (haIb U (p, t)) = t :=
      haHeight_haIb (p, t) ht'.1.le (ht'.2.le.trans hηhalf)
    change F (haIb U (p, t), _) ∈ (range (bottom (U : Set P)) ∪ range (top (U : Set P)))ᶜ
    rintro (h | h)
    · have := (hstrata _ _ Side.bottom).mp h
      rw [show sideSet U Side.bottom = range (bottom (U : Set P)) from rfl, ha_range_bottom] at this
      rw [mem_ofPred_eq, hh] at this
      linarith [ht'.1]
    · have := (hstrata _ _ Side.top).mp h
      rw [show sideSet U Side.top = range (top (U : Set P)) from rfl, ha_range_top] at this
      rw [mem_ofPred_eq, hh] at this
      linarith [ht'.2, hηhalf]
  · rintro ⟨p, t⟩ hx ⟨p', t'⟩ hy heq
    have h1 := hb p hx.1 t hx.2
    have h2 := hb p' hy.1 t' hy.2
    have hi : haIb U (p, t) = haIb U (p', t') :=
      ha_collar_inj_kernel hF0 hgrp N.ρ (haQb N) hlevel2 hmono2 h1.1.2
        (lt_of_lt_of_le h1.2 hη02) (lt_of_lt_of_le h2.2 hη02)
        (by change N.ρ (bottom (U : Set P) p) = _; ring)
        (by change N.ρ (bottom (U : Set P) p') = _; ring) heq
    have hp : p = p' := congrArg (haPi U) hi
    have htt : t = t' := by
      have := congrArg (haHeight U) hi
      rwa [haHeight_haIb (p, t) hx.2.1 (hx.2.2.le.trans hηhalf),
        haHeight_haIb (p', t') hy.2.1 (hy.2.2.le.trans hηhalf)] at this
    rw [hp, htt]
  · have hg : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) (nativeModel.prod 𝓘(ℝ)) ∞
        (fun q : U × ℝ => (haIt U q, N.ρ (top (U : Set P) q.1) - N.ρ (haIt U q)))
        (univ ×ˢ Icc 0 1) :=
      haIt_smooth.prodMk (((N.smooth.comp (ha_top_smooth.comp contMDiff_fst)).contMDiffOn).sub
        (N.smooth.comp_contMDiffOn haIt_smooth))
    exact hF.comp (hg.mono (prod_mono (subset_univ _)
      (fun t ht' => ⟨ht'.1, by linarith [ht'.2, hηhalf]⟩))) (fun q hq =>
        ⟨hR10 (ht q.1 hq.1 q.2 hq.2).1.1, hIoo (ht q.1 hq.1 q.2 hq.2).2 (hη01.trans hε10)⟩)
  · intro u _
    change F (haIt U (u, 0), N.ρ (top (U : Set P) u) - N.ρ (haIt U (u, 0))) = _
    rw [haIt_zero, sub_self, hF0]
  · intro u hu t ht'
    have h := ht u hu t ht'
    have := hlevel1 _ h.1.1 _ (hIoo h.2 hη01)
    change N.ρ (F (haIt U (u, t), N.ρ (top (U : Set P) u) - N.ρ (haIt U (u, t)))) = _
    rw [this]; ring
  · intro u hu t ht'
    have hh : haHeight U (haIt U (u, t)) = 1 - t :=
      haHeight_haIt (u, t) ht'.1.le (by linarith [ht'.2, hηhalf])
    change F (haIt U (u, t), _) ∈ (range (bottom (U : Set P)) ∪ range (top (U : Set P)))ᶜ
    rintro (h | h)
    · have := (hstrata _ _ Side.bottom).mp h
      rw [show sideSet U Side.bottom = range (bottom (U : Set P)) from rfl, ha_range_bottom] at this
      rw [mem_ofPred_eq, hh] at this
      linarith [ht'.2, hηhalf]
    · have := (hstrata _ _ Side.top).mp h
      rw [show sideSet U Side.top = range (top (U : Set P)) from rfl, ha_range_top] at this
      rw [mem_ofPred_eq, hh] at this
      linarith [ht'.1]
  · rintro ⟨u, t⟩ hx ⟨u', t'⟩ hy heq
    have h1 := ht u hx.1 t hx.2
    have h2 := ht u' hy.1 t' hy.2
    have hi : haIt U (u, t) = haIt U (u', t') :=
      ha_collar_inj_kernel hF0 hgrp N.ρ (haQt N) hlevel3 hmono3 h1.1.2
        (lt_of_lt_of_le h1.2 hη03) (lt_of_lt_of_le h2.2 hη03)
        (by rw [hQt]; ring) (by rw [hQt]; ring) heq
    have hp : u = u' := Subtype.ext (congrArg (haPi U) hi)
    have htt : t = t' := by
      have := congrArg (haHeight U) hi
      rw [haHeight_haIt (u, t) hx.2.1 (by linarith [hx.2.2, hηhalf]),
        haHeight_haIt (u', t') hy.2.1 (by linarith [hy.2.2, hηhalf])] at this
      linarith
    rw [hp, htt]

end Poincare4D.H1.Handle
