import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColorExclusive5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Retain the critical-free half-open band below a merging one-handle,
as well as the marked color's lower height bound. These facts allow actual
clopen incidence to be transported under downward critical reordering. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

open private not_isCriticalPt_of_mem_morse_chart_ne from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabCoreAttachment5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

/-- No point lying below the marked minimum can enter the color by
extending over larger sublevels. -/
theorem w2_color_lower_bound_of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a b c : ℝ}
    {C : Set (w2SlabSublevel S n R a)} {E : Set (w2SlabSublevel S n R b)}
    (hca : c ≤ a) (hCE : W2ColorExtends C E)
    (hC : ∀ x : w2SlabSublevel S n R a, x ∈ C → c ≤ S.F_self x.1) :
    ∀ x : w2SlabSublevel S n R b, x ∈ E → c ≤ S.F_self x.1 := by
  intro x hx
  by_contra! hn
  have hxa : x.1 ∈ w2SlabSublevel S n R a := ⟨x.2.1,hn.le.trans hca⟩
  exact (not_le_of_gt hn) (hC ⟨x.1,hxa⟩ ((hCE x.1 hxa x.2).mp hx))

def W2MergingCoreExclusiveGap5D (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) (a b : ℝ) (minPt : CappedInterior U) (C : Set (w2SlabSublevel S n R a)) : Prop :=
  ∃ (v ε : ℝ) (p : CappedInterior U) (e : unitDisk 1 → CappedInterior U),
    a ≤ v - ε ∧ 0 < ε ∧ v < b ∧
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ (S.critIdx p).1 = 1 ∧
    S.F_self p.1 = v ∧ e ⟨0,Metric.mem_closedBall_self zero_le_one⟩ = p ∧
    Topology.IsEmbedding e ∧
    (∀ u, (e u).1 ∈ slabWindow S n R ∧ S.F_self (e u).1 = v - ε * ‖u.1‖ ^ 2) ∧
    (∀ q : CappedInterior U, q.1 ∈ slabWindow S n R →
      v-ε ≤ S.F_self q.1 → S.F_self q.1 < v → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q) ∧
    ∃ E : Set (w2SlabSublevel S n R (v - ε)),
      IsClopen E ∧ W2ColorExtends C E ∧
      W2OnlyMinInColor S n R (v-ε) minPt E ∧
      ∃ (u w : unitDisk 1) (hu : (e u).1 ∈ w2SlabSublevel S n R (v-ε))
        (hw : (e w).1 ∈ w2SlabSublevel S n R (v-ε)),
        (⟨(e u).1,hu⟩ : w2SlabSublevel S n R (v-ε)) ∈ E ∧
        (⟨(e w).1,hw⟩ : w2SlabSublevel S n R (v-ε)) ∉ E ∧
        ‖u.1‖ = 1 ∧ ‖w.1‖ = 1


/-- Exclusivity belongs to the detected lower color and survives
prepending any earlier extension. -/
theorem W2MergingCoreExclusiveGap5D.of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a a' b : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2SlabSublevel S n R a)} {C' : Set (w2SlabSublevel S n R a')}
    (haa' : a ≤ a') (hCC' : W2ColorExtends C C')
    (H : W2MergingCoreExclusiveGap5D S n R a' b minPt C') :
    W2MergingCoreExclusiveGap5D S n R a b minPt C := by
  obtain ⟨v,ε,p,e,ha,hε,hv,hp,hi,hF,hcenter,hemb,hcore,hGap,E,hE,hC'E,hOnly,hends⟩ := H
  exact ⟨v,ε,p,e,haa'.trans ha,hε,hv,hp,hi,hF,hcenter,hemb,hcore,hGap,
    E,hE,hCC'.trans (w2SlabSublevel_mono S n R haa') hC'E,hOnly,hends⟩

theorem W2MergingCoreExclusiveGap5D.mono_upper
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a b b' : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2SlabSublevel S n R a)}
    (hbb' : b ≤ b') (H : W2MergingCoreExclusiveGap5D S n R a b minPt C) :
    W2MergingCoreExclusiveGap5D S n R a b' minPt C := by
  obtain ⟨v,ε,p,e,ha,hε,hv,hrest⟩ := H
  exact ⟨v,ε,p,e,ha,hε,hv.trans_le hbb',hrest⟩

/-- At any critical level either the original marked-minimum color
extends with exclusivity, or a merging index-one core is detected with
the same exclusivity on its lower attaching sublevel. -/
theorem w2_extend_color_only_min_or_merging_singleLevel_gap
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    (k : Fin 6) {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
      q.1 ∈ slabWindow S n R → a ≤ S.F_self q.1 → S.F_self q.1 ≤ b → S.F_self q.1 = v)
    (hne : ∃ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ S.F_self q.1 = v)
    (p : CappedInterior U) (C : Set (w2SlabSublevel S n R a))
    (hC : IsClopen C) (hOnly : W2OnlyMinInColor S n R a p C) :
    (∃ F : Set (w2SlabSublevel S n R b), IsClopen F ∧ W2ColorExtends C F ∧
      W2OnlyMinInColor S n R b p F) ∨ W2MergingCoreExclusiveGap5D S n R a b p C := by
  by_cases hk : k.1 = 0
  · have hband : v ∈ Set.Ioo (-(1/4:ℝ)) (1/4) := by simpa [hk] using hv_band
    exact Or.inl (w2_extend_zeroLevel_color_only_min S heven hband ha hav hvb hb hsingle hne p C hC hOnly)
  · have hno : ∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        (S.critIdx q).1 = 0 → q.1 ∈ w2SlabSublevel S n R b → S.F_self q.1 ≤ a := by
      intro q hq hqi hqb
      by_contra hn
      have hv := hsingle q hq hqb.1 (lt_of_not_ge hn).le hqb.2
      have hh := S.self_indexed q hq
      rw [hv,hqi] at hh
      have hki : (1:ℝ) ≤ (k.1:ℝ) := by exact_mod_cast (show 1 ≤ k.1 by omega)
      norm_num at hh
      linarith [hv_band.1,hh.2]
    rcases w2_extend_slab_color_or_merging_singleLevel S heven k hv_band ha hav hvb hb hsingle hne C hC
      with hExt | hM
    · obtain ⟨F,hF,hCF⟩ := hExt
      exact Or.inl ⟨F,hF,hCF,hOnly.of_no_new hCF hno⟩
    · obtain ⟨v',ε,q,e,ha',hε,hv',hq,hi,hF,hcenter,hemb,hcore,E,hE,hCE,hends⟩ := hM
      have hOnly' : W2OnlyMinInColor S n R (v'-ε) p E :=
        hOnly.of_no_new hCE (fun q hq hqi hqE => hno q hq hqi
          ⟨hqE.1,hqE.2.trans (by linarith)⟩)
      have hqK : q.1 ∈ slabWindow S n R := by
        rw [← hcenter]
        exact (hcore _).1
      have hv'v : v' = v := by
        have H := hsingle q hq hqK (by rw [hF]; linarith) (by rw [hF]; exact hv'.le)
        exact hF.symm.trans H
      have hGap (r : CappedInterior U) (hrK : r.1 ∈ slabWindow S n R)
          (hrlo : v'-ε ≤ S.F_self r.1) (hrhi : S.F_self r.1 < v')
          (hr : IsCriticalPt 5 (S.F_self ∘ Subtype.val) r) : False := by
        have H := hsingle r hr hrK (ha'.trans hrlo) (hrhi.le.trans hv'.le)
        linarith
      exact Or.inr ⟨v',ε,q,e,ha',hε,hv',hq,hi,hF,hcenter,hemb,hcore,hGap,E,hE,hCE,hOnly',hends⟩

theorem w2_sweep_only_min_or_merging_core_gap
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg_a : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ a)
    (hreg_b : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ b)
    (minPt : CappedInterior U) (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C)
    (hOnly : W2OnlyMinInColor S n R a minPt C) :
    (∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2OnlyMinInColor S n R b minPt E) ∨
      W2MergingCoreExclusiveGap5D S n R a b minPt C := by
  classical
  let Q (a : ℝ) (C : Set (w2SlabSublevel S n R a)) : Prop :=
    (∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2OnlyMinInColor S n R b minPt E) ∨
      W2MergingCoreExclusiveGap5D S n R a b minPt C
  suffices H : ∀ m : ℕ, ∀ a : ℝ, -(1/2:ℝ) < a → a ≤ b →
      (∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
        p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ a) →
      ∀ C : Set (w2SlabSublevel S n R a), IsClopen C →
      W2OnlyMinInColor S n R a minPt C →
      (w2SlabCriticalValues S n R a b).card ≤ m → Q a C from
    H _ a ha hab hreg_a C hC hOnly le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a' ha' hab' hreg_a' C' hC' hOnly' hN
    let T := w2SlabCriticalValues S n R a' b
    by_cases hne : T.Nonempty
    · let v := T.min' hne
      have hv : v ∈ T := Finset.min'_mem _ _
      have hv_min : ∀ x ∈ T, v ≤ x := fun x hx => Finset.min'_le _ _ hx
      obtain ⟨p,hp,hpK,hpa,hpb,hpv⟩ := (mem_w2SlabCriticalValues_iff S n R a' b v).mp hv
      have hav : a' < v := hpv ▸ hpa
      have hvb : v < b := hpv ▸ hpb
      have hgap : ∃ c : ℝ, v < c ∧ c ≤ b ∧ ∀ x ∈ T, x ≠ v → c ≤ x := by
        by_cases hr : (T.erase v).Nonempty
        · let c := (T.erase v).min' hr
          have hc : c ∈ T.erase v := Finset.min'_mem _ _
          have hcT := (Finset.mem_erase.mp hc).2
          have hcv := (Finset.mem_erase.mp hc).1
          obtain ⟨q,_,_,_,hqb,hqc⟩ := (mem_w2SlabCriticalValues_iff S n R a' b c).mp hcT
          exact ⟨c,lt_of_le_of_ne (hv_min _ hcT) hcv.symm,
            (hqc ▸ hqb).le,fun x hx hne => Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hne,hx⟩)⟩
        · refine ⟨b,hvb,le_rfl,?_⟩
          intro x hx hne
          exact (hr ⟨x,Finset.mem_erase.mpr ⟨hne,hx⟩⟩).elim
      obtain ⟨c,hvc,hcb,hc_next⟩ := hgap
      let u : ℝ := (v + c) / 2
      have hvu : v < u := by dsimp [u]; linarith
      have huc : u < c := by dsimp [u]; linarith
      have hub : u < b := huc.trans_le hcb
      have hau : a' < u := hav.trans hvu
      have hsingle : ∀ q : CappedInterior U,
          IsCriticalPt 5 (S.F_self ∘ Subtype.val) q → q.1 ∈ slabWindow S n R →
          a' ≤ S.F_self q.1 → S.F_self q.1 ≤ u → S.F_self q.1 = v := by
        intro q hq hqK hqa hqu
        have hqT : S.F_self q.1 ∈ T :=
          (mem_w2SlabCriticalValues_iff S n R a' b _).mpr
            ⟨q,hq,hqK,lt_of_le_of_ne hqa (hreg_a' q hq hqK).symm,hqu.trans_lt hub,rfl⟩
        by_contra hn
        exact (not_lt_of_ge (hc_next _ hqT hn)) (hqu.trans_lt huc)
      have hreg_u : ∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
          q.1 ∈ slabWindow S n R → S.F_self q.1 ≠ u := by
        intro q hq hqK hqu
        have hs := hsingle q hq hqK (by rw [hqu];exact hau.le) hqu.le
        exact (ne_of_lt hvu) (hs.symm.trans hqu)
      let k := S.critIdx p
      have hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4) :=
        hpv ▸ S.self_indexed p hp
      rcases w2_extend_color_only_min_or_merging_singleLevel_gap S heven k hv_band
          ha' hav hvu (hub.trans hb) hsingle ⟨p,hp,hpK,hpv⟩ minPt C' hC' hOnly' with hExt | hMerge
      · obtain ⟨D',hD',hCC',hOnlyD⟩ := hExt
        have hsub : w2SlabCriticalValues S n R u b ⊆ T.erase v := by
          intro x hx
          obtain ⟨q,hq,hqK,hqu,hqb,hqx⟩ := (mem_w2SlabCriticalValues_iff S n R u b x).mp hx
          refine Finset.mem_erase.mpr ⟨?_,?_⟩
          · intro hxv
            have hqv : S.F_self q.1 = v := hqx.trans hxv
            linarith
          · exact (mem_w2SlabCriticalValues_iff S n R a' b x).mpr
              ⟨q,hq,hqK,hau.trans hqu,hqb,hqx⟩
        have hcard_lt : (w2SlabCriticalValues S n R u b).card < m :=
          (Finset.card_le_card hsub).trans_lt ((Finset.card_erase_lt_of_mem hv).trans_le hN)
        have hQ := ih _ hcard_lt u (ha'.trans hau) hub.le hreg_u D' hD' hOnlyD le_rfl
        rcases hQ with hE | hM
        · obtain ⟨E,hE,hDE,hOnlyE⟩ := hE
          exact Or.inl ⟨E,hE,hCC'.trans (w2SlabSublevel_mono S n R hau.le) hDE,hOnlyE⟩
        · exact Or.inr (hM.of_extension hau.le hCC')
      · exact Or.inr (hMerge.mono_upper hub.le)
    · have hno : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
            a' ≤ S.F_self p.1 → S.F_self p.1 ≤ b → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) p := by
        intro p hpK hpa hpb hp
        exact hne ⟨S.F_self p.1,(mem_w2SlabCriticalValues_iff S n R a' b _).mpr
          ⟨p,hp,hpK,lt_of_le_of_ne hpa (hreg_a' p hp hpK).symm,
            lt_of_le_of_ne hpb (hreg_b p hp hpK),rfl⟩⟩
      exact Or.inl (w2_extend_regular_color_only_min S heven ha' hab' hb hno minPt C' hC' hOnly')

theorem exists_w2_marked_minimum_exclusive_color_bound
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (a : ℝ), -(1/2:ℝ) < a ∧ S.F_self p.1 < a ∧ a < 3/4 ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q.1 ∈ slabWindow S n R → S.F_self q.1 ≠ a) ∧
      ∃ (C : Set (w2SlabSublevel S n R a))
        (hp_a : p.1 ∈ w2SlabSublevel S n R a),
        IsClopen C ∧ (⟨p.1,hp_a⟩ : w2SlabSublevel S n R a) ∈ C ∧
        W2OnlyMinInColor S n R a p C ∧
        (∀ x : w2SlabSublevel S n R a, x ∈ C → S.F_self p.1 ≤ S.F_self x.1) ∧
        (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
          (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C) := by
  classical
  obtain ⟨k,hk,φ,hps,hzero,hφ,hφs,hquad⟩ :=
    exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse p hcrit
  have hk0 : k = 0 :=
    (S.critIdx_unique p hcrit k hk φ hps hzero (hφ.of_le (by simp))
      (hφs.of_le (by simp)) hquad).trans hidx
  subst k
  have hquad' (y : Euc 5) (hy : y ∈ φ.target) :
      S.F_self (φ.symm y).1 = S.F_self p.1 + ‖y‖ ^ 2 := by
    have hz : negNormSq 0 5 y = 0 := by simp [negNormSq]
    have hs := negNormSq_add_posNormSq 0 5 y
    rw [hz,zero_add] at hs
    change (S.F_self ∘ Subtype.val) (φ.symm y) = (S.F_self ∘ Subtype.val) p + ‖y‖ ^ 2
    rw [hquad y hy,morseQuad_eq_pos_sub_neg,hz,sub_zero,hs]
  have h0 : (0:Euc 5) ∈ φ.target := hzero ▸ φ.map_source hps
  obtain ⟨r,hr,hrball⟩ := Metric.isOpen_iff.mp φ.open_target _ h0
  let ρ : ℝ := r/2
  have hρ : 0 < ρ := half_pos hr
  have hcb : Metric.closedBall (0:Euc 5) ρ ⊆ φ.target :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrball
  have hp_lt : S.F_self p.1 < 1/4 := by
    have h := S.self_indexed p hcrit
    rw [hidx] at h
    simpa using h.2
  let a_max := min (3/4:ℝ) (S.F_self p.1 + ρ^2/2)
  have ha_max : S.F_self p.1 < a_max := lt_min (by linarith) (by
    have : 0 < ρ^2 := sq_pos_of_pos hρ; linarith)
  let vals : Finset ℝ := (S.crit_in_sublevel_finite (n+R)).toFinset.image (fun q => S.F_self q.1)
  obtain ⟨a,ha,hnot⟩ := (Set.Ioo_infinite ha_max).exists_notMem_finset vals
  have ha_lo : -(1/2:ℝ) < a := (S.F_self_int_bounds p).1.trans ha.1
  have ha_hi : a < 3/4 := ha.2.trans_le (min_le_left _ _)
  have ha_sphere : a < S.F_self p.1 + ρ^2 := by
    have ha' := ha.2.trans_le (min_le_right (3/4:ℝ) (S.F_self p.1+ρ^2/2))
    nlinarith only [ha',sq_pos_of_pos hρ]
  have hreg (q : CappedInterior U) (hq : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
      (hqK : q.1 ∈ slabWindow S n R) : S.F_self q.1 ≠ a := fun hqa =>
    hnot (Finset.mem_image.mpr ⟨q,(S.crit_in_sublevel_finite (n+R)).mem_toFinset.mpr ⟨hq,hqK.2⟩,hqa⟩)
  let Cap : Set (CappedCylinder U) := Subtype.val '' (φ.symm '' Metric.closedBall (0:Euc 5) ρ)
  let CapOpen : Set (CappedCylinder U) := Subtype.val '' (φ.symm '' Metric.ball (0:Euc 5) ρ)
  have hCap : IsCompact Cap :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hcb)).image continuous_subtype_val
  have hOpenInt : IsOpen (φ.symm '' Metric.ball (0:Euc 5) ρ) := by
    have hsub : Metric.ball (0:Euc 5) ρ ⊆ φ.target := Metric.ball_subset_closedBall.trans hcb
    have heq : φ.symm '' Metric.ball (0:Euc 5) ρ = φ.source ∩ φ ⁻¹' Metric.ball (0:Euc 5) ρ := by
      ext x; constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨φ.map_target (hsub hy),by rw [Set.mem_preimage,φ.right_inv (hsub hy)];exact hy⟩
      · rintro ⟨hx,hy⟩
        exact ⟨φ x,hy,φ.left_inv hx⟩
    rw [heq]
    exact φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hCapOpen : IsOpen CapOpen :=
    (isOpen_cappedInterior U).isOpenMap_subtype_val _ hOpenInt
  let A := w2SlabSublevel S n R a
  let C : Set A := Subtype.val ⁻¹' Cap
  have hC_eq : C = Subtype.val ⁻¹' CapOpen := by
    ext x; constructor
    · rintro ⟨w,⟨y,hy,rfl⟩,heq⟩
      have hF := hquad' y (hcb hy)
      have hxF : S.F_self p.1 + ‖y‖^2 ≤ a := by
        rw [← hF,heq]
        exact x.2.2
      have hyn : ‖y‖ < ρ := by nlinarith only [hxF,ha_sphere,norm_nonneg y,hρ]
      exact ⟨φ.symm y,⟨y,by rwa [Metric.mem_ball,dist_zero_right],rfl⟩,heq⟩
    · rintro ⟨w,⟨y,hy,rfl⟩,heq⟩
      exact ⟨φ.symm y,⟨y,Metric.ball_subset_closedBall hy,rfl⟩,heq⟩
  have hC : IsClopen C := ⟨hCap.isClosed.preimage continuous_subtype_val,
    hC_eq ▸ hCapOpen.preimage continuous_subtype_val⟩
  have hp_a : p.1 ∈ A := ⟨hp,ha.1.le⟩
  have hpC : (⟨p.1,hp_a⟩ : A) ∈ C := by
    exact ⟨p,⟨0,Metric.mem_closedBall_self hρ.le,by rw [← hzero,φ.left_inv hps]⟩,rfl⟩
  have hOnly : W2OnlyMinInColor S n R a p C := by
    intro q hq _ hqa hqC
    rcases hqC with ⟨w,⟨y,hy,rfl⟩,heq⟩
    have hq_eq : φ.symm y = q := Subtype.ext heq
    have hqs : q ∈ φ.source := hq_eq ▸ φ.map_target (hcb hy)
    by_contra hn
    exact (not_isCriticalPt_of_mem_morse_chart_ne S hps hzero hφ hφs hquad hqs hn) hq
  have hbound (x : w2SlabSublevel S n R a) (hx : x ∈ C) : S.F_self p.1 ≤ S.F_self x.1 := by
    rcases hx with ⟨w,⟨y,hy,rfl⟩,heq⟩
    rw [← heq,hquad' y (hcb hy)]
    linarith [sq_nonneg ‖y‖]
  refine ⟨a,ha_lo,ha.1,ha_hi,hreg,C,hp_a,hC,hpC,hOnly,hbound,?_⟩
  intro x hx hmem
  obtain ⟨w,_,heq⟩ := hmem
  have hw0 := w.2.1
  change (0:ℝ) < (w.1.1.2:ℝ) at hw0
  rw [heq] at hw0
  exact (lt_irrefl (0:ℝ)) hw0

theorem exists_w2_exclusive_merging_core_gap_of_min_in_grounded_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_col : CappedBoundaryCollarData5D S)
    {n R : ℕ} (heven : Even (n+R))
    (hground : ∀ w ∈ slabWindow S n R,
       (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedBottom U)).Nonempty)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (a b : ℝ) (C : Set (w2SlabSublevel S n R a))
      (hp_a : p.1 ∈ w2SlabSublevel S n R a),
      IsClopen C ∧ (⟨p.1,hp_a⟩ : w2SlabSublevel S n R a) ∈ C ∧
      W2OnlyMinInColor S n R a p C ∧
      (∀ x : w2SlabSublevel S n R a, x ∈ C → S.F_self p.1 ≤ S.F_self x.1) ∧
      (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
          (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C) ∧
      W2MergingCoreExclusiveGap5D S n R a b p C := by
  obtain ⟨a,ha,_,ha_hi,hreg_a,C,hpa,hC,hmark,hOnly,hbound,hbot⟩ :=
    exists_w2_marked_minimum_exclusive_color_bound S n R p hp hcrit hidx
  obtain ⟨b,hb_low,hb,hpb,π,hπ,hpfix,hbotfix⟩ := exists_w2_top_clamp_for_slab S C_col n R p hp
  have hab : a ≤ b := by linarith
  have hreg_b (q : CappedInterior U) (hq : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
      (_hqK : q.1 ∈ slabWindow S n R) : S.F_self q.1 ≠ b := by
    have h := S.self_indexed q hq
    have hi : ((S.critIdx q).1:ℝ) ≤ 5 := by
      exact_mod_cast (show (S.critIdx q).1 ≤ 5 by omega)
    intro he
    linarith [h.2]
  rcases w2_sweep_only_min_or_merging_core_gap S heven ha hab hb hreg_a hreg_b p C hC hOnly with hE | hM
  · obtain ⟨E,hE,hCE,_⟩ := hE
    have hbotE (x : P) (hx : cappedBottom U x ∈ w2SlabSublevel S n R b) :
        (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R b) ∉ E := by
      have hxa : cappedBottom U x ∈ w2SlabSublevel S n R a :=
        ⟨hx.1,by rw [S.F_self_bot]; exact ha.le⟩
      exact fun h => hbot x hxa ((hCE _ hxa hx).mp h)
    exact False.elim ((w2_no_ungrounded_clopen_at_top_clamp S hground p hp hpb
      π hπ hpfix hbotfix E hE hbotE) ((hCE _ hpa hpb).mpr hmark))
  · exact ⟨a,b,C,hpa,hC,hmark,hOnly,hbound,hbot,hM⟩



#print axioms w2_color_lower_bound_of_extension
#print axioms w2_extend_color_only_min_or_merging_singleLevel_gap
#print axioms w2_sweep_only_min_or_merging_core_gap
#print axioms exists_w2_marked_minimum_exclusive_color_bound
#print axioms exists_w2_exclusive_merging_core_gap_of_min_in_grounded_slab

end Poincare4DModern.Outer
