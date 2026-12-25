import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2DirectedSlabColorGap5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2GroundedChambers5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reflect the clopen sweep toward the actual top boundary. The original
bottom is clamped into its collar; no interchange of the two different
boundary manifolds is assumed. The resulting reflected index-one merger
is an actual original index-four core between original index-five
maxima. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

open private w2_eq_top_of_height_one from Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColorEnds5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

private lemma w2_height_gt_bottom_of_t_gt_zero (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {w : CappedCylinder U} (ht : 0 < (w.1.2:ℝ)) : -(1/2:ℝ) < S.F_self w := by
  by_cases h1 : w.1.2 = 1
  · obtain ⟨u,hu⟩ := w2_eq_top_of_height_one h1
    rw [hu,S.F_self_top]; norm_num
  · have hlt : (w.1.2:ℝ) < 1 := lt_of_le_of_ne w.1.2.2.2 (fun h => h1 (Subtype.ext h))
    exact (S.F_self_int_bounds ⟨w,⟨ht,hlt⟩⟩).1

/-- Clamp the original bottom upward inside the bottom collar. With
height `5-F` this is the compact upper clamp needed by the reversed
sublevel sweep. The clamp fixes every original top point and the marked
interior maximum. -/
theorem exists_w2_bottom_clamp_for_reverse_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    (n R : ℕ) (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R) :
    let A := W2DirectedMorseData5D.reverse S
    ∃ (b : ℝ), (43/8:ℝ) < b ∧ b < 11/2 ∧ p.1 ∈ w2DirectedSlabSublevel S A n R b ∧
      ∃ π : slabWindow S n R → w2DirectedSlabSublevel S A n R b,
        Continuous π ∧ (π ⟨p.1,hp⟩).1 = p.1 ∧
        (∀ u : U, ∀ hu : cappedTop U u ∈ slabWindow S n R,
          (π ⟨cappedTop U u,hu⟩).1 = cappedTop U u) := by
  intro A
  let K := slabWindow S n R
  have hK : IsCompact K :=
    (S.sublevel_compact (n+R)).of_isClosed_subset (isClosed_slabWindow S n R) (fun _ h => h.2)
  let botK : Set (CappedCylinder U) := K ∩ {w | w.1.2 = 0}
  have hbotK : IsCompact botK :=
    hK.inter_right (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
  let Bbot : Set P := (fun w : CappedCylinder U => w.1.1) '' botK
  have hBbot : IsCompact Bbot := hbotK.image (continuous_fst.comp continuous_subtype_val)
  let V : Set (P × unitInterval) := Subtype.val '' C.V₀
  have hV : IsOpen V := (isOpen_cappedCylinder hU).isOpenMap_subtype_val _ C.hV₀_open
  have hprod : Bbot ×ˢ ({0} : Set unitInterval) ⊆ V := by
    intro q hq
    obtain ⟨w,hw,heq⟩ := hq.1
    have he : w = cappedBottom U w.1.1 := Subtype.ext (Prod.ext rfl hw.2)
    refine ⟨w,C.hM₀_V₀ ⟨w.1.1,he.symm⟩,Prod.ext heq ?_⟩
    exact hw.2.trans (Set.mem_singleton_iff.mp hq.2).symm
  obtain ⟨O,J,hO,hJ,hBO,h0J,hOJ⟩ := generalized_tube_lemma hBbot isCompact_singleton hV hprod
  obtain ⟨η,hη,hηJ⟩ := Metric.isOpen_iff.mp hJ 0 (h0J (mem_singleton 0))
  let Bad : Set (CappedCylinder U) := K ∩ (fun w => w.1.1) ⁻¹' Oᶜ
  have hBad : IsCompact Bad := hK.inter_right
    (hO.isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val))
  have hBadbound : ∃ z > (0:ℝ), ∀ w ∈ Bad, z ≤ (w.1.2:ℝ) := by
    by_cases hn : Bad.Nonempty
    · obtain ⟨w,hw,hmin⟩ := hBad.exists_isMinOn hn
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
      refine ⟨(w.1.2:ℝ),lt_of_le_of_ne w.1.2.2.1 ?_,fun y hy => hmin hy⟩
      intro heq
      have hbot : w ∈ botK := ⟨hw.1,Subtype.ext heq.symm⟩
      exact hw.2 (hBO ⟨w,hbot,rfl⟩)
    · exact ⟨1,by norm_num,fun w hw => (hn ⟨w,hw⟩).elim⟩
  obtain ⟨z,hz,hzBad⟩ := hBadbound
  have hd : (0:ℝ) < min z (min (p.1.1.2:ℝ) (min (η/2) (1/2))) :=
    lt_min hz (lt_min p.2.1 (lt_min (half_pos hη) (by norm_num)))
  obtain ⟨t₀,htpos,htd⟩ := exists_between hd
  have htz : t₀ < z := htd.trans_le (min_le_left _ _)
  have hpt : t₀ < (p.1.1.2:ℝ) := htd.trans_le ((min_le_right z _).trans (min_le_left _ _))
  have htη : t₀ < η/2 := htd.trans_le ((min_le_right z _).trans ((min_le_right (p.1.1.2:ℝ) _).trans (min_le_left _ _)))
  have ht1 : t₀ < 1 := hpt.trans p.2.2
  have hJstrip (t : unitInterval) (h : (t:ℝ) ≤ t₀) : t ∈ J := by
    apply hηJ
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |(t:ℝ) - 0| < η
    rw [sub_zero,abs_of_nonneg t.2.1]
    linarith
  let clamp : CappedCylinder U → CappedCylinder U := fun w =>
    ⟨(w.1.1,⟨max (w.1.2:ℝ) t₀, w.1.2.2.1.trans (le_max_left _ _),max_le w.1.2.2.2 ht1.le⟩),
      w.2.imp (fun h => max_lt h ht1) id⟩
  have hclampcont : Continuous clamp :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).max
        continuous_const).subtype_mk _)).subtype_mk _
  have hfix (w : CappedCylinder U) (hw : t₀ ≤ (w.1.2:ℝ)) : clamp w = w :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (max_eq_left hw)))
  have hclamp_range (w : CappedCylinder U) : t₀ ≤ ((clamp w).1.2:ℝ) := le_max_right _ _
  have hclampK (w : CappedCylinder U) (hw : w ∈ K) : clamp w ∈ K := by
    by_cases hwt : t₀ ≤ (w.1.2:ℝ)
    · rw [hfix w hwt]; exact hw
    · have htw := lt_of_not_ge hwt
      have hxO : w.1.1 ∈ O := by
        by_contra hno
        have hwb : w ∈ Bad := ⟨hw,hno⟩
        exact (not_le_of_gt (htw.trans htz)) (hzBad w hwb)
      have hwV : w ∈ C.V₀ := by
        obtain ⟨w',hw',heq⟩ := hOJ ⟨hxO,hJstrip w.1.2 htw.le⟩
        exact (Subtype.ext heq : w'=w) ▸ hw'
      have hcV : clamp w ∈ C.V₀ := by
        have hstrip : ((clamp w).1.2:ℝ) ≤ t₀ := max_le htw.le le_rfl
        have hprod' : (clamp w).1 ∈ O ×ˢ J := ⟨hxO,hJstrip (clamp w).1.2 hstrip⟩
        obtain ⟨w',hw',heq⟩ := hOJ hprod'
        exact (Subtype.ext heq : w'=clamp w) ▸ hw'
      have hr : S.r_sm (clamp w) = S.r_sm w := by
        rw [C.hr_bot_indep (clamp w) hcV,C.hr_bot_indep w hwV]
      change (n ≤ R ∨ S.slabCut (n-R-1) ≤ S.r_sm (clamp w)) ∧
        S.r_sm (clamp w) ≤ S.slabCut (n+R)
      rw [hr]; exact hw
  let Kb : Set (CappedCylinder U) := K ∩ {w | t₀ ≤ (w.1.2:ℝ)}
  have hKb : IsCompact Kb := hK.inter_right (isClosed_le continuous_const
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hKb_ne : Kb.Nonempty := ⟨p.1,hp,hpt.le⟩
  obtain ⟨q,hq,hmax⟩ := hKb.exists_isMaxOn hKb_ne A.F_self_continuous.continuousOn
  have hq_lt : A.F_self q < 11/2 := by
    change 5-S.F_self q < 11/2
    linarith [w2_height_gt_bottom_of_t_gt_zero S (htpos.trans_le hq.2)]
  let b : ℝ := (max (43/8:ℝ) (A.F_self q) + 11/2)/2
  have hb_low : (43/8:ℝ) < b := by
    dsimp [b]; linarith [le_max_left (43/8:ℝ) (A.F_self q)]
  have hb_hi : b < 11/2 := by
    dsimp [b]; linarith [max_lt (show (43/8:ℝ) < 11/2 by norm_num) hq_lt]
  have hb_F : A.F_self q ≤ b := by
    dsimp [b]; linarith [le_max_right (43/8:ℝ) (A.F_self q),hq_lt]
  have hclamp_sub (w : K) : clamp w.1 ∈ w2DirectedSlabSublevel S A n R b :=
    ⟨hclampK w.1 w.2,(hmax (show clamp w.1 ∈ Kb from ⟨hclampK w.1 w.2,hclamp_range w.1⟩)).trans hb_F⟩
  have hp_b : p.1 ∈ w2DirectedSlabSublevel S A n R b := ⟨hp,(hmax (show p.1 ∈ Kb from ⟨hp,hpt.le⟩)).trans hb_F⟩
  let π : K → w2DirectedSlabSublevel S A n R b := fun w => ⟨clamp w.1,hclamp_sub w⟩
  refine ⟨b,hb_low,hb_hi,hp_b,π,(hclampcont.comp continuous_subtype_val).subtype_mk _,hfix p.1 hpt.le,?_⟩
  intro u hu
  exact hfix (cappedTop U u) (show t₀ ≤ (1:ℝ) from ht1.le)

/-- A reflected marked-minimum color cannot avoid the grounded original
top while extending to the high compact reversed sublevel. -/
theorem w2_no_ungrounded_clopen_at_reverse_clamp
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ}
    (hground : ∀ w ∈ slabWindow S n R,
      (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedTop U)).Nonempty)
    {b : ℝ} (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hp_b : p.1 ∈ w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b)
    (π : slabWindow S n R → w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b)
    (hπ : Continuous π) (hp_fix : (π ⟨p.1,hp⟩).1 = p.1)
    (htop_fix : ∀ u : U, ∀ hu : cappedTop U u ∈ slabWindow S n R,
      (π ⟨cappedTop U u,hu⟩).1 = cappedTop U u)
    (E : Set (w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b)) (hE : IsClopen E)
    (htop : ∀ u : U, ∀ hu : cappedTop U u ∈ w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b,
      (⟨cappedTop U u,hu⟩ : w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b) ∉ E) :
    (⟨p.1,hp_b⟩ : w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b) ∉ E := by
  intro hpE
  let Q : Set (slabWindow S n R) := π ⁻¹' E
  have hQ : IsClopen Q := hE.preimage hπ
  have hpQ : (⟨p.1,hp⟩ : slabWindow S n R) ∈ Q := by
    change π ⟨p.1,hp⟩ ∈ E
    rw [show π ⟨p.1,hp⟩ = ⟨p.1,hp_b⟩ from Subtype.ext hp_fix]
    exact hpE
  obtain ⟨w,hwC,u,rfl⟩ := hground p.1 hp
  have hwK : cappedTop U u ∈ slabWindow S n R := connectedComponentIn_subset _ _ hwC
  have hwCC : (⟨cappedTop U u,hwK⟩ : slabWindow S n R) ∈
      connectedComponent (⟨p.1,hp⟩ : slabWindow S n R) := by
    rw [connectedComponentIn_eq_image hp] at hwC
    obtain ⟨w,hw,heq⟩ := hwC
    exact (Subtype.ext heq : w = ⟨cappedTop U u,hwK⟩) ▸ hw
  have hwQ := hQ.connectedComponent_subset hpQ hwCC
  have hw_b : cappedTop U u ∈ w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b := by
    rw [← htop_fix u hwK]
    exact (π ⟨cappedTop U u,hwK⟩).2
  change π ⟨cappedTop U u,hwK⟩ ∈ E at hwQ
  rw [show π ⟨cappedTop U u,hwK⟩ = ⟨cappedTop U u,hw_b⟩ from Subtype.ext (htop_fix u hwK)] at hwQ
  exact htop u hw_b hwQ

/-- The cap-free condition in ascending primary slabs is the exact
input for the reversed chamber sweep. -/
def W2AscendingGround5D (S : WallTrappedSelfIndexedStructure hU D eU δ) : Prop :=
  ∀ (k : ℕ) (w : CappedCylinder U), S.slabCut (2*k) ≤ S.r_sm w →
    S.r_sm w ≤ S.slabCut (2*k+1) →
    (connectedComponentIn {z : CappedCylinder U |
      S.slabCut (2*k) ≤ S.r_sm z ∧ S.r_sm z ≤ S.slabCut (2*k+1)} w ∩
      Set.range (cappedTop U)).Nonempty

theorem w2_grounded_single_ascending
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2AscendingGround5D S)
    (n : ℕ) (hodd : Odd n) (w : CappedCylinder U) (hw : w ∈ slabWindow S n 0) :
    (connectedComponentIn (slabWindow S n 0) w ∩ Set.range (cappedTop U)).Nonempty := by
  rcases hodd with ⟨k,rfl⟩
  have hEq : slabWindow S (2*k+1) 0 = {z : CappedCylinder U |
      S.slabCut (2*k) ≤ S.r_sm z ∧ S.r_sm z ≤ S.slabCut (2*k+1)} := by
    ext x; simp [slabWindow,show 2*k+1-1=2*k by omega]
  rw [hEq] at hw ⊢
  exact H k w hw.1 hw.2

/-- The proper homotopy to the top gives the same small radial track. -/
theorem w2_top_homotopy_radius_small
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (w : CappedCylinder U) (t : unitInterval) :
    |S.r_sm ((singleEndProperHCobordismOfCapped hU D eU).H₁ (w,t)) - S.r_sm w| < 3/8 := by
  let H₁ := (singleEndProperHCobordismOfCapped hU D eU).H₁
  have h := S.Wctrl.track_H₁ w t 0
  change dist (S.Wctrl.r (H₁ (w,t))) (S.Wctrl.r (H₁ (w,0))) <
      δ (S.Wctrl.r (H₁ (w,t))) at h
  rw [show H₁ (w,0)=w from (singleEndProperHCobordismOfCapped hU D eU).H₁_zero w] at h
  have hh : |(S.Wctrl.r (H₁ (w,t))).1 - (S.Wctrl.r w).1| < δ (S.Wctrl.r (H₁ (w,t))) := by
    simpa [Subtype.dist_eq,Real.dist_eq] using h
  have he₁ := S.r_sm_close (H₁ (w,t))
  have he₂ := S.r_sm_close w
  have hhδ := hδ (S.Wctrl.r (H₁ (w,t)))
  rw [abs_lt] at hh he₁ he₂ ⊢
  constructor <;> linarith

/-- Expanded even primary slabs, including the initial slab zero, are
grounded on the original top. The adjacent odd slabs are cap-free and
the actual proper homotopy handles the central points. -/
theorem w2_grounded_expanded_descending
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2AscendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (n : ℕ) (hn : Even n) (w : CappedCylinder U) (hw : w ∈ slabWindow S n 1) :
    (connectedComponentIn (slabWindow S n 1) w ∩ Set.range (cappedTop U)).Nonempty := by
  let K := slabWindow S n 1
  by_cases hleft : n ≠ 0 ∧ S.r_sm w ≤ S.slabCut (n-1)
  · have hmem : w ∈ slabWindow S (n-1) 0 := by
      change ((n-1) ≤ 0 ∨ S.slabCut ((n-1)-0-1) ≤ S.r_sm w) ∧ S.r_sm w ≤ S.slabCut ((n-1)+0)
      refine ⟨?_,by simpa using hleft.2⟩
      rcases hw.1 with h | h
      · left; omega
      · change S.slabCut (n-1-1) ≤ S.r_sm w at h
        exact Or.inr (by simpa only [Nat.sub_zero] using h)
    have hsub : slabWindow S (n-1) 0 ⊆ K := by
      intro x hx
      refine ⟨?_,?_⟩
      · rcases hx.1 with h | h
        · left; omega
        · right; simpa [show (n-1)-0-1=n-1-1 by omega] using h
      · exact hx.2.trans (S.slabCut_strictMono.monotone (by omega))
    have hodd : Odd (n-1) := by rcases hn with ⟨k,hk⟩; exact ⟨k-1,by omega⟩
    obtain ⟨x,hx,hxb⟩ := w2_grounded_single_ascending S H (n-1) hodd w hmem
    exact ⟨x,connectedComponentIn_mono w hsub hx,hxb⟩
  · by_cases hright : S.slabCut n ≤ S.r_sm w
    · have hmem : w ∈ slabWindow S (n+1) 0 := by
        refine ⟨Or.inr ?_,?_⟩
        · simpa [show n+1-0-1=n by omega] using hright
        · simpa using hw.2
      have hsub : slabWindow S (n+1) 0 ⊆ K := by
        intro x hx
        refine ⟨?_,by simpa using hx.2⟩
        rcases hx.1 with h | h
        · omega
        · right
          exact (S.slabCut_strictMono.monotone (by omega)).trans h
      have hodd : Odd (n+1) := by rcases hn with ⟨k,hk⟩; exact ⟨k,by omega⟩
      obtain ⟨x,hx,hxb⟩ := w2_grounded_single_ascending S H (n+1) hodd w hmem
      exact ⟨x,connectedComponentIn_mono w hsub hx,hxb⟩
    · let H₁ := (singleEndProperHCobordismOfCapped hU D eU).H₁
      let f : unitInterval → CappedCylinder U := fun t => H₁ (w,t)
      have hf : Continuous f := H₁.continuous.comp (continuous_const.prodMk continuous_id)
      have hf0 : f 0 = w := (singleEndProperHCobordismOfCapped hU D eU).H₁_zero w
      have hf1 : f 1 ∈ Set.range (cappedTop U) := by
        exact (singleEndProperHCobordismOfCapped hU D eU).H₁_one_mem w
      have hwindow : ∀ t : unitInterval, f t ∈ K := by
        intro t
        have hdist := abs_lt.mp (w2_top_homotopy_radius_small S hδ w t)
        change -(3/8:ℝ) < S.r_sm (f t) - S.r_sm w ∧ S.r_sm (f t) - S.r_sm w < 3/8 at hdist
        have hR := w2_slabCut_half_gap S n
        refine ⟨?_,by linarith [lt_of_not_ge hright]⟩
        by_cases hsmall : n ≤ 1
        · exact Or.inl hsmall
        · right
          have hL := w2_slabCut_half_gap S (n-2)
          have hi : n-2+1=n-1 := by omega
          rw [hi] at hL
          have hi' : n-1-1=n-2 := by omega
          rw [hi']
          have hcentral : S.slabCut (n-1) < S.r_sm w :=
            lt_of_not_ge (fun h => hleft ⟨by omega,h⟩)
          linarith
      have hRng : Set.range f ⊆ K := by rintro _ ⟨t,rfl⟩; exact hwindow t
      have hPre : IsPreconnected (Set.range f) := isPreconnected_range hf
      have hwR : w ∈ Set.range f := ⟨0,hf0⟩
      exact ⟨f 1,hPre.subset_connectedComponentIn hwR hRng (mem_range_self 1),hf1⟩

/-- Every point lies in a compact reversed downward window of at most
three primary slabs, all components grounded at the true top boundary. -/
theorem w2_exists_grounded_reverse_window
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2AscendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8) (w : CappedCylinder U) :
    ∃ n R : ℕ, R ≤ 1 ∧ Odd (n+R) ∧ w ∈ slabWindow S n R ∧
      ∀ x ∈ slabWindow S n R,
        (connectedComponentIn (slabWindow S n R) x ∩ Set.range (cappedTop U)).Nonempty := by
  classical
  have hex : ∃ n : ℕ, S.r_sm w ≤ S.slabCut n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (S.r_sm w)
    exact ⟨n,by linarith [(S.slabCut_Ioo n).1]⟩
  let n := Nat.find hex
  have hhi : S.r_sm w ≤ S.slabCut n := Nat.find_spec hex
  have hlo : n = 0 ∨ S.slabCut (n-1) ≤ S.r_sm w := by
    by_cases h : n=0
    · exact Or.inl h
    · exact Or.inr (le_of_lt (not_le.mp (Nat.find_min hex (by omega : n-1<n))))
  have hw0 : w ∈ slabWindow S n 0 := ⟨by simpa using hlo,hhi⟩
  rcases Nat.even_or_odd n with he | ho
  · have hw1 : w ∈ slabWindow S n 1 := by
      refine ⟨?_,hhi.trans (S.slabCut_strictMono.monotone (by omega))⟩
      rcases hlo with h|h
      · exact Or.inl (by omega)
      · right
        exact (S.slabCut_strictMono.monotone (by omega)).trans h
    have hodd : Odd (n+1) := by rcases he with ⟨k,hk⟩; exact ⟨k,by omega⟩
    exact ⟨n,1,le_rfl,hodd,hw1,w2_grounded_expanded_descending S H hδ n he⟩
  · exact ⟨n,0,by omega,by simpa using ho,hw0,w2_grounded_single_ascending S H n ho⟩

/-- Actual upper-dual marked merger: an original index-five point in a
chamber grounded toward the actual top produces a reflected index-one
core, hence an original index-four critical point, with opposite-color
attachments, exclusivity of the marked original maximum, and the exact
critical-free reflected-height gap below the saddle. -/
theorem exists_w2_exclusive_merging_core_gap_of_max_in_grounded_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_col : CappedBoundaryCollarData5D S)
    {n R : ℕ} (hodd : Odd (n+R))
    (hground : ∀ w ∈ slabWindow S n R,
       (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedTop U)).Nonempty)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 5) :
    let A := W2DirectedMorseData5D.reverse S
    ∃ (a b : ℝ) (C : Set (w2DirectedSlabSublevel S A n R a))
      (hp_a : p.1 ∈ w2DirectedSlabSublevel S A n R a),
      IsClopen C ∧ (⟨p.1,hp_a⟩ : w2DirectedSlabSublevel S A n R a) ∈ C ∧
      W2DirectedOnlyMinInColor S A n R a p C ∧
      (∀ x : w2DirectedSlabSublevel S A n R a, x ∈ C → A.F_self p.1 ≤ A.F_self x.1) ∧
      (∀ x : CappedCylinder U, ∀ hx : x ∈ w2DirectedSlabSublevel S A n R a,
        x ∉ CappedInterior U → (⟨x,hx⟩ : w2DirectedSlabSublevel S A n R a) ∉ C) ∧
      W2DirectedMergingCoreExclusiveGap5D S A n R a b p C := by
  intro A
  have hcritA : IsCriticalPt 5 (A.F_self ∘ Subtype.val) p := (w2_reverse_crit_iff S p).mpr hcrit
  have hidxA : (A.critIdx p).1 = 0 := by change 5-(S.critIdx p).1=0; omega
  obtain ⟨a,ha,_,ha_hi,hreg_a,C,hpa,hC,hmark,hOnly,hbound,hnoEnd⟩ :=
    exists_w2_directed_marked_minimum_exclusive_color_bound S A n R p hp hcritA hidxA
  obtain ⟨b,hb_low,hb,hpb,π,hπ,hpfix,htopfix⟩ := exists_w2_bottom_clamp_for_reverse_slab S C_col n R p hp
  have hab : a ≤ b := by linarith
  have hreg_b (q : CappedInterior U) (hq : IsCriticalPt 5 (A.F_self ∘ Subtype.val) q)
      (_hqK : q.1 ∈ slabWindow S n R) : A.F_self q.1 ≠ b := by
    have h := A.self_indexed q hq
    have hi : ((A.critIdx q).1:ℝ) ≤ 5 := by exact_mod_cast (show (A.critIdx q).1 ≤ 5 by omega)
    intro he
    linarith [h.2]
  have hwalls : W2DirectedSlabWallSigns S n R A.X_self := w2_directed_reverse_wall_signs S hodd
  rcases w2_directed_sweep_only_min_or_merging_core_gap S A hwalls ha hab hb hreg_a hreg_b p C hC hOnly with hE | hM
  · obtain ⟨E,hE,hCE,_⟩ := hE
    have htopE (u : U) (hu : cappedTop U u ∈ w2DirectedSlabSublevel S A n R b) :
        (⟨cappedTop U u,hu⟩ : w2DirectedSlabSublevel S A n R b) ∉ E := by
      have hxa : cappedTop U u ∈ w2DirectedSlabSublevel S A n R a := by
        refine ⟨hu.1,?_⟩
        change 5-S.F_self (cappedTop U u) ≤ a
        rw [S.F_self_top]
        linarith
      have hnot : cappedTop U u ∉ CappedInterior U := by rw [cappedInterior_eq_compl_ends]; simp
      exact fun h => hnoEnd _ hxa hnot ((hCE _ hxa hu).mp h)
    exact False.elim ((w2_no_ungrounded_clopen_at_reverse_clamp S hground p hp hpb
      π hπ hpfix htopfix E hE htopE) ((hCE _ hpa hpb).mpr hmark))
  · exact ⟨a,b,C,hpa,hC,hmark,hOnly,hbound,hnoEnd,hM⟩

theorem exists_w2_exclusive_merging_core_gap_for_any_max
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_col : CappedBoundaryCollarData5D S)
    (H : W2AscendingGround5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (p : CappedInterior U) (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 5) :
    let A := W2DirectedMorseData5D.reverse S
    ∃ (n R : ℕ) (a b : ℝ) (C : Set (w2DirectedSlabSublevel S A n R a))
      (hp_a : p.1 ∈ w2DirectedSlabSublevel S A n R a),
      R ≤ 1 ∧ Odd (n+R) ∧ IsClopen C ∧ (⟨p.1,hp_a⟩ : w2DirectedSlabSublevel S A n R a) ∈ C ∧
      W2DirectedOnlyMinInColor S A n R a p C ∧
      (∀ x : w2DirectedSlabSublevel S A n R a, x ∈ C → A.F_self p.1 ≤ A.F_self x.1) ∧
      (∀ x : CappedCylinder U, ∀ hx : x ∈ w2DirectedSlabSublevel S A n R a,
        x ∉ CappedInterior U → (⟨x,hx⟩ : w2DirectedSlabSublevel S A n R a) ∉ C) ∧
      W2DirectedMergingCoreExclusiveGap5D S A n R a b p C := by
  intro A
  obtain ⟨n,R,hR,ho,hp,hground⟩ := w2_exists_grounded_reverse_window S H hδ p.1
  obtain ⟨a,b,C,hpa,hC,hmark,hOnly,hbound,hnoEnd,hM⟩ :=
    exists_w2_exclusive_merging_core_gap_of_max_in_grounded_slab S C_col ho hground p hp hcrit hidx
  exact ⟨n,R,a,b,C,hpa,hR,ho,hC,hmark,hOnly,hbound,hnoEnd,hM⟩

#print axioms exists_w2_bottom_clamp_for_reverse_slab
#print axioms w2_grounded_expanded_descending
#print axioms w2_exists_grounded_reverse_window
#print axioms exists_w2_exclusive_merging_core_gap_of_max_in_grounded_slab
#print axioms exists_w2_exclusive_merging_core_gap_for_any_max

end Poincare4DModern.Outer
