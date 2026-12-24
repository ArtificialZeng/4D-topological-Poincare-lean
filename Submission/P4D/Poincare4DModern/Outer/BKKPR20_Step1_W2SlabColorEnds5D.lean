import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColorSweep5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerExt5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Compact chamber endpoint geometry for the clopen sweep: vertical
clamping near the upper collar is a continuous map within the same radial
chamber, fixing the bottom and a prescribed interior point. A Morse
minimum determines a nonempty clopen color in a suitable regular
sublevel. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

private lemma w2_eq_top_of_height_one {w : CappedCylinder U} (hw : w.1.2 = 1) :
    ∃ u : U, w = cappedTop U u := by
  have hmem : w.1.1 ∈ U := by
    rcases w.2 with hlt | hU'
    · rw [hw] at hlt
      norm_num at hlt
    · exact hU'
  exact ⟨⟨w.1.1,hmem⟩,Subtype.ext (Prod.ext rfl hw)⟩

private lemma w2_height_lt_top_of_t_lt_one (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {w : CappedCylinder U} (ht : (w.1.2:ℝ) < 1) : S.F_self w < 11/2 := by
  by_cases hz : (w.1.2:ℝ) = 0
  · have heq : w = cappedBottom U w.1.1 := Subtype.ext (Prod.ext rfl (Subtype.ext hz))
    rw [heq,S.F_self_bot]; norm_num
  · exact (S.F_self_int_bounds ⟨w,⟨lt_of_le_of_ne w.1.2.2.1 (Ne.symm hz),ht⟩⟩).2

/-- For any interior marked point in a compact radial chamber, choose a
height above all critical bands, below the upper boundary, and a continuous
clamping map from the full chamber into that height sublevel. It fixes the
marked point and all bottom boundary points. Only the exact radius
independence in the top collar is used to stay in the same chamber. -/
theorem exists_w2_top_clamp_for_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    (n R : ℕ) (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R) :
    ∃ (b : ℝ), (43/8:ℝ) < b ∧ b < 11/2 ∧ p.1 ∈ w2SlabSublevel S n R b ∧
      ∃ π : slabWindow S n R → w2SlabSublevel S n R b,
        Continuous π ∧ (π ⟨p.1,hp⟩).1 = p.1 ∧
        (∀ x : P, ∀ hx : cappedBottom U x ∈ slabWindow S n R,
          (π ⟨cappedBottom U x,hx⟩).1 = cappedBottom U x) := by
  let K := slabWindow S n R
  have hK : IsCompact K :=
    (S.sublevel_compact (n+R)).of_isClosed_subset (isClosed_slabWindow S n R) (fun _ h => h.2)
  let topK : Set (CappedCylinder U) := K ∩ {w | w.1.2 = 1}
  have htopK : IsCompact topK :=
    hK.inter_right (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
  let Btop : Set P := (fun w : CappedCylinder U => w.1.1) '' topK
  have hBtop : IsCompact Btop := htopK.image (continuous_fst.comp continuous_subtype_val)
  let V : Set (P × unitInterval) := Subtype.val '' C.V₁
  have hV : IsOpen V := (isOpen_cappedCylinder hU).isOpenMap_subtype_val _ C.hV₁_open
  have hprod : Btop ×ˢ ({1} : Set unitInterval) ⊆ V := by
    intro q hq
    obtain ⟨w,hw,heq⟩ := hq.1
    obtain ⟨u,hu⟩ := w2_eq_top_of_height_one hw.2
    refine ⟨w,C.hM₁_V₁ ⟨u,hu.symm⟩,Prod.ext heq ?_⟩
    exact hw.2.trans (Set.mem_singleton_iff.mp hq.2).symm
  obtain ⟨O,J,hO,hJ,hBO,h1J,hOJ⟩ := generalized_tube_lemma hBtop isCompact_singleton hV hprod
  obtain ⟨η,hη,hηJ⟩ := Metric.isOpen_iff.mp hJ 1 (h1J (mem_singleton 1))
  let Bad : Set (CappedCylinder U) := K ∩ (fun w => w.1.1) ⁻¹' Oᶜ
  have hBad : IsCompact Bad := hK.inter_right
    (hO.isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val))
  have hBadbound : ∃ z < (1:ℝ), ∀ w ∈ Bad, (w.1.2:ℝ) ≤ z := by
    by_cases hn : Bad.Nonempty
    · obtain ⟨w,hw,hmax⟩ := hBad.exists_isMaxOn hn
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
      refine ⟨(w.1.2:ℝ),lt_of_le_of_ne w.1.2.2.2 ?_,fun y hy => hmax hy⟩
      intro heq
      have htop : w ∈ topK := ⟨hw.1,Subtype.ext heq⟩
      exact hw.2 (hBO ⟨w,htop,rfl⟩)
    · exact ⟨0,by norm_num,fun w hw => (hn ⟨w,hw⟩).elim⟩
  obtain ⟨z,hz,hzBad⟩ := hBadbound
  have hd : max z (max (p.1.1.2:ℝ) (max (1-η/2) (1/2))) < 1 :=
    max_lt hz (max_lt p.2.2 (max_lt (by linarith) (by norm_num)))
  obtain ⟨t₀,htd,ht₀⟩ := exists_between hd
  have hpt : (p.1.1.2:ℝ) < t₀ :=
    (le_max_left (p.1.1.2:ℝ) (max (1-η/2) (1/2))).trans_lt
      ((le_max_right z _).trans_lt htd)
  have htpos : 0 < t₀ := p.2.1.trans hpt
  have hηt : 1 - η/2 < t₀ :=
    (le_max_left (1-η/2) (1/2:ℝ)).trans_lt
      ((le_max_right (p.1.1.2:ℝ) _).trans_lt ((le_max_right z _).trans_lt htd))
  have hJstrip (t : unitInterval) (h : t₀ ≤ (t:ℝ)) : t ∈ J := by
    apply hηJ
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |(t:ℝ) - 1| < η
    rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)]
    linarith
  let clamp : CappedCylinder U → CappedCylinder U := fun w =>
    ⟨(w.1.1,⟨min (w.1.2:ℝ) t₀, le_min w.1.2.2.1 htpos.le,
      (min_le_right _ _).trans ht₀.le⟩), Or.inl ((min_le_right _ _).trans_lt ht₀)⟩
  have hclampcont : Continuous clamp :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).min
        continuous_const).subtype_mk _)).subtype_mk _
  have hfix (w : CappedCylinder U) (hw : (w.1.2:ℝ) ≤ t₀) : clamp w = w :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (min_eq_left hw)))
  have hclamp_range (w : CappedCylinder U) : ((clamp w).1.2:ℝ) ≤ t₀ := min_le_right _ _
  have hclampK (w : CappedCylinder U) (hw : w ∈ K) : clamp w ∈ K := by
    by_cases hwt : (w.1.2:ℝ) ≤ t₀
    · rw [hfix w hwt]; exact hw
    · have htw := lt_of_not_ge hwt
      have hxO : w.1.1 ∈ O := by
        by_contra hno
        have hwb : w ∈ Bad := ⟨hw,hno⟩
        exact (not_le_of_gt ((le_max_left z _).trans_lt (htd.trans htw))) (hzBad w hwb)
      have hwV : w ∈ C.V₁ := by
        obtain ⟨w',hw',heq⟩ := hOJ ⟨hxO,hJstrip w.1.2 htw.le⟩
        exact (Subtype.ext heq : w'=w) ▸ hw'
      have hcV : clamp w ∈ C.V₁ := by
        have hstrip : t₀ ≤ ((clamp w).1.2:ℝ) := by
          change t₀ ≤ min (w.1.2:ℝ) t₀
          exact le_min htw.le le_rfl
        have hprod' : (clamp w).1 ∈ O ×ˢ J :=
          ⟨hxO,hJstrip (clamp w).1.2 hstrip⟩
        obtain ⟨w',hw',heq⟩ := hOJ hprod' 
        exact (Subtype.ext heq : w'=clamp w) ▸ hw'
      have hxU : w.1.1 ∈ U := (C.hV₁_sub hwV).2
      have hr : S.r_sm (clamp w) = S.r_sm w := by
        rw [C.hr_top_indep (clamp w) hcV (show (clamp w).1.1 ∈ U from hxU),
          C.hr_top_indep w hwV hxU]
      change (n ≤ R ∨ S.slabCut (n-R-1) ≤ S.r_sm (clamp w)) ∧
        S.r_sm (clamp w) ≤ S.slabCut (n+R)
      rw [hr]; exact hw
  let Kb : Set (CappedCylinder U) := K ∩ {w | (w.1.2:ℝ) ≤ t₀}
  have hKb : IsCompact Kb :=
    hK.inter_right (isClosed_le (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)) continuous_const)
  have hKb_ne : Kb.Nonempty := ⟨p.1,hp,hpt.le⟩
  obtain ⟨q,hq,hmax⟩ := hKb.exists_isMaxOn hKb_ne S.F_self_continuous.continuousOn
  have hq_lt := w2_height_lt_top_of_t_lt_one S (hq.2.trans_lt ht₀)
  let b : ℝ := (max (43/8:ℝ) (S.F_self q) + 11/2)/2
  have hb_low : (43/8:ℝ) < b := by
    dsimp [b]; linarith [le_max_left (43/8:ℝ) (S.F_self q)]
  have hb_hi : b < 11/2 := by
    dsimp [b]; linarith [max_lt (show (43/8:ℝ) < 11/2 by norm_num) hq_lt]
  have hb_F : S.F_self q ≤ b := by
    dsimp [b]; linarith [le_max_right (43/8:ℝ) (S.F_self q),hq_lt]
  have hclamp_sub (w : K) : clamp w.1 ∈ w2SlabSublevel S n R b :=
    ⟨hclampK w.1 w.2,(hmax (show clamp w.1 ∈ Kb from ⟨hclampK w.1 w.2,hclamp_range w.1⟩)).trans hb_F⟩
  have hp_b : p.1 ∈ w2SlabSublevel S n R b := ⟨hp,(hmax (show p.1 ∈ Kb from ⟨hp,hpt.le⟩)).trans hb_F⟩
  let π : K → w2SlabSublevel S n R b := fun w => ⟨clamp w.1,hclamp_sub w⟩
  refine ⟨b,hb_low,hb_hi,hp_b,π,(hclampcont.comp continuous_subtype_val).subtype_mk _,
    hfix p.1 hpt.le,?_⟩
  intro x hx
  exact hfix (cappedBottom U x) (show (0:ℝ) ≤ t₀ from htpos.le)

/-- A nonempty clopen color of a sublevel fixed at p cannot be
disjoint from the grounded bottom if it extends over the full chamber.
The compact top clamp supplies this implication without a proper-at-height
assumption on the real Morse function. -/
theorem w2_no_ungrounded_clopen_at_top_clamp
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ}
    (hground : ∀ w ∈ slabWindow S n R,
      (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedBottom U)).Nonempty)
    {b : ℝ} (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hp_b : p.1 ∈ w2SlabSublevel S n R b)
    (π : slabWindow S n R → w2SlabSublevel S n R b)
    (hπ : Continuous π) (hp_fix : (π ⟨p.1,hp⟩).1 = p.1)
    (hbot_fix : ∀ x : P, ∀ hx : cappedBottom U x ∈ slabWindow S n R,
      (π ⟨cappedBottom U x,hx⟩).1 = cappedBottom U x)
    (E : Set (w2SlabSublevel S n R b)) (hE : IsClopen E)
    (hbot : ∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R b,
      (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R b) ∉ E) :
    (⟨p.1,hp_b⟩ : w2SlabSublevel S n R b) ∉ E := by
  intro hpE
  let Q : Set (slabWindow S n R) := π ⁻¹' E
  have hQ : IsClopen Q := hE.preimage hπ
  have hpQ : (⟨p.1,hp⟩ : slabWindow S n R) ∈ Q := by
    change π ⟨p.1,hp⟩ ∈ E
    rw [show π ⟨p.1,hp⟩ = ⟨p.1,hp_b⟩ from Subtype.ext hp_fix]
    exact hpE
  obtain ⟨w,hwC,x,rfl⟩ := hground p.1 hp
  have hwK : cappedBottom U x ∈ slabWindow S n R := connectedComponentIn_subset _ _ hwC
  have hwCC : (⟨cappedBottom U x,hwK⟩ : slabWindow S n R) ∈
      connectedComponent (⟨p.1,hp⟩ : slabWindow S n R) := by
    rw [connectedComponentIn_eq_image hp] at hwC
    obtain ⟨w,hw,heq⟩ := hwC
    exact (Subtype.ext heq : w = ⟨cappedBottom U x,hwK⟩) ▸ hw
  have hwQ := hQ.connectedComponent_subset hpQ hwCC
  have hw_b : cappedBottom U x ∈ w2SlabSublevel S n R b := by
    rw [← hbot_fix x hwK]
    exact (π ⟨cappedBottom U x,hwK⟩).2
  change π ⟨cappedBottom U x,hwK⟩ ∈ E at hwQ
  rw [show π ⟨cappedBottom U x,hwK⟩ = ⟨cappedBottom U x,hw_b⟩ from
    Subtype.ext (hbot_fix x hwK)] at hwQ
  exact hbot x hw_b hwQ


/-- A genuine index-zero critical point has a clopen neighborhood at
some regular low sublevel, with no bottom-boundary point in that color.
Use the exact positive-square Morse chart and choose the height below
its spherical boundary, avoiding the finitely many chamber critical
values. -/
theorem exists_w2_marked_minimum_color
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
  refine ⟨a,ha_lo,ha.1,ha_hi,hreg,C,hp_a,hC,hpC,?_⟩
  intro x hx hmem
  obtain ⟨w,_,heq⟩ := hmem
  have hw0 := w.2.1
  change (0:ℝ) < (w.1.1.2:ℝ) at hw0
  rw [heq] at hw0
  exact (lt_irrefl (0:ℝ)) hw0

/-- Every index-zero critical point in a grounded compact downward
chamber gives rise to an actual merging index-one core. Start by
coloring its local minimum component, then sweep the finite critical
levels: extension all the way to the top contradicts cap-freeness. -/
theorem exists_w2_merging_core_of_min_in_grounded_slab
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
      (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
          (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C) ∧
      W2MergingCore5D S n R a b C := by
  obtain ⟨a,ha,_,ha_hi,hreg_a,C,hpa,hC,hmark,hbot⟩ :=
    exists_w2_marked_minimum_color S n R p hp hcrit hidx
  obtain ⟨b,hb_low,hb,hpb,π,hπ,hpfix,hbotfix⟩ := exists_w2_top_clamp_for_slab S C_col n R p hp
  have hab : a ≤ b := by linarith
  have hreg_b (q : CappedInterior U) (hq : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
      (_hqK : q.1 ∈ slabWindow S n R) : S.F_self q.1 ≠ b := by
    have h := S.self_indexed q hq
    have hi : ((S.critIdx q).1:ℝ) ≤ 5 := by
      exact_mod_cast (show (S.critIdx q).1 ≤ 5 by omega)
    intro he
    linarith [h.2]
  rcases w2_sweep_slab_colors_or_merging_core S heven ha hab hb hreg_a hreg_b C hC with hE | hM
  · obtain ⟨E,hE,hCE⟩ := hE
    have hbotE (x : P) (hx : cappedBottom U x ∈ w2SlabSublevel S n R b) :
        (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R b) ∉ E := by
      have hxa : cappedBottom U x ∈ w2SlabSublevel S n R a :=
        ⟨hx.1,by rw [S.F_self_bot]; exact ha.le⟩
      exact fun h => hbot x hxa ((hCE _ hxa hx).mp h)
    exact False.elim ((w2_no_ungrounded_clopen_at_top_clamp S hground p hp hpb
      π hπ hpfix hbotfix E hE hbotE) ((hCE _ hpa hpb).mpr hmark))
  · exact ⟨a,b,C,hpa,hC,hmark,hbot,hM⟩

#print axioms exists_w2_top_clamp_for_slab
#print axioms w2_no_ungrounded_clopen_at_top_clamp
#print axioms exists_w2_marked_minimum_color
#print axioms exists_w2_merging_core_of_min_in_grounded_slab

end Poincare4DModern.Outer
