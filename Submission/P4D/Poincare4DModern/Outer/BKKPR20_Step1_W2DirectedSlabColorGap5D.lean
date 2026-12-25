import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2DirectedSlabCoreAttachment5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Directed clopen incidence sweep on the actual capped cylinder. In
particular the reflected index-one cores detect original index-four
mergers, with marked maximum exclusivity and a critical-free gap. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

open private w2_directed_notCritical_of_chart_ne from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2DirectedSlabCoreAttachment5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

/-- The height sublevel inside a fixed compact radial chamber. -/
def w2DirectedSlabSublevel (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S)
    (n R : ℕ) (a : ℝ) : Set (CappedCylinder U) :=
  {w | w ∈ slabWindow S n R ∧ A.F_self w ≤ a}

theorem w2DirectedSlabSublevel_mono (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S)
    (n R : ℕ) {a b : ℝ} (hab : a ≤ b) :
    w2DirectedSlabSublevel S A n R a ⊆ w2DirectedSlabSublevel S A n R b :=
  fun _ hx => ⟨hx.1,hx.2.trans hab⟩

theorem isCompact_w2DirectedSlabSublevel (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S)
    (n R : ℕ) (a : ℝ) : IsCompact (w2DirectedSlabSublevel S A n R a) := by
  have hwin : IsCompact (slabWindow S n R) :=
    (S.sublevel_compact (n+R)).of_isClosed_subset (isClosed_slabWindow S n R) (fun _ h => h.2)
  exact hwin.inter_right (isClosed_le A.F_self_continuous continuous_const)

/-- A geometrically detected one-handle that joins two differently
colored parts of a lower regular sublevel. The core is the actual
embedded Morse disk with both boundary points at height a'. -/
def W2DirectedMergingCore5D (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S)
    (n R : ℕ) (a b : ℝ) (C : Set (w2DirectedSlabSublevel S A n R a)) : Prop :=
  ∃ (v ε : ℝ) (p : CappedInterior U) (e : unitDisk 1 → CappedInterior U),
    a ≤ v - ε ∧ 0 < ε ∧ v < b ∧
    IsCriticalPt 5 (A.F_self ∘ Subtype.val) p ∧ (A.critIdx p).1 = 1 ∧
    A.F_self p.1 = v ∧ e ⟨0,Metric.mem_closedBall_self zero_le_one⟩ = p ∧
    Topology.IsEmbedding e ∧
    (∀ u, (e u).1 ∈ slabWindow S n R ∧ A.F_self (e u).1 = v - ε * ‖u.1‖ ^ 2) ∧
    ∃ E : Set (w2DirectedSlabSublevel S A n R (v - ε)),
      IsClopen E ∧ W2ColorExtends C E ∧
      ∃ (u w : unitDisk 1) (hu : (e u).1 ∈ w2DirectedSlabSublevel S A n R (v-ε))
        (hw : (e w).1 ∈ w2DirectedSlabSublevel S A n R (v-ε)),
        (⟨(e u).1,hu⟩ : w2DirectedSlabSublevel S A n R (v-ε)) ∈ E ∧
        (⟨(e w).1,hw⟩ : w2DirectedSlabSublevel S A n R (v-ε)) ∉ E ∧
        ‖u.1‖ = 1 ∧ ‖w.1‖ = 1

/-- Any earlier coloring that extends to the one used to detect the
merger can accompany the same embedded core witness. -/
theorem W2DirectedMergingCore5D.of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a a' b : ℝ}
    {C : Set (w2DirectedSlabSublevel S A n R a)} {C' : Set (w2DirectedSlabSublevel S A n R a')}
    (haa' : a ≤ a') (hCC' : W2ColorExtends C C')
    (H : W2DirectedMergingCore5D S A n R a' b C') :
    W2DirectedMergingCore5D S A n R a b C := by
  obtain ⟨v,ε,p,e,ha,hε,hv,hp,hi,hF,hcenter,hemb,hcore,E,hE,hC'E,hends⟩ := H
  exact ⟨v,ε,p,e,haa'.trans ha,hε,hv,hp,hi,hF,hcenter,hemb,hcore,
    E,hE,hCC'.trans (w2DirectedSlabSublevel_mono S A n R haa') hC'E,hends⟩

theorem W2DirectedMergingCore5D.mono_upper
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a b b' : ℝ}
    {C : Set (w2DirectedSlabSublevel S A n R a)}
    (hbb' : b ≤ b') (H : W2DirectedMergingCore5D S A n R a b C) :
    W2DirectedMergingCore5D S A n R a b' C := by
  obtain ⟨v,ε,p,e,ha,hε,hv,hrest⟩ := H
  exact ⟨v,ε,p,e,ha,hε,hv.trans_le hbb',hrest⟩

/-- A regular height band extends all lower clopen colors. -/
theorem w2_directed_extend_slab_color_of_regular_band
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
      a ≤ A.F_self p.1 → A.F_self p.1 ≤ b → ¬ IsCriticalPt 5 (A.F_self ∘ Subtype.val) p)
    (C : Set (w2DirectedSlabSublevel S A n R a)) (hC : IsClopen C) :
    ∃ E : Set (w2DirectedSlabSublevel S A n R b), IsClopen E ∧ W2ColorExtends C E := by
  obtain ⟨H,_,hH₁,hHfix⟩ :=
    exists_w2_directed_regular_sublevel_retraction S
      A.F_self_continuous A.F_self_smooth_int A.F_self_bot A.F_self_top A.X_self hWalls ha hab hb
      (fun q hqK hqa hqb => (A.X_self_pos q).mpr (hreg q hqK hqa hqb))
  let π : w2DirectedSlabSublevel S A n R b → w2DirectedSlabSublevel S A n R a :=
    fun x => ⟨(H (1,x)).1,hH₁ x⟩
  have hπ₀ : Continuous (fun x : w2DirectedSlabSublevel S A n R b => (H (1,x)).1) :=
    continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨E,hE,hfix⟩ := w2_extend_clopen_of_retraction π (hπ₀.subtype_mk _)
    (fun x hx => congrArg Subtype.val (hHfix 1 x hx)) C hC
  exact ⟨E,hE,fun x hx hy => hfix ⟨x,hy⟩ hx⟩

/-- Cross a single actual critical level: either the lower coloring
extends, or this level has an embedded merging index-one core. -/
theorem w2_directed_extend_slab_color_or_merging_singleLevel
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    (k : Fin 6) {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ p : CappedInterior U,
      IsCriticalPt 5 (A.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ A.F_self p.1 → A.F_self p.1 ≤ b → A.F_self p.1 = v)
    (hne : ∃ p : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) p ∧
      p.1 ∈ slabWindow S n R ∧ A.F_self p.1 = v)
    (C : Set (w2DirectedSlabSublevel S A n R a)) (hC : IsClopen C) :
    (∃ E : Set (w2DirectedSlabSublevel S A n R b), IsClopen E ∧ W2ColorExtends C E) ∨
      W2DirectedMergingCore5D S A n R a b C := by
  obtain ⟨p,hp,hpK,hpv⟩ := hne
  have hnon : {p : CappedInterior U | IsCriticalPt 5 (A.F_self ∘ Subtype.val) p ∧
      p.1 ∈ slabWindow S n R ∧ a ≤ A.F_self p.1 ∧ A.F_self p.1 ≤ b}.Nonempty :=
    ⟨p,hp,hpK,by rw [hpv]; exact hav.le,by rw [hpv]; exact hvb.le⟩
  obtain ⟨N,ε,e,hε,haε,hbε,hemb,hdisj,hwin,hcenters,hheight,hBsub,π,hπ,hπfix⟩ :=
    exists_w2_directed_singleLevel_core_attachment S A hWalls k hv_band ha hav hvb hb hsingle hnon
  let z0 : unitDisk (5-k.1) := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  let core (i : Fin N) (u : unitDisk k.1) : CappedInterior U := e i (u,z0)
  let e' (i : Fin N) (u : unitDisk k.1) : CappedCylinder U := (core i u).1
  have hcore_cont (i : Fin N) : Continuous (core i) :=
    (hemb i).continuous.comp (continuous_id.prodMk continuous_const)
  have he' (i : Fin N) : Continuous (e' i) := continuous_subtype_val.comp (hcore_cont i)
  have hdisj' : Pairwise (Disjoint on fun i => Set.range (e' i)) := by
    intro i j hij
    change Disjoint (Set.range (e' i)) (Set.range (e' j))
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨w,heq⟩
    have heqw : core j w = core i u := Subtype.ext heq
    exact Set.disjoint_left.mp (hdisj hij) ⟨(u,z0),rfl⟩ ⟨(w,z0),heqw⟩
  let A_low := w2DirectedSlabSublevel S A n R (v-ε)
  have hattach : ∀ i (u : unitDisk k.1), e' i u ∈ A_low ↔ ‖u.1‖ = 1 := by
    intro i u
    have hnorm : ‖u.1‖ ≤ 1 := by
      have hu : u.1 ∈ Metric.closedBall (0 : Euc k.1) 1 := u.2
      rwa [Metric.mem_closedBall,dist_zero_right] at hu
    have hh : A.F_self (e' i u) = v - ε * ‖u.1‖ ^ 2 := hheight i u
    constructor
    · intro hu
      have hle : A.F_self (e' i u) ≤ v - ε := hu.2
      rw [hh] at hle
      have hs : 1 ≤ ‖u.1‖ ^ 2 := (mul_le_mul_iff_of_pos_left hε).mp (by linarith : ε * 1 ≤ ε * ‖u.1‖ ^ 2)
      nlinarith [norm_nonneg u.1]
    · intro hn
      exact ⟨hwin i (u,z0),by rw [hh,hn]; norm_num⟩
  have hreg : ∀ q : CappedInterior U, q.1 ∈ slabWindow S n R →
      a ≤ A.F_self q.1 → A.F_self q.1 ≤ v - ε → ¬ IsCriticalPt 5 (A.F_self ∘ Subtype.val) q :=
    fun q hqK hqa hqε hq => by linarith [hsingle q hq hqK hqa (by linarith)]
  obtain ⟨C',hC',hCC'⟩ :=
    w2_directed_extend_slab_color_of_regular_band S A hWalls ha haε.le (by linarith) hreg C hC
  rcases w2_extend_clopen_or_merging_one_core (isCompact_w2DirectedSlabSublevel S A n R (v-ε))
      e' he' hdisj' hattach C' hC' with hExt | hMerge
  · obtain ⟨E,hE,hEagree⟩ := hExt
    obtain ⟨F,hF,hFagree⟩ := w2_extend_clopen_of_retraction π hπ hπfix E hE
    refine Or.inl ⟨F,hF,hCC'.trans (w2DirectedSlabSublevel_mono S A n R haε.le) ?_⟩
    intro x hx hy
    have hB : x ∈ A_low ∪ ⋃ i, Set.range (e' i) := Or.inl hx
    exact (hFagree ⟨x,hy⟩ hB).trans (hEagree ⟨x,hB⟩ hx)
  · refine Or.inr ?_
    obtain ⟨hk, i, u, w, hu, hw, hcu, hcw, hnu, hnw⟩ := hMerge
    have hk' : k = (1 : Fin 6) := Fin.ext hk
    subst k
    let p' := core i ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    have hp' : p' ∈ {p : CappedInterior U | IsCriticalPt 5 (A.F_self ∘ Subtype.val) p ∧
        p.1 ∈ slabWindow S n R ∧ a ≤ A.F_self p.1 ∧ A.F_self p.1 ≤ b} := by
      rw [← hcenters]
      exact ⟨i,rfl⟩
    have hp'v : A.F_self p'.1 = v := hsingle p' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2
    have hp'idx : (A.critIdx p').1 = 1 := by
      have h := A.self_indexed p' hp'.1
      rw [hp'v] at h
      norm_num at hv_band
      have h1 : ((A.critIdx p').1 : ℝ) < 2 := by linarith [h.1,hv_band.2]
      have h2 : (0:ℝ) < ((A.critIdx p').1 : ℝ) := by linarith [h.2,hv_band.1]
      have h1' : (A.critIdx p').1 < 2 := by exact_mod_cast h1
      have h2' : 0 < (A.critIdx p').1 := by exact_mod_cast h2
      omega
    have hcore_emb : Topology.IsEmbedding (core i) := by
      letI : CompactSpace (unitDisk (1 : Fin 6).1) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 1) 1)
      have hinj : Injective (core i) := fun u w heq =>
        congrArg Prod.fst ((hemb i).injective (show e i (u,z0) = e i (w,z0) from heq))
      exact (hcore_cont i).isClosedEmbedding hinj |>.isEmbedding
    exact ⟨v,ε,p',core i,haε.le,hε,hvb,hp'.1,hp'idx,hp'v,rfl,hcore_emb,
      fun u => ⟨hwin i (u,z0),hheight i u⟩,C',hC',hCC',u,w,hu,hw,hcu,hcw,hnu,hnw⟩


/-- The finite set of actual interior critical values in an open height
band inside a compact chamber. -/
noncomputable def w2DirectedSlabCriticalValues
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) (n R : ℕ) (a b : ℝ) : Finset ℝ := by
  classical
  exact ((A.crit_in_sublevel_finite (n+R)).toFinset.filter
    (fun p => p.1 ∈ slabWindow S n R ∧ a < A.F_self p.1 ∧ A.F_self p.1 < b)).image
      (fun p => A.F_self p.1)

theorem mem_w2DirectedSlabCriticalValues_iff
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) (n R : ℕ) (a b v : ℝ) :
    v ∈ w2DirectedSlabCriticalValues S A n R a b ↔
      ∃ p : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) p ∧
        p.1 ∈ slabWindow S n R ∧ a < A.F_self p.1 ∧ A.F_self p.1 < b ∧ A.F_self p.1 = v := by
  classical
  unfold w2DirectedSlabCriticalValues
  constructor
  · intro h
    obtain ⟨p,hp,hpv⟩ := Finset.mem_image.mp h
    have hcrit := (A.crit_in_sublevel_finite (n+R)).mem_toFinset.mp (Finset.mem_filter.mp hp).1
    exact ⟨p,hcrit.1,(Finset.mem_filter.mp hp).2.1,(Finset.mem_filter.mp hp).2.2.1,
      (Finset.mem_filter.mp hp).2.2.2,hpv⟩
  · rintro ⟨p,hp,hpK,hpa,hpb,rfl⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr
      ⟨(A.crit_in_sublevel_finite (n+R)).mem_toFinset.mpr ⟨hp,hpK.2⟩,hpK,hpa,hpb⟩,rfl⟩

/-- The only index-zero critical point in this color is the designated one. -/
def W2DirectedOnlyMinInColor (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) (n R : ℕ)
    (a : ℝ) (p : CappedInterior U) (C : Set (w2DirectedSlabSublevel S A n R a)) : Prop :=
  ∀ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q →
    (A.critIdx q).1 = 0 → ∀ hq : q.1 ∈ w2DirectedSlabSublevel S A n R a,
      (⟨q.1,hq⟩ : w2DirectedSlabSublevel S A n R a) ∈ C → q = p

/-- When no new minimum is crossed, exclusivity is inherited by all
clopen extensions of the color. -/
theorem W2DirectedOnlyMinInColor.of_no_new
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a b : ℝ}
    {p : CappedInterior U} {C : Set (w2DirectedSlabSublevel S A n R a)}
    {E : Set (w2DirectedSlabSublevel S A n R b)}
    (H : W2DirectedOnlyMinInColor S A n R a p C) (hCE : W2ColorExtends C E)
    (hno : ∀ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q →
      (A.critIdx q).1 = 0 → q.1 ∈ w2DirectedSlabSublevel S A n R b → A.F_self q.1 ≤ a) :
    W2DirectedOnlyMinInColor S A n R b p E := by
  intro q hcrit hidx hq hqE
  have hqa : q.1 ∈ w2DirectedSlabSublevel S A n R a := ⟨hq.1,hno q hcrit hidx hq⟩
  exact H q hcrit hidx hqa ((hCE q.1 hqa hq).mp hqE)

/-- At a regular band the lower color still has exactly its original
possible index-zero critical point. -/
theorem w2_directed_extend_regular_color_only_min
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg : ∀ q : CappedInterior U, q.1 ∈ slabWindow S n R →
      a ≤ A.F_self q.1 → A.F_self q.1 ≤ b → ¬ IsCriticalPt 5 (A.F_self ∘ Subtype.val) q)
    (p : CappedInterior U) (C : Set (w2DirectedSlabSublevel S A n R a))
    (hC : IsClopen C) (hOnly : W2DirectedOnlyMinInColor S A n R a p C) :
    ∃ E : Set (w2DirectedSlabSublevel S A n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2DirectedOnlyMinInColor S A n R b p E := by
  obtain ⟨E,hE,hCE⟩ := w2_directed_extend_slab_color_of_regular_band S A hWalls ha hab hb hreg C hC
  refine ⟨E,hE,hCE,hOnly.of_no_new hCE ?_⟩
  intro q hq _ hqb
  by_contra hno
  exact hreg q hqb.1 (le_of_lt (lt_of_not_ge hno)) hqb.2 hq

/-- At a zero critical level, explicitly color every new core false,
then pull this color back by the genuine core retraction. New minima
are fixed by the retraction, and hence are absent from the color. -/
theorem w2_directed_extend_zeroLevel_color_only_min
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo (-(1/4:ℝ)) (1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ q : CappedInterior U,
      IsCriticalPt 5 (A.F_self ∘ Subtype.val) q → q.1 ∈ slabWindow S n R →
      a ≤ A.F_self q.1 → A.F_self q.1 ≤ b → A.F_self q.1 = v)
    (hne : ∃ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ A.F_self q.1 = v)
    (p : CappedInterior U) (C : Set (w2DirectedSlabSublevel S A n R a))
    (hC : IsClopen C) (hOnly : W2DirectedOnlyMinInColor S A n R a p C) :
    ∃ F : Set (w2DirectedSlabSublevel S A n R b), IsClopen F ∧ W2ColorExtends C F ∧
      W2DirectedOnlyMinInColor S A n R b p F := by
  obtain ⟨q,hq,hqK,hqv⟩ := hne
  have hnon : {q : CappedInterior U | IsCriticalPt 5 (A.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ a ≤ A.F_self q.1 ∧ A.F_self q.1 ≤ b}.Nonempty :=
    ⟨q,hq,hqK,by rw [hqv]; exact hav.le,by rw [hqv]; exact hvb.le⟩
  have hband : v ∈ Set.Ioo ((((0:Fin 6).1:ℕ):ℝ)-1/4) ((((0:Fin 6).1:ℕ):ℝ)+1/4) := by
    simpa using hv_band
  obtain ⟨N,ε,e,hε,haε,hbε,hemb,hdisj,hwin,hcenters,hheight,hBsub,π,hπ,hπfix⟩ :=
    exists_w2_directed_singleLevel_core_attachment S A hWalls (0:Fin 6) hband ha hav hvb hb hsingle hnon
  let z0 : unitDisk 5 := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  let u0 : unitDisk 0 := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  let core (i : Fin N) (u : unitDisk 0) : CappedInterior U := e i (u,z0)
  let K (i : Fin N) : Set (CappedCylinder U) := Set.range (fun u : unitDisk 0 => (core i u).1)
  letI : CompactSpace (unitDisk 0) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc 0) 1)
  have hK (i : Fin N) : IsCompact (K i) :=
    isCompact_range (continuous_subtype_val.comp ((hemb i).continuous.comp
      (continuous_id.prodMk continuous_const)))
  have hKd : Pairwise (Disjoint on K) := by
    intro i j hij
    change Disjoint (K i) (K j)
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨w,heq⟩
    exact Set.disjoint_left.mp (hdisj hij) ⟨(u,z0),rfl⟩ ⟨(w,z0),Subtype.ext heq⟩
  let A_low := w2DirectedSlabSublevel S A n R (v-ε)
  have hdisjA : ∀ i, Disjoint A_low (K i) := by
    intro i
    rw [Set.disjoint_left]
    rintro _ hx ⟨u,rfl⟩
    have h : A.F_self (core i u).1 ≤ v-ε := hx.2
    have hh : A.F_self (core i u).1 = v - ε * ‖u.1‖^2 := hheight i u
    have hu : u.1 = 0 := Subsingleton.elim _ _
    rw [hu,norm_zero] at hh
    norm_num at hh
    linarith
  have hreg : ∀ q : CappedInterior U, q.1 ∈ slabWindow S n R →
      a ≤ A.F_self q.1 → A.F_self q.1 ≤ v-ε → ¬ IsCriticalPt 5 (A.F_self ∘ Subtype.val) q :=
    fun q hqK hqa hqε hq => by linarith [hsingle q hq hqK hqa (by linarith)]
  obtain ⟨C',hC',hCC',hOnly'⟩ := w2_directed_extend_regular_color_only_min S A hWalls ha haε.le
    (by linarith) hreg p C hC hOnly
  obtain ⟨E,hE,hEagree,hEcore⟩ := w2_extend_clopen_across_compact_pieces
    (isCompact_w2DirectedSlabSublevel S A n R (v-ε)) K hK hKd C' hC' ∅
    (fun i x hx => False.elim (Set.disjoint_left.mp (hdisjA i) x.2 hx))
  obtain ⟨F,hF,hFagree⟩ := w2_extend_clopen_of_retraction π hπ hπfix E hE
  have hCE : W2ColorExtends C' F := by
    intro x hx hy
    have hB : x ∈ A_low ∪ ⋃ i, K i := Or.inl hx
    exact (hFagree ⟨x,hy⟩ hB).trans (hEagree ⟨x,hB⟩ hx)
  refine ⟨F,hF,hCC'.trans (w2DirectedSlabSublevel_mono S A n R haε.le) hCE,?_⟩
  intro q hq hqi hq_b hqF
  by_cases hql : A.F_self q.1 ≤ a
  · have hqa : q.1 ∈ w2DirectedSlabSublevel S A n R a := ⟨hq_b.1,hql⟩
    exact hOnly q hq hqi hqa (((hCC'.trans (w2DirectedSlabSublevel_mono S A n R haε.le) hCE) q.1 hqa hq_b).mp hqF)
  · have hnew : q ∈ {q : CappedInterior U | IsCriticalPt 5 (A.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ a ≤ A.F_self q.1 ∧ A.F_self q.1 ≤ b} :=
      ⟨hq,hq_b.1,(lt_of_not_ge hql).le,hq_b.2⟩
    rw [← hcenters] at hnew
    obtain ⟨i,heq⟩ := hnew
    have hqK : q.1 ∈ K i := ⟨u0,congrArg Subtype.val heq⟩
    have hqB : q.1 ∈ A_low ∪ ⋃ i, K i := Or.inr (Set.mem_iUnion.mpr ⟨i,hqK⟩)
    have hqE := (hFagree ⟨q.1,hq_b⟩ hqB).mp hqF
    exact False.elim ((hEcore i ⟨q.1,hqB⟩ hqK).mp hqE)

/-- No point lying below the marked minimum can enter the color by
extending over larger sublevels. -/
theorem w2_directed_color_lower_bound_of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a b c : ℝ}
    {C : Set (w2DirectedSlabSublevel S A n R a)} {E : Set (w2DirectedSlabSublevel S A n R b)}
    (hca : c ≤ a) (hCE : W2ColorExtends C E)
    (hC : ∀ x : w2DirectedSlabSublevel S A n R a, x ∈ C → c ≤ A.F_self x.1) :
    ∀ x : w2DirectedSlabSublevel S A n R b, x ∈ E → c ≤ A.F_self x.1 := by
  intro x hx
  by_contra! hn
  have hxa : x.1 ∈ w2DirectedSlabSublevel S A n R a := ⟨x.2.1,hn.le.trans hca⟩
  exact (not_le_of_gt hn) (hC ⟨x.1,hxa⟩ ((hCE x.1 hxa x.2).mp hx))

def W2DirectedMergingCoreExclusiveGap5D (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S)
    (n R : ℕ) (a b : ℝ) (minPt : CappedInterior U) (C : Set (w2DirectedSlabSublevel S A n R a)) : Prop :=
  ∃ (v ε : ℝ) (p : CappedInterior U) (e : unitDisk 1 → CappedInterior U),
    a ≤ v - ε ∧ 0 < ε ∧ v < b ∧
    IsCriticalPt 5 (A.F_self ∘ Subtype.val) p ∧ (A.critIdx p).1 = 1 ∧
    A.F_self p.1 = v ∧ e ⟨0,Metric.mem_closedBall_self zero_le_one⟩ = p ∧
    Topology.IsEmbedding e ∧
    (∀ u, (e u).1 ∈ slabWindow S n R ∧ A.F_self (e u).1 = v - ε * ‖u.1‖ ^ 2) ∧
    (∀ q : CappedInterior U, q.1 ∈ slabWindow S n R →
      v-ε ≤ A.F_self q.1 → A.F_self q.1 < v → ¬ IsCriticalPt 5 (A.F_self ∘ Subtype.val) q) ∧
    ∃ E : Set (w2DirectedSlabSublevel S A n R (v - ε)),
      IsClopen E ∧ W2ColorExtends C E ∧
      W2DirectedOnlyMinInColor S A n R (v-ε) minPt E ∧
      ∃ (u w : unitDisk 1) (hu : (e u).1 ∈ w2DirectedSlabSublevel S A n R (v-ε))
        (hw : (e w).1 ∈ w2DirectedSlabSublevel S A n R (v-ε)),
        (⟨(e u).1,hu⟩ : w2DirectedSlabSublevel S A n R (v-ε)) ∈ E ∧
        (⟨(e w).1,hw⟩ : w2DirectedSlabSublevel S A n R (v-ε)) ∉ E ∧
        ‖u.1‖ = 1 ∧ ‖w.1‖ = 1


/-- Exclusivity belongs to the detected lower color and survives
prepending any earlier extension. -/
theorem W2DirectedMergingCoreExclusiveGap5D.of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a a' b : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2DirectedSlabSublevel S A n R a)} {C' : Set (w2DirectedSlabSublevel S A n R a')}
    (haa' : a ≤ a') (hCC' : W2ColorExtends C C')
    (H : W2DirectedMergingCoreExclusiveGap5D S A n R a' b minPt C') :
    W2DirectedMergingCoreExclusiveGap5D S A n R a b minPt C := by
  obtain ⟨v,ε,p,e,ha,hε,hv,hp,hi,hF,hcenter,hemb,hcore,hGap,E,hE,hC'E,hOnly,hends⟩ := H
  exact ⟨v,ε,p,e,haa'.trans ha,hε,hv,hp,hi,hF,hcenter,hemb,hcore,hGap,
    E,hE,hCC'.trans (w2DirectedSlabSublevel_mono S A n R haa') hC'E,hOnly,hends⟩

theorem W2DirectedMergingCoreExclusiveGap5D.mono_upper
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a b b' : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2DirectedSlabSublevel S A n R a)}
    (hbb' : b ≤ b') (H : W2DirectedMergingCoreExclusiveGap5D S A n R a b minPt C) :
    W2DirectedMergingCoreExclusiveGap5D S A n R a b' minPt C := by
  obtain ⟨v,ε,p,e,ha,hε,hv,hrest⟩ := H
  exact ⟨v,ε,p,e,ha,hε,hv.trans_le hbb',hrest⟩

/-- At any critical level either the original marked-minimum color
extends with exclusivity, or a merging index-one core is detected with
the same exclusivity on its lower attaching sublevel. -/
theorem w2_directed_extend_color_only_min_or_merging_singleLevel_gap
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    (k : Fin 6) {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q →
      q.1 ∈ slabWindow S n R → a ≤ A.F_self q.1 → A.F_self q.1 ≤ b → A.F_self q.1 = v)
    (hne : ∃ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ A.F_self q.1 = v)
    (p : CappedInterior U) (C : Set (w2DirectedSlabSublevel S A n R a))
    (hC : IsClopen C) (hOnly : W2DirectedOnlyMinInColor S A n R a p C) :
    (∃ F : Set (w2DirectedSlabSublevel S A n R b), IsClopen F ∧ W2ColorExtends C F ∧
      W2DirectedOnlyMinInColor S A n R b p F) ∨ W2DirectedMergingCoreExclusiveGap5D S A n R a b p C := by
  by_cases hk : k.1 = 0
  · have hband : v ∈ Set.Ioo (-(1/4:ℝ)) (1/4) := by simpa [hk] using hv_band
    exact Or.inl (w2_directed_extend_zeroLevel_color_only_min S A hWalls hband ha hav hvb hb hsingle hne p C hC hOnly)
  · have hno : ∀ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q →
        (A.critIdx q).1 = 0 → q.1 ∈ w2DirectedSlabSublevel S A n R b → A.F_self q.1 ≤ a := by
      intro q hq hqi hqb
      by_contra hn
      have hv := hsingle q hq hqb.1 (lt_of_not_ge hn).le hqb.2
      have hh := A.self_indexed q hq
      rw [hv,hqi] at hh
      have hki : (1:ℝ) ≤ (k.1:ℝ) := by exact_mod_cast (show 1 ≤ k.1 by omega)
      norm_num at hh
      linarith [hv_band.1,hh.2]
    rcases w2_directed_extend_slab_color_or_merging_singleLevel S A hWalls k hv_band ha hav hvb hb hsingle hne C hC
      with hExt | hM
    · obtain ⟨F,hF,hCF⟩ := hExt
      exact Or.inl ⟨F,hF,hCF,hOnly.of_no_new hCF hno⟩
    · obtain ⟨v',ε,q,e,ha',hε,hv',hq,hi,hF,hcenter,hemb,hcore,E,hE,hCE,hends⟩ := hM
      have hOnly' : W2DirectedOnlyMinInColor S A n R (v'-ε) p E :=
        hOnly.of_no_new hCE (fun q hq hqi hqE => hno q hq hqi
          ⟨hqE.1,hqE.2.trans (by linarith)⟩)
      have hqK : q.1 ∈ slabWindow S n R := by
        rw [← hcenter]
        exact (hcore _).1
      have hv'v : v' = v := by
        have H := hsingle q hq hqK (by rw [hF]; linarith) (by rw [hF]; exact hv'.le)
        exact hF.symm.trans H
      have hGap (r : CappedInterior U) (hrK : r.1 ∈ slabWindow S n R)
          (hrlo : v'-ε ≤ A.F_self r.1) (hrhi : A.F_self r.1 < v')
          (hr : IsCriticalPt 5 (A.F_self ∘ Subtype.val) r) : False := by
        have H := hsingle r hr hrK (ha'.trans hrlo) (hrhi.le.trans hv'.le)
        linarith
      exact Or.inr ⟨v',ε,q,e,ha',hε,hv',hq,hi,hF,hcenter,hemb,hcore,hGap,E,hE,hCE,hOnly',hends⟩

theorem w2_directed_sweep_only_min_or_merging_core_gap
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg_a : ∀ p : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → A.F_self p.1 ≠ a)
    (hreg_b : ∀ p : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → A.F_self p.1 ≠ b)
    (minPt : CappedInterior U) (C : Set (w2DirectedSlabSublevel S A n R a)) (hC : IsClopen C)
    (hOnly : W2DirectedOnlyMinInColor S A n R a minPt C) :
    (∃ E : Set (w2DirectedSlabSublevel S A n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2DirectedOnlyMinInColor S A n R b minPt E) ∨
      W2DirectedMergingCoreExclusiveGap5D S A n R a b minPt C := by
  classical
  let Q (a : ℝ) (C : Set (w2DirectedSlabSublevel S A n R a)) : Prop :=
    (∃ E : Set (w2DirectedSlabSublevel S A n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2DirectedOnlyMinInColor S A n R b minPt E) ∨
      W2DirectedMergingCoreExclusiveGap5D S A n R a b minPt C
  suffices H : ∀ m : ℕ, ∀ a : ℝ, -(1/2:ℝ) < a → a ≤ b →
      (∀ p : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) p →
        p.1 ∈ slabWindow S n R → A.F_self p.1 ≠ a) →
      ∀ C : Set (w2DirectedSlabSublevel S A n R a), IsClopen C →
      W2DirectedOnlyMinInColor S A n R a minPt C →
      (w2DirectedSlabCriticalValues S A n R a b).card ≤ m → Q a C from
    H _ a ha hab hreg_a C hC hOnly le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a' ha' hab' hreg_a' C' hC' hOnly' hN
    let T := w2DirectedSlabCriticalValues S A n R a' b
    by_cases hne : T.Nonempty
    · let v := T.min' hne
      have hv : v ∈ T := Finset.min'_mem _ _
      have hv_min : ∀ x ∈ T, v ≤ x := fun x hx => Finset.min'_le _ _ hx
      obtain ⟨p,hp,hpK,hpa,hpb,hpv⟩ := (mem_w2DirectedSlabCriticalValues_iff S A n R a' b v).mp hv
      have hav : a' < v := hpv ▸ hpa
      have hvb : v < b := hpv ▸ hpb
      have hgap : ∃ c : ℝ, v < c ∧ c ≤ b ∧ ∀ x ∈ T, x ≠ v → c ≤ x := by
        by_cases hr : (T.erase v).Nonempty
        · let c := (T.erase v).min' hr
          have hc : c ∈ T.erase v := Finset.min'_mem _ _
          have hcT := (Finset.mem_erase.mp hc).2
          have hcv := (Finset.mem_erase.mp hc).1
          obtain ⟨q,_,_,_,hqb,hqc⟩ := (mem_w2DirectedSlabCriticalValues_iff S A n R a' b c).mp hcT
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
          IsCriticalPt 5 (A.F_self ∘ Subtype.val) q → q.1 ∈ slabWindow S n R →
          a' ≤ A.F_self q.1 → A.F_self q.1 ≤ u → A.F_self q.1 = v := by
        intro q hq hqK hqa hqu
        have hqT : A.F_self q.1 ∈ T :=
          (mem_w2DirectedSlabCriticalValues_iff S A n R a' b _).mpr
            ⟨q,hq,hqK,lt_of_le_of_ne hqa (hreg_a' q hq hqK).symm,hqu.trans_lt hub,rfl⟩
        by_contra hn
        exact (not_lt_of_ge (hc_next _ hqT hn)) (hqu.trans_lt huc)
      have hreg_u : ∀ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q →
          q.1 ∈ slabWindow S n R → A.F_self q.1 ≠ u := by
        intro q hq hqK hqu
        have hs := hsingle q hq hqK (by rw [hqu];exact hau.le) hqu.le
        exact (ne_of_lt hvu) (hs.symm.trans hqu)
      let k := A.critIdx p
      have hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4) :=
        hpv ▸ A.self_indexed p hp
      rcases w2_directed_extend_color_only_min_or_merging_singleLevel_gap S A hWalls k hv_band
          ha' hav hvu (hub.trans hb) hsingle ⟨p,hp,hpK,hpv⟩ minPt C' hC' hOnly' with hExt | hMerge
      · obtain ⟨D',hD',hCC',hOnlyD⟩ := hExt
        have hsub : w2DirectedSlabCriticalValues S A n R u b ⊆ T.erase v := by
          intro x hx
          obtain ⟨q,hq,hqK,hqu,hqb,hqx⟩ := (mem_w2DirectedSlabCriticalValues_iff S A n R u b x).mp hx
          refine Finset.mem_erase.mpr ⟨?_,?_⟩
          · intro hxv
            have hqv : A.F_self q.1 = v := hqx.trans hxv
            linarith
          · exact (mem_w2DirectedSlabCriticalValues_iff S A n R a' b x).mpr
              ⟨q,hq,hqK,hau.trans hqu,hqb,hqx⟩
        have hcard_lt : (w2DirectedSlabCriticalValues S A n R u b).card < m :=
          (Finset.card_le_card hsub).trans_lt ((Finset.card_erase_lt_of_mem hv).trans_le hN)
        have hQ := ih _ hcard_lt u (ha'.trans hau) hub.le hreg_u D' hD' hOnlyD le_rfl
        rcases hQ with hE | hM
        · obtain ⟨E,hE,hDE,hOnlyE⟩ := hE
          exact Or.inl ⟨E,hE,hCC'.trans (w2DirectedSlabSublevel_mono S A n R hau.le) hDE,hOnlyE⟩
        · exact Or.inr (hM.of_extension hau.le hCC')
      · exact Or.inr (hMerge.mono_upper hub.le)
    · have hno : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
            a' ≤ A.F_self p.1 → A.F_self p.1 ≤ b → ¬ IsCriticalPt 5 (A.F_self ∘ Subtype.val) p := by
        intro p hpK hpa hpb hp
        exact hne ⟨A.F_self p.1,(mem_w2DirectedSlabCriticalValues_iff S A n R a' b _).mpr
          ⟨p,hp,hpK,lt_of_le_of_ne hpa (hreg_a' p hp hpK).symm,
            lt_of_le_of_ne hpb (hreg_b p hp hpK),rfl⟩⟩
      exact Or.inl (w2_directed_extend_regular_color_only_min S A hWalls ha' hab' hb hno minPt C' hC' hOnly')

theorem exists_w2_directed_marked_minimum_exclusive_color_bound
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) (n R : ℕ)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (A.F_self ∘ Subtype.val) p)
    (hidx : (A.critIdx p).1 = 0) :
    ∃ (a : ℝ), -(1/2:ℝ) < a ∧ A.F_self p.1 < a ∧ a < 3/4 ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q →
        q.1 ∈ slabWindow S n R → A.F_self q.1 ≠ a) ∧
      ∃ (C : Set (w2DirectedSlabSublevel S A n R a))
        (hp_a : p.1 ∈ w2DirectedSlabSublevel S A n R a),
        IsClopen C ∧ (⟨p.1,hp_a⟩ : w2DirectedSlabSublevel S A n R a) ∈ C ∧
        W2DirectedOnlyMinInColor S A n R a p C ∧
        (∀ x : w2DirectedSlabSublevel S A n R a, x ∈ C → A.F_self p.1 ≤ A.F_self x.1) ∧
        (∀ x : CappedCylinder U, ∀ hx : x ∈ w2DirectedSlabSublevel S A n R a,
          x ∉ CappedInterior U → (⟨x,hx⟩ : w2DirectedSlabSublevel S A n R a) ∉ C) := by
  classical
  obtain ⟨φ,hps,hzero,hφ,hφs,hquad₀⟩ := A.chart_ex p hcrit
  have hquad (y : Euc 5) (hy : y ∈ φ.target) :
      A.F_self (φ.symm y).1 = A.F_self p.1 + morseQuad 0 5 y := by
    simpa only [hidx] using hquad₀ y hy
  have hquad' (y : Euc 5) (hy : y ∈ φ.target) :
      A.F_self (φ.symm y).1 = A.F_self p.1 + ‖y‖ ^ 2 := by
    have hz : negNormSq 0 5 y = 0 := by simp [negNormSq]
    have hs := negNormSq_add_posNormSq 0 5 y
    rw [hz,zero_add] at hs
    rw [hquad y hy,morseQuad_eq_pos_sub_neg,hz,sub_zero,hs]
  have h0 : (0:Euc 5) ∈ φ.target := hzero ▸ φ.map_source hps
  obtain ⟨r,hr,hrball⟩ := Metric.isOpen_iff.mp φ.open_target _ h0
  let ρ : ℝ := r/2
  have hρ : 0 < ρ := half_pos hr
  have hcb : Metric.closedBall (0:Euc 5) ρ ⊆ φ.target :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrball
  have hp_lt : A.F_self p.1 < 1/4 := by
    have h := A.self_indexed p hcrit
    rw [hidx] at h
    simpa using h.2
  let a_max := min (3/4:ℝ) (A.F_self p.1 + ρ^2/2)
  have ha_max : A.F_self p.1 < a_max := lt_min (by linarith) (by
    have : 0 < ρ^2 := sq_pos_of_pos hρ; linarith)
  let vals : Finset ℝ := (A.crit_in_sublevel_finite (n+R)).toFinset.image (fun q => A.F_self q.1)
  obtain ⟨a,ha,hnot⟩ := (Set.Ioo_infinite ha_max).exists_notMem_finset vals
  have ha_lo : -(1/2:ℝ) < a := (A.F_self_int_bounds p).1.trans ha.1
  have ha_hi : a < 3/4 := ha.2.trans_le (min_le_left _ _)
  have ha_sphere : a < A.F_self p.1 + ρ^2 := by
    have ha' := ha.2.trans_le (min_le_right (3/4:ℝ) (A.F_self p.1+ρ^2/2))
    nlinarith only [ha',sq_pos_of_pos hρ]
  have hreg (q : CappedInterior U) (hq : IsCriticalPt 5 (A.F_self ∘ Subtype.val) q)
      (hqK : q.1 ∈ slabWindow S n R) : A.F_self q.1 ≠ a := fun hqa =>
    hnot (Finset.mem_image.mpr ⟨q,(A.crit_in_sublevel_finite (n+R)).mem_toFinset.mpr ⟨hq,hqK.2⟩,hqa⟩)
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
  let A_low := w2DirectedSlabSublevel S A n R a
  let C : Set A_low := Subtype.val ⁻¹' Cap
  have hC_eq : C = Subtype.val ⁻¹' CapOpen := by
    ext x; constructor
    · rintro ⟨w,⟨y,hy,rfl⟩,heq⟩
      have hF := hquad' y (hcb hy)
      have hxF : A.F_self p.1 + ‖y‖^2 ≤ a := by
        rw [← hF,heq]
        exact x.2.2
      have hyn : ‖y‖ < ρ := by nlinarith only [hxF,ha_sphere,norm_nonneg y,hρ]
      exact ⟨φ.symm y,⟨y,by rwa [Metric.mem_ball,dist_zero_right],rfl⟩,heq⟩
    · rintro ⟨w,⟨y,hy,rfl⟩,heq⟩
      exact ⟨φ.symm y,⟨y,Metric.ball_subset_closedBall hy,rfl⟩,heq⟩
  have hC : IsClopen C := ⟨hCap.isClosed.preimage continuous_subtype_val,
    hC_eq ▸ hCapOpen.preimage continuous_subtype_val⟩
  have hp_a : p.1 ∈ A_low := ⟨hp,ha.1.le⟩
  have hpC : (⟨p.1,hp_a⟩ : A_low) ∈ C := by
    exact ⟨p,⟨0,Metric.mem_closedBall_self hρ.le,by rw [← hzero,φ.left_inv hps]⟩,rfl⟩
  have hOnly : W2DirectedOnlyMinInColor S A n R a p C := by
    intro q hq _ hqa hqC
    rcases hqC with ⟨w,⟨y,hy,rfl⟩,heq⟩
    have hq_eq : φ.symm y = q := Subtype.ext heq
    have hqs : q ∈ φ.source := hq_eq ▸ φ.map_target (hcb hy)
    by_contra hn
    exact (w2_directed_notCritical_of_chart_ne S A hps hzero hφ hφs hquad hqs hn) hq
  have hbound (x : w2DirectedSlabSublevel S A n R a) (hx : x ∈ C) : A.F_self p.1 ≤ A.F_self x.1 := by
    rcases hx with ⟨w,⟨y,hy,rfl⟩,heq⟩
    rw [← heq,hquad' y (hcb hy)]
    linarith [sq_nonneg ‖y‖]
  refine ⟨a,ha_lo,ha.1,ha_hi,hreg,C,hp_a,hC,hpC,hOnly,hbound,?_⟩
  intro x hx hnot hmem
  obtain ⟨w,_,heq⟩ := hmem
  have hw : w.1 = x := heq
  exact hnot (hw ▸ w.2)

#print axioms w2_directed_sweep_only_min_or_merging_core_gap
#print axioms exists_w2_directed_marked_minimum_exclusive_color_bound

end Poincare4DModern.Outer
