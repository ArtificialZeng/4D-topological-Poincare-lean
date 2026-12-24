import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColor5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite-height sweep of clopen colors in a downward-trapping radial
chamber. The actual critical-level Morse attachments are used, not an
assumed graph decomposition. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Extension

variable {X : Type*} {A B D : Set X}

/-- The coloring D agrees with C on common points of their domains. -/
def W2ColorExtends (C : Set A) (E : Set B) : Prop :=
  ∀ (x : X) (hx : x ∈ A) (hy : x ∈ B), (⟨x,hy⟩ : B) ∈ E ↔ (⟨x,hx⟩ : A) ∈ C

theorem W2ColorExtends.trans {C : Set A} {E : Set B} {F : Set D}
    (hAB : A ⊆ B) (hCE : W2ColorExtends C E) (hEF : W2ColorExtends E F) :
    W2ColorExtends C F := fun x hx hy =>
  (hEF x (hAB hx) hy).trans (hCE x hx (hAB hx))

end Extension

section Chamber

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}

/-- The height sublevel inside a fixed compact radial chamber. -/
def w2SlabSublevel (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) (a : ℝ) : Set (CappedCylinder U) :=
  {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ a}

theorem w2SlabSublevel_mono (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) {a b : ℝ} (hab : a ≤ b) :
    w2SlabSublevel S n R a ⊆ w2SlabSublevel S n R b :=
  fun _ hx => ⟨hx.1,hx.2.trans hab⟩

theorem isCompact_w2SlabSublevel (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) (a : ℝ) : IsCompact (w2SlabSublevel S n R a) := by
  have hwin : IsCompact (slabWindow S n R) :=
    (S.sublevel_compact (n+R)).of_isClosed_subset (isClosed_slabWindow S n R) (fun _ h => h.2)
  exact hwin.inter_right (isClosed_le S.F_self_continuous continuous_const)

/-- A geometrically detected one-handle that joins two differently
colored parts of a lower regular sublevel. The core is the actual
embedded Morse disk with both boundary points at height a'. -/
def W2MergingCore5D (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) (a b : ℝ) (C : Set (w2SlabSublevel S n R a)) : Prop :=
  ∃ (v ε : ℝ) (p : CappedInterior U) (e : unitDisk 1 → CappedInterior U),
    a ≤ v - ε ∧ 0 < ε ∧ v < b ∧
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ (S.critIdx p).1 = 1 ∧
    S.F_self p.1 = v ∧ e ⟨0,Metric.mem_closedBall_self zero_le_one⟩ = p ∧
    Topology.IsEmbedding e ∧
    (∀ u, (e u).1 ∈ slabWindow S n R ∧ S.F_self (e u).1 = v - ε * ‖u.1‖ ^ 2) ∧
    ∃ E : Set (w2SlabSublevel S n R (v - ε)),
      IsClopen E ∧ W2ColorExtends C E ∧
      ∃ (u w : unitDisk 1) (hu : (e u).1 ∈ w2SlabSublevel S n R (v-ε))
        (hw : (e w).1 ∈ w2SlabSublevel S n R (v-ε)),
        (⟨(e u).1,hu⟩ : w2SlabSublevel S n R (v-ε)) ∈ E ∧
        (⟨(e w).1,hw⟩ : w2SlabSublevel S n R (v-ε)) ∉ E ∧
        ‖u.1‖ = 1 ∧ ‖w.1‖ = 1

/-- Any earlier coloring that extends to the one used to detect the
merger can accompany the same embedded core witness. -/
theorem W2MergingCore5D.of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a a' b : ℝ}
    {C : Set (w2SlabSublevel S n R a)} {C' : Set (w2SlabSublevel S n R a')}
    (haa' : a ≤ a') (hCC' : W2ColorExtends C C')
    (H : W2MergingCore5D S n R a' b C') :
    W2MergingCore5D S n R a b C := by
  obtain ⟨v,ε,p,e,ha,hε,hv,hp,hi,hF,hcenter,hemb,hcore,E,hE,hC'E,hends⟩ := H
  exact ⟨v,ε,p,e,haa'.trans ha,hε,hv,hp,hi,hF,hcenter,hemb,hcore,
    E,hE,hCC'.trans (w2SlabSublevel_mono S n R haa') hC'E,hends⟩

theorem W2MergingCore5D.mono_upper
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a b b' : ℝ}
    {C : Set (w2SlabSublevel S n R a)}
    (hbb' : b ≤ b') (H : W2MergingCore5D S n R a b C) :
    W2MergingCore5D S n R a b' C := by
  obtain ⟨v,ε,p,e,ha,hε,hv,hrest⟩ := H
  exact ⟨v,ε,p,e,ha,hε,hv.trans_le hbb',hrest⟩

/-- A regular height band extends all lower clopen colors. -/
theorem w2_extend_slab_color_of_regular_band
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C) :
    ∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E := by
  obtain ⟨H,_,hH₁,hHfix⟩ :=
    (exists_wallTrapped_regular_sublevel_deformationRetract S heven ha hab hb hreg).1
  let π : w2SlabSublevel S n R b → w2SlabSublevel S n R a :=
    fun x => ⟨(H (1,x)).1,hH₁ x⟩
  have hπ₀ : Continuous (fun x : w2SlabSublevel S n R b => (H (1,x)).1) :=
    continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨E,hE,hfix⟩ := w2_extend_clopen_of_retraction π (hπ₀.subtype_mk _)
    (fun x hx => congrArg Subtype.val (hHfix 1 x hx)) C hC
  exact ⟨E,hE,fun x hx hy => hfix ⟨x,hy⟩ hx⟩

/-- Cross a single actual critical level: either the lower coloring
extends, or this level has an embedded merging index-one core. -/
theorem w2_extend_slab_color_or_merging_singleLevel
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    (k : Fin 6) {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ p : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → S.F_self p.1 = v)
    (hne : ∃ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
      p.1 ∈ slabWindow S n R ∧ S.F_self p.1 = v)
    (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C) :
    (∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E) ∨
      W2MergingCore5D S n R a b C := by
  obtain ⟨p,hp,hpK,hpv⟩ := hne
  have hnon : {p : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
      p.1 ∈ slabWindow S n R ∧ a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}.Nonempty :=
    ⟨p,hp,hpK,by rw [hpv]; exact hav.le,by rw [hpv]; exact hvb.le⟩
  obtain ⟨N,ε,e,hε,haε,hbε,hemb,hdisj,hwin,hcenters,hheight,hBsub,π,hπ,hπfix⟩ :=
    exists_w2_singleLevel_core_attachment S heven k hv_band ha hav hvb hb hsingle hnon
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
  let A := w2SlabSublevel S n R (v-ε)
  have hattach : ∀ i (u : unitDisk k.1), e' i u ∈ A ↔ ‖u.1‖ = 1 := by
    intro i u
    have hnorm : ‖u.1‖ ≤ 1 := by
      have hu : u.1 ∈ Metric.closedBall (0 : Euc k.1) 1 := u.2
      rwa [Metric.mem_closedBall,dist_zero_right] at hu
    have hh : S.F_self (e' i u) = v - ε * ‖u.1‖ ^ 2 := hheight i u
    constructor
    · intro hu
      have hle : S.F_self (e' i u) ≤ v - ε := hu.2
      rw [hh] at hle
      have hs : 1 ≤ ‖u.1‖ ^ 2 := (mul_le_mul_iff_of_pos_left hε).mp (by linarith : ε * 1 ≤ ε * ‖u.1‖ ^ 2)
      nlinarith [norm_nonneg u.1]
    · intro hn
      exact ⟨hwin i (u,z0),by rw [hh,hn]; norm_num⟩
  have hreg : ∀ q : CappedInterior U, q.1 ∈ slabWindow S n R →
      a ≤ S.F_self q.1 → S.F_self q.1 ≤ v - ε → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q :=
    fun q hqK hqa hqε hq => by linarith [hsingle q hq hqK hqa (by linarith)]
  obtain ⟨C',hC',hCC'⟩ :=
    w2_extend_slab_color_of_regular_band S heven ha haε.le (by linarith) hreg C hC
  rcases w2_extend_clopen_or_merging_one_core (isCompact_w2SlabSublevel S n R (v-ε))
      e' he' hdisj' hattach C' hC' with hExt | hMerge
  · obtain ⟨E,hE,hEagree⟩ := hExt
    obtain ⟨F,hF,hFagree⟩ := w2_extend_clopen_of_retraction π hπ hπfix E hE
    refine Or.inl ⟨F,hF,hCC'.trans (w2SlabSublevel_mono S n R haε.le) ?_⟩
    intro x hx hy
    have hB : x ∈ A ∪ ⋃ i, Set.range (e' i) := Or.inl hx
    exact (hFagree ⟨x,hy⟩ hB).trans (hEagree ⟨x,hB⟩ hx)
  · refine Or.inr ?_
    obtain ⟨hk, i, u, w, hu, hw, hcu, hcw, hnu, hnw⟩ := hMerge
    have hk' : k = (1 : Fin 6) := Fin.ext hk
    subst k
    let p' := core i ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    have hp' : p' ∈ {p : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
        p.1 ∈ slabWindow S n R ∧ a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b} := by
      rw [← hcenters]
      exact ⟨i,rfl⟩
    have hp'v : S.F_self p'.1 = v := hsingle p' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2
    have hp'idx : (S.critIdx p').1 = 1 := by
      have h := S.self_indexed p' hp'.1
      rw [hp'v] at h
      norm_num at hv_band
      have h1 : ((S.critIdx p').1 : ℝ) < 2 := by linarith [h.1,hv_band.2]
      have h2 : (0:ℝ) < ((S.critIdx p').1 : ℝ) := by linarith [h.2,hv_band.1]
      have h1' : (S.critIdx p').1 < 2 := by exact_mod_cast h1
      have h2' : 0 < (S.critIdx p').1 := by exact_mod_cast h2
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
noncomputable def w2SlabCriticalValues
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ) (a b : ℝ) : Finset ℝ := by
  classical
  exact ((S.crit_in_sublevel_finite (n+R)).toFinset.filter
    (fun p => p.1 ∈ slabWindow S n R ∧ a < S.F_self p.1 ∧ S.F_self p.1 < b)).image
      (fun p => S.F_self p.1)

theorem mem_w2SlabCriticalValues_iff
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ) (a b v : ℝ) :
    v ∈ w2SlabCriticalValues S n R a b ↔
      ∃ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
        p.1 ∈ slabWindow S n R ∧ a < S.F_self p.1 ∧ S.F_self p.1 < b ∧ S.F_self p.1 = v := by
  classical
  unfold w2SlabCriticalValues
  constructor
  · intro h
    obtain ⟨p,hp,hpv⟩ := Finset.mem_image.mp h
    have hcrit := (S.crit_in_sublevel_finite (n+R)).mem_toFinset.mp (Finset.mem_filter.mp hp).1
    exact ⟨p,hcrit.1,(Finset.mem_filter.mp hp).2.1,(Finset.mem_filter.mp hp).2.2.1,
      (Finset.mem_filter.mp hp).2.2.2,hpv⟩
  · rintro ⟨p,hp,hpK,hpa,hpb,rfl⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr
      ⟨(S.crit_in_sublevel_finite (n+R)).mem_toFinset.mpr ⟨hp,hpK.2⟩,hpK,hpa,hpb⟩,rfl⟩

/-- Sweep finitely many critical levels of the actual height function.
If a clopen color cannot extend all the way from a to b, the obstruction
is a real index-one Morse core joining its two color classes at an
intermediate lower sublevel. At each step the least remaining critical
value is crossed, and every intervening regular interval uses the
compiled deformation retraction. -/
theorem w2_sweep_slab_colors_or_merging_core
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg_a : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ a)
    (hreg_b : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ b)
    (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C) :
    (∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E) ∨
      W2MergingCore5D S n R a b C := by
  classical
  let Q (a : ℝ) (C : Set (w2SlabSublevel S n R a)) : Prop :=
    (∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E) ∨
      W2MergingCore5D S n R a b C
  suffices H : ∀ m : ℕ, ∀ a : ℝ, -(1/2:ℝ) < a → a ≤ b →
      (∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
        p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ a) →
      ∀ C : Set (w2SlabSublevel S n R a), IsClopen C →
      (w2SlabCriticalValues S n R a b).card ≤ m → Q a C from
    H _ a ha hab hreg_a C hC le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a' ha' hab' hreg_a' C' hC' hN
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
      rcases w2_extend_slab_color_or_merging_singleLevel S heven k hv_band
          ha' hav hvu (hub.trans hb) hsingle ⟨p,hp,hpK,hpv⟩ C' hC' with hExt | hMerge
      · obtain ⟨D',hD',hCC'⟩ := hExt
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
        have hQ := ih _ hcard_lt u (ha'.trans hau) hub.le hreg_u D' hD' le_rfl
        rcases hQ with hE | hM
        · obtain ⟨E,hE,hDE⟩ := hE
          exact Or.inl ⟨E,hE,hCC'.trans (w2SlabSublevel_mono S n R hau.le) hDE⟩
        · exact Or.inr (hM.of_extension hau.le hCC')
      · exact Or.inr (hMerge.mono_upper hub.le)
    · have hno : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
            a' ≤ S.F_self p.1 → S.F_self p.1 ≤ b → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) p := by
        intro p hpK hpa hpb hp
        exact hne ⟨S.F_self p.1,(mem_w2SlabCriticalValues_iff S n R a' b _).mpr
          ⟨p,hp,hpK,lt_of_le_of_ne hpa (hreg_a' p hp hpK).symm,
            lt_of_le_of_ne hpb (hreg_b p hp hpK),rfl⟩⟩
      exact Or.inl (w2_extend_slab_color_of_regular_band S heven ha' hab' hb hno C' hC')

end Chamber

#print axioms w2_extend_slab_color_of_regular_band
#print axioms w2_extend_slab_color_or_merging_singleLevel
#print axioms w2_sweep_slab_colors_or_merging_core

end Poincare4DModern.Outer
