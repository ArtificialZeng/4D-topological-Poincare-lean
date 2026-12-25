import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColorEnds5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Preserve the marked minimum's exclusivity in the finite clopen sweep.
Newly born zero-handle cores are explicitly colored false, and retraction
fixes their centers. Thus the colored branch of a detected nonloop has
only the original marked minimum available as a minimal endpoint. -/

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

/-- The only index-zero critical point in this color is the designated one. -/
def W2OnlyMinInColor (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ)
    (a : ℝ) (p : CappedInterior U) (C : Set (w2SlabSublevel S n R a)) : Prop :=
  ∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
    (S.critIdx q).1 = 0 → ∀ hq : q.1 ∈ w2SlabSublevel S n R a,
      (⟨q.1,hq⟩ : w2SlabSublevel S n R a) ∈ C → q = p

/-- When no new minimum is crossed, exclusivity is inherited by all
clopen extensions of the color. -/
theorem W2OnlyMinInColor.of_no_new
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a b : ℝ}
    {p : CappedInterior U} {C : Set (w2SlabSublevel S n R a)}
    {E : Set (w2SlabSublevel S n R b)}
    (H : W2OnlyMinInColor S n R a p C) (hCE : W2ColorExtends C E)
    (hno : ∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
      (S.critIdx q).1 = 0 → q.1 ∈ w2SlabSublevel S n R b → S.F_self q.1 ≤ a) :
    W2OnlyMinInColor S n R b p E := by
  intro q hcrit hidx hq hqE
  have hqa : q.1 ∈ w2SlabSublevel S n R a := ⟨hq.1,hno q hcrit hidx hq⟩
  exact H q hcrit hidx hqa ((hCE q.1 hqa hq).mp hqE)

def W2MergingCoreExclusive5D (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) (a b : ℝ) (minPt : CappedInterior U) (C : Set (w2SlabSublevel S n R a)) : Prop :=
  ∃ (v ε : ℝ) (p : CappedInterior U) (e : unitDisk 1 → CappedInterior U),
    a ≤ v - ε ∧ 0 < ε ∧ v < b ∧
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ (S.critIdx p).1 = 1 ∧
    S.F_self p.1 = v ∧ e ⟨0,Metric.mem_closedBall_self zero_le_one⟩ = p ∧
    Topology.IsEmbedding e ∧
    (∀ u, (e u).1 ∈ slabWindow S n R ∧ S.F_self (e u).1 = v - ε * ‖u.1‖ ^ 2) ∧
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
theorem W2MergingCoreExclusive5D.of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a a' b : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2SlabSublevel S n R a)} {C' : Set (w2SlabSublevel S n R a')}
    (haa' : a ≤ a') (hCC' : W2ColorExtends C C')
    (H : W2MergingCoreExclusive5D S n R a' b minPt C') :
    W2MergingCoreExclusive5D S n R a b minPt C := by
  obtain ⟨v,ε,p,e,ha,hε,hv,hp,hi,hF,hcenter,hemb,hcore,E,hE,hC'E,hOnly,hends⟩ := H
  exact ⟨v,ε,p,e,haa'.trans ha,hε,hv,hp,hi,hF,hcenter,hemb,hcore,
    E,hE,hCC'.trans (w2SlabSublevel_mono S n R haa') hC'E,hOnly,hends⟩

theorem W2MergingCoreExclusive5D.mono_upper
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a b b' : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2SlabSublevel S n R a)}
    (hbb' : b ≤ b') (H : W2MergingCoreExclusive5D S n R a b minPt C) :
    W2MergingCoreExclusive5D S n R a b' minPt C := by
  obtain ⟨v,ε,p,e,ha,hε,hv,hrest⟩ := H
  exact ⟨v,ε,p,e,ha,hε,hv.trans_le hbb',hrest⟩

/-- At a regular band the lower color still has exactly its original
possible index-zero critical point. -/
theorem w2_extend_regular_color_only_min
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg : ∀ q : CappedInterior U, q.1 ∈ slabWindow S n R →
      a ≤ S.F_self q.1 → S.F_self q.1 ≤ b → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    (p : CappedInterior U) (C : Set (w2SlabSublevel S n R a))
    (hC : IsClopen C) (hOnly : W2OnlyMinInColor S n R a p C) :
    ∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2OnlyMinInColor S n R b p E := by
  obtain ⟨E,hE,hCE⟩ := w2_extend_slab_color_of_regular_band S heven ha hab hb hreg C hC
  refine ⟨E,hE,hCE,hOnly.of_no_new hCE ?_⟩
  intro q hq _ hqb
  by_contra hno
  exact hreg q hqb.1 (le_of_lt (lt_of_not_ge hno)) hqb.2 hq

/-- At a zero critical level, explicitly color every new core false,
then pull this color back by the genuine core retraction. New minima
are fixed by the retraction, and hence are absent from the color. -/
theorem w2_extend_zeroLevel_color_only_min
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo (-(1/4:ℝ)) (1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ q : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) q → q.1 ∈ slabWindow S n R →
      a ≤ S.F_self q.1 → S.F_self q.1 ≤ b → S.F_self q.1 = v)
    (hne : ∃ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ S.F_self q.1 = v)
    (p : CappedInterior U) (C : Set (w2SlabSublevel S n R a))
    (hC : IsClopen C) (hOnly : W2OnlyMinInColor S n R a p C) :
    ∃ F : Set (w2SlabSublevel S n R b), IsClopen F ∧ W2ColorExtends C F ∧
      W2OnlyMinInColor S n R b p F := by
  obtain ⟨q,hq,hqK,hqv⟩ := hne
  have hnon : {q : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ a ≤ S.F_self q.1 ∧ S.F_self q.1 ≤ b}.Nonempty :=
    ⟨q,hq,hqK,by rw [hqv]; exact hav.le,by rw [hqv]; exact hvb.le⟩
  have hband : v ∈ Set.Ioo ((((0:Fin 6).1:ℕ):ℝ)-1/4) ((((0:Fin 6).1:ℕ):ℝ)+1/4) := by
    simpa using hv_band
  obtain ⟨N,ε,e,hε,haε,hbε,hemb,hdisj,hwin,hcenters,hheight,hBsub,π,hπ,hπfix⟩ :=
    exists_w2_singleLevel_core_attachment S heven (0:Fin 6) hband ha hav hvb hb hsingle hnon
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
  let A := w2SlabSublevel S n R (v-ε)
  have hdisjA : ∀ i, Disjoint A (K i) := by
    intro i
    rw [Set.disjoint_left]
    rintro _ hx ⟨u,rfl⟩
    have h : S.F_self (core i u).1 ≤ v-ε := hx.2
    have hh : S.F_self (core i u).1 = v - ε * ‖u.1‖^2 := hheight i u
    have hu : u.1 = 0 := Subsingleton.elim _ _
    rw [hu,norm_zero] at hh
    norm_num at hh
    linarith
  have hreg : ∀ q : CappedInterior U, q.1 ∈ slabWindow S n R →
      a ≤ S.F_self q.1 → S.F_self q.1 ≤ v-ε → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q :=
    fun q hqK hqa hqε hq => by linarith [hsingle q hq hqK hqa (by linarith)]
  obtain ⟨C',hC',hCC',hOnly'⟩ := w2_extend_regular_color_only_min S heven ha haε.le
    (by linarith) hreg p C hC hOnly
  obtain ⟨E,hE,hEagree,hEcore⟩ := w2_extend_clopen_across_compact_pieces
    (isCompact_w2SlabSublevel S n R (v-ε)) K hK hKd C' hC' ∅
    (fun i x hx => False.elim (Set.disjoint_left.mp (hdisjA i) x.2 hx))
  obtain ⟨F,hF,hFagree⟩ := w2_extend_clopen_of_retraction π hπ hπfix E hE
  have hCE : W2ColorExtends C' F := by
    intro x hx hy
    have hB : x ∈ A ∪ ⋃ i, K i := Or.inl hx
    exact (hFagree ⟨x,hy⟩ hB).trans (hEagree ⟨x,hB⟩ hx)
  refine ⟨F,hF,hCC'.trans (w2SlabSublevel_mono S n R haε.le) hCE,?_⟩
  intro q hq hqi hq_b hqF
  by_cases hql : S.F_self q.1 ≤ a
  · have hqa : q.1 ∈ w2SlabSublevel S n R a := ⟨hq_b.1,hql⟩
    exact hOnly q hq hqi hqa (((hCC'.trans (w2SlabSublevel_mono S n R haε.le) hCE) q.1 hqa hq_b).mp hqF)
  · have hnew : q ∈ {q : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ a ≤ S.F_self q.1 ∧ S.F_self q.1 ≤ b} :=
      ⟨hq,hq_b.1,(lt_of_not_ge hql).le,hq_b.2⟩
    rw [← hcenters] at hnew
    obtain ⟨i,heq⟩ := hnew
    have hqK : q.1 ∈ K i := ⟨u0,congrArg Subtype.val heq⟩
    have hqB : q.1 ∈ A ∪ ⋃ i, K i := Or.inr (Set.mem_iUnion.mpr ⟨i,hqK⟩)
    have hqE := (hFagree ⟨q.1,hq_b⟩ hqB).mp hqF
    exact False.elim ((hEcore i ⟨q.1,hqB⟩ hqK).mp hqE)

/-- At any critical level either the original marked-minimum color
extends with exclusivity, or a merging index-one core is detected with
the same exclusivity on its lower attaching sublevel. -/
theorem w2_extend_color_only_min_or_merging_singleLevel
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
      W2OnlyMinInColor S n R b p F) ∨ W2MergingCoreExclusive5D S n R a b p C := by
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
      exact Or.inr ⟨v',ε,q,e,ha',hε,hv',hq,hi,hF,hcenter,hemb,hcore,E,hE,hCE,hOnly',hends⟩

theorem w2_sweep_only_min_or_merging_core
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
      W2MergingCoreExclusive5D S n R a b minPt C := by
  classical
  let Q (a : ℝ) (C : Set (w2SlabSublevel S n R a)) : Prop :=
    (∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2OnlyMinInColor S n R b minPt E) ∨
      W2MergingCoreExclusive5D S n R a b minPt C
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
      rcases w2_extend_color_only_min_or_merging_singleLevel S heven k hv_band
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

theorem exists_w2_marked_minimum_exclusive_color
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
  refine ⟨a,ha_lo,ha.1,ha_hi,hreg,C,hp_a,hC,hpC,hOnly,?_⟩
  intro x hx hmem
  obtain ⟨w,_,heq⟩ := hmem
  have hw0 := w.2.1
  change (0:ℝ) < (w.1.1.2:ℝ) at hw0
  rw [heq] at hw0
  exact (lt_irrefl (0:ℝ)) hw0

theorem exists_w2_exclusive_merging_core_of_min_in_grounded_slab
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
      (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
          (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C) ∧
      W2MergingCoreExclusive5D S n R a b p C := by
  obtain ⟨a,ha,_,ha_hi,hreg_a,C,hpa,hC,hmark,hOnly,hbot⟩ :=
    exists_w2_marked_minimum_exclusive_color S n R p hp hcrit hidx
  obtain ⟨b,hb_low,hb,hpb,π,hπ,hpfix,hbotfix⟩ := exists_w2_top_clamp_for_slab S C_col n R p hp
  have hab : a ≤ b := by linarith
  have hreg_b (q : CappedInterior U) (hq : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
      (_hqK : q.1 ∈ slabWindow S n R) : S.F_self q.1 ≠ b := by
    have h := S.self_indexed q hq
    have hi : ((S.critIdx q).1:ℝ) ≤ 5 := by
      exact_mod_cast (show (S.critIdx q).1 ≤ 5 by omega)
    intro he
    linarith [h.2]
  rcases w2_sweep_only_min_or_merging_core S heven ha hab hb hreg_a hreg_b p C hC hOnly with hE | hM
  · obtain ⟨E,hE,hCE,_⟩ := hE
    have hbotE (x : P) (hx : cappedBottom U x ∈ w2SlabSublevel S n R b) :
        (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R b) ∉ E := by
      have hxa : cappedBottom U x ∈ w2SlabSublevel S n R a :=
        ⟨hx.1,by rw [S.F_self_bot]; exact ha.le⟩
      exact fun h => hbot x hxa ((hCE _ hxa hx).mp h)
    exact False.elim ((w2_no_ungrounded_clopen_at_top_clamp S hground p hp hpb
      π hπ hpfix hbotfix E hE hbotE) ((hCE _ hpa hpb).mpr hmark))
  · exact ⟨a,b,C,hpa,hC,hmark,hOnly,hbot,hM⟩


#print axioms w2_extend_zeroLevel_color_only_min
#print axioms w2_extend_color_only_min_or_merging_singleLevel
#print axioms w2_sweep_only_min_or_merging_core
#print axioms exists_w2_marked_minimum_exclusive_color
#print axioms exists_w2_exclusive_merging_core_of_min_in_grounded_slab

end Poincare4DModern.Outer
