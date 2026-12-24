import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeHeightSchedule5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Spread through isolated compact surgery supports. Radial gaps are not
needed if the original field has no segment connecting distinct supports.
Locally finite compactness makes the first and last hitting times genuine. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

/-- Curve-level no-crossing principle. When the field changes only in a
pairwise disjoint locally finite compact family, two different supports
on a new trajectory would give an old-field segment from one to another. -/
theorem w2_curve_hits_atMostOne_no_crossing_support
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {X Y : SmoothVectorField 5 M}
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hlf : LocallyFinite K) (hdisj : Pairwise (fun i j => Disjoint (K i) (K j)))
    {a b : ℝ} {γ : ℝ → M}
    (hγ : IsPosCollinearCurve Y γ a b)
    (hYout : ∀ t ∈ Set.Ioo a b, (∀ i, γ t ∉ K i) → Y.toFun (γ t) = X.toFun (γ t))
    (hNoCross : ∀ i j, i ≠ j → ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      IsPosCollinearCurve X γ s t → γ s ∈ K i → γ t ∈ K j → False) :
    ∀ i j s t, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      γ s ∈ K i → γ t ∈ K j → i = j := by
  classical
  have hordered : ∀ i j s t, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      γ s ∈ K i → γ t ∈ K j → i = j := by
    intro i j s t hs ht hst hsi htj
    by_contra hne
    have hγst : ContinuousOn γ (Set.Icc s t) :=
      hγ.1.mono (Set.Icc_subset_Icc hs.1 ht.2)
    let E : Set ι := {k | k ≠ i ∧ (K k ∩ (γ '' Set.Icc s t)).Nonempty}
    have hE : E.Finite :=
      (hlf.finite_nonempty_inter_compact (isCompact_Icc.image_of_continuousOn hγst)).subset
        (fun _ h => h.2)
    let O : Set M := ⋃ k ∈ E, K k
    have hO : IsCompact O := hE.isCompact_biUnion fun k _ => hK k
    have hOt : γ t ∈ O := by
      refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨?_,htj⟩⟩
      exact ⟨fun he => hne he.symm,⟨γ t,htj,⟨t,⟨hst,le_rfl⟩,rfl⟩⟩⟩
    let T₂ : Set ℝ := Set.Icc s t ∩ γ ⁻¹' O
    have hT₂ : IsCompact T₂ :=
      isCompact_Icc.of_isClosed_subset
        (hγst.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed) Set.inter_subset_left
    obtain ⟨t₂,ht₂,hmin⟩ := hT₂.exists_isMinOn ⟨t,⟨hst,le_rfl⟩,hOt⟩ continuousOn_id
    have hγs2 : ContinuousOn γ (Set.Icc s t₂) :=
      hγst.mono (Set.Icc_subset_Icc le_rfl ht₂.1.2)
    let T₁ : Set ℝ := Set.Icc s t₂ ∩ γ ⁻¹' K i
    have hT₁ : IsCompact T₁ :=
      isCompact_Icc.of_isClosed_subset
        (hγs2.preimage_isClosed_of_isClosed isClosed_Icc (hK i).isClosed) Set.inter_subset_left
    obtain ⟨t₁,ht₁,hmax⟩ := hT₁.exists_isMaxOn ⟨s,⟨le_rfl,ht₂.1.1⟩,hsi⟩ continuousOn_id
    have hhit₂ : γ t₂ ∈ ⋃ k ∈ E, K k := ht₂.2
    obtain ⟨k,hk'⟩ := Set.mem_iUnion.mp hhit₂
    obtain ⟨hk,hγ₂k⟩ := Set.mem_iUnion.mp hk'
    have hki : k ≠ i := hk.1
    have ht12 : t₁ < t₂ := by
      refine lt_of_le_of_ne ht₁.1.2 ?_
      intro he
      have hγ₁k : γ t₁ ∈ K k := by rw [he]; exact hγ₂k
      exact Set.disjoint_left.mp (hdisj hki.symm) ht₁.2 hγ₁k
    have hout : ∀ u ∈ Set.Ioo t₁ t₂, ∀ l, γ u ∉ K l := by
      intro u hu l hlu
      by_cases hli : l = i
      · subst l
        have huT : u ∈ T₁ := ⟨⟨ht₁.1.1.trans hu.1.le,hu.2.le⟩,hlu⟩
        exact not_lt_of_ge (hmax huT) hu.1
      · have hus : u ∈ Set.Icc s t := ⟨ht₁.1.1.trans hu.1.le,hu.2.le.trans ht₂.1.2⟩
        have hlE : l ∈ E := ⟨hli,⟨γ u,hlu,⟨u,hus,rfl⟩⟩⟩
        have huT : u ∈ T₂ :=
          ⟨hus,mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨hlE,hlu⟩⟩⟩
        exact not_lt_of_ge (hmin huT) hu.2
    have ha1 : a ≤ t₁ := hs.1.trans ht₁.1.1
    have h2b : t₂ ≤ b := ht₂.1.2.trans ht.2
    have hγold : IsPosCollinearCurve X γ t₁ t₂ :=
      isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ ha1 h2b)
        fun u hu => hYout u ⟨lt_of_le_of_lt ha1 hu.1,lt_of_lt_of_le hu.2 h2b⟩ (hout u hu)
    exact hNoCross i k hki.symm t₁ t₂ ha1 ht12.le h2b hγold ht₁.2 hγ₂k
  intro i j s t hs ht hsi htj
  rcases le_total s t with h | h
  · exact hordered i j s t hs ht h hsi htj
  · exact (hordered j i t s ht hs h htj hsi).symm

/-- Uniform spread on a trajectory for which distinct compact surgery
supports cannot be connected by an original-field subsegment. No
bound on the number of visits to a single support is needed. -/
theorem w2_spread_of_no_crossing_supports_on_curve
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    (r : M → ℝ) {X Y : SmoothVectorField 5 M} {d R : ℝ}
    (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hlf : LocallyFinite K) (hdisj : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hdiam : ∀ i x y, x ∈ K i → y ∈ K i → |r y-r x| ≤ d)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : IsPosCollinearCurve Y γ a b)
    (hYout : ∀ t ∈ Set.Ioo a b, (∀ i, γ t ∉ K i) → Y.toFun (γ t) = X.toFun (γ t))
    (hNoCross : ∀ i j, i ≠ j → ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      IsPosCollinearCurve X γ s t → γ s ∈ K i → γ t ∈ K j → False) :
    |r (γ b)-r (γ a)| ≤ d+2*R := by
  classical
  have hone := w2_curve_hits_atMostOne_no_crossing_support K hK hlf hdisj hγ hYout hNoCross
  by_cases hhit : ∃ i, ∃ t ∈ Set.Icc a b, γ t ∈ K i
  · obtain ⟨i,t,ht,hti⟩ := hhit
    let T : Set ℝ := Set.Icc a b ∩ γ ⁻¹' K i
    have hT : IsCompact T :=
      isCompact_Icc.of_isClosed_subset
        (hγ.1.preimage_isClosed_of_isClosed isClosed_Icc (hK i).isClosed) Set.inter_subset_left
    obtain ⟨t₁,ht₁,hmin⟩ := hT.exists_isMinOn ⟨t,ht,hti⟩ continuousOn_id
    obtain ⟨t₂,ht₂,hmax⟩ := hT.exists_isMaxOn ⟨t,ht,hti⟩ continuousOn_id
    have hleft : IsPosCollinearCurve X γ a t₁ :=
      isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ le_rfl ht₁.1.2)
        fun u hu => by
          have hu' : u ∈ Set.Ioo a b := ⟨hu.1,hu.2.trans_le ht₁.1.2⟩
          refine hYout u hu' (fun j hj => ?_)
          have hji := hone j i u t ⟨hu'.1.le,hu'.2.le⟩ ht hj hti
          subst j
          exact not_lt_of_ge (hmin (show u ∈ T from ⟨⟨hu'.1.le,hu'.2.le⟩,hj⟩)) hu.2
    have hright : IsPosCollinearCurve X γ t₂ b :=
      isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ ht₂.1.1 le_rfl)
        fun u hu => by
          have hu' : u ∈ Set.Ioo a b := ⟨ht₂.1.1.trans_lt hu.1,hu.2⟩
          refine hYout u hu' (fun j hj => ?_)
          have hji := hone j i u t ⟨hu'.1.le,hu'.2.le⟩ ht hj hti
          subst j
          exact not_lt_of_ge (hmax (show u ∈ T from ⟨⟨hu'.1.le,hu'.2.le⟩,hj⟩)) hu.1
    have h₁ := hspread a t₁ ht₁.1.1 γ hleft
    have h₂ := hdiam i (γ t₁) (γ t₂) ht₁.2 ht₂.2
    have h₃ := hspread t₂ b ht₂.1.2 γ hright
    calc
      |r (γ b)-r (γ a)| =
        |(r (γ b)-r (γ t₂))+(r (γ t₂)-r (γ t₁))+(r (γ t₁)-r (γ a))| := by ring_nf
      _ ≤ |(r (γ b)-r (γ t₂))+(r (γ t₂)-r (γ t₁))|+|r (γ t₁)-r (γ a)| := abs_add_le _ _
      _ ≤ |r (γ b)-r (γ t₂)|+|r (γ t₂)-r (γ t₁)|+|r (γ t₁)-r (γ a)| :=
        by linarith [abs_add_le (r (γ b)-r (γ t₂)) (r (γ t₂)-r (γ t₁))]
      _ ≤ d+2*R := by linarith
  · have hγold : IsPosCollinearCurve X γ a b :=
      isPosCollinearCurve_congr_eq hγ fun u hu =>
        hYout u hu (fun i hi => hhit ⟨i,u,⟨hu.1.le,hu.2.le⟩,hi⟩)
    linarith [hspread a b hab γ hγold]

/-- Uniform spread for surgery supports isolated from each other by the
original field's trajectories. Distinct supports may have overlapping
radial ranges. -/
theorem w2_spread_of_no_crossing_supports
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    (r : M → ℝ) {X Y : SmoothVectorField 5 M} {d R : ℝ}
    (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hlf : LocallyFinite K) (hdisj : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hdiam : ∀ i x y, x ∈ K i → y ∈ K i → |r y-r x| ≤ d)
    (hYout : ∀ x, (∀ i, x ∉ K i) → Y.toFun x = X.toFun x)
    (hNoCross : ∀ i j, i ≠ j → ∀ a b, a ≤ b → ∀ γ : ℝ → M,
      IsPosCollinearCurve X γ a b → γ a ∈ K i → γ b ∈ K j → False) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve Y γ a b →
      |r (γ b)-r (γ a)| ≤ d+2*R := by
  intro a b hab γ hγ
  exact w2_spread_of_no_crossing_supports_on_curve r hd hR hspread K hK hlf hdisj hdiam
    hab hγ (fun t _ ht => hYout _ ht)
    (fun i j hij s t _ hst _ hγold hs ht => hNoCross i j hij s t hst γ hγold hs ht)

#print axioms w2_curve_hits_atMostOne_no_crossing_support
#print axioms w2_spread_of_no_crossing_supports_on_curve
#print axioms w2_spread_of_no_crossing_supports
end Poincare4DModern.Outer
