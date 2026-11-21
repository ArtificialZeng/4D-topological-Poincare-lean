import R10FEndConnR44
import R10FBetaWitnessR42

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualFrontier
open CassonDesignRealization.ArbitraryTree
open CoreCassonTarget (NoTerminalVertices rootKinks)
open GlobalSelfPlumbing (normalRadius)
open CorrectedPresentation

/-- In `D.K`, the union of the open normal shell off the limit set and the retained parts of
all depth-`N+1` regions is preconnected. -/
theorem isPreconnected_retained_end_in_K (T : LevelTree) (hT : NoTerminalVertices T)
    {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁_lt : r₁ < normalRadius) (N : ℕ) :
    let D := ActualStableStage.definingData T hT
    let S : Set (FullHandle T) := {z | r₁ < ‖z.2.val‖ ∧ ‖z.2.val‖ < normalRadius}
    IsPreconnected (D.q '' ((S \ D.limitSet) ∪ ⋃ v : Vertex T (N + 1), regionRetained T hT N v)) := by
  intro D S
  let E : Set D.K := D.q '' ((S \ D.limitSet) ∪ ⋃ v : Vertex T (N + 1), regionRetained T hT N v)
  have hE_ret : E ⊆ D.positiveFrontierᶜ := by
    rintro _ ⟨x, (⟨⟨_, hxlt⟩, hxlim⟩ | hxR), rfl⟩ ⟨y, hy, hq⟩
    · have heq := (quotient_singleton_off_limit D (ActualStableStage.region_eq hT) hxlim y).mp hq
      subst heq
      exact hy.elim hxlt.ne hxlim
    · obtain ⟨v, _, hxlt, hxlim⟩ := mem_iUnion.mp hxR
      have heq := (quotient_singleton_off_limit D (ActualStableStage.region_eq hT) hxlim y).mp hq
      subst heq
      exact hy.elim hxlt.ne hxlim
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U₁ U₂ hU₁ hU₂ hcov hdisj
  let O (v : Vertex T (N + 1)) : Set D.K := D.q '' interior (region T (N + 1) v)
  let R (v : Vertex T (N + 1)) : Set D.K := D.q '' regionRetained T hT N v
  have hR_pre (v : Vertex T (N + 1)) : IsPreconnected (R v) :=
    (isPreconnected_regionRetained T hT N v).image D.q D.q.continuous.continuousOn
  have hR_choice (v : Vertex T (N + 1)) : R v ⊆ U₁ ∨ R v ⊆ U₂ := by
    apply (isPreconnected_iff_subset_of_disjoint.mp (hR_pre v)) U₁ U₂ hU₁ hU₂
    · rintro _ ⟨x, hx, rfl⟩; exact hcov ⟨x, Or.inr (mem_iUnion.mpr ⟨v, hx⟩), rfl⟩
    · rw [eq_empty_iff_forall_notMem]
      rintro p ⟨⟨x, hx, rfl⟩, hpUV⟩
      exact (eq_empty_iff_forall_notMem.mp hdisj) (D.q x)
        ⟨⟨x, Or.inr (mem_iUnion.mpr ⟨v, hx⟩), rfl⟩, hpUV⟩
  let V₁ : Set D.K := (U₁ ∩ D.positiveFrontierᶜ) ∪ ⋃ (v : Vertex T (N + 1)) (_ : R v ⊆ U₁), O v
  let V₂ : Set D.K := (U₂ ∩ D.positiveFrontierᶜ) ∪ ⋃ (v : Vertex T (N + 1)) (_ : R v ⊆ U₂), O v
  have hret_open : IsOpen D.positiveFrontierᶜ :=
    isOpen_retained D (ActualStableStage.region_eq hT)
  have hV₁ : IsOpen V₁ :=
    (hU₁.inter hret_open).union (isOpen_iUnion fun v => isOpen_iUnion fun _ =>
      (open_region_image_and_dense T hT N v).1)
  have hV₂ : IsOpen V₂ :=
    (hU₂.inter hret_open).union (isOpen_iUnion fun v => isOpen_iUnion fun _ =>
      (open_region_image_and_dense T hT N v).1)
  have hScov : D.q '' S ⊆ V₁ ∪ V₂ := by
    rintro _ ⟨x, hxS, rfl⟩
    by_cases hxl : x ∈ D.limitSet
    · obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_iInter.mp hxl (N + 1))
      let v := CassonGeometricControl.parent T (N + 1) w
      have hxv : D.q x ∈ O v := ⟨x, wholeChildStrictNesting_holds T (N + 1) w hw, rfl⟩
      rcases hR_choice v with h1 | h2
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨v, h1, hxv⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨v, h2, hxv⟩))
    · have hE : D.q x ∈ E := ⟨x, Or.inl ⟨hxS, hxl⟩, rfl⟩
      rcases hcov hE with h1 | h2
      · exact Or.inl (Or.inl ⟨h1, hE_ret hE⟩)
      · exact Or.inr (Or.inl ⟨h2, hE_ret hE⟩)
  have hSdisj : (D.q '' S) ∩ (V₁ ∩ V₂) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨⟨x, hxS, rfl⟩, h1, h2⟩
    rcases h1 with ⟨hp1, hpret⟩ | hp1
    · rcases h2 with ⟨hp2, _⟩ | hp2
      · have hxl : x ∉ D.limitSet := fun hl => hpret ⟨x, Or.inr hl, rfl⟩
        exact (eq_empty_iff_forall_notMem.mp hdisj) (D.q x)
          ⟨⟨x, Or.inl ⟨hxS, hxl⟩, rfl⟩, hp1, hp2⟩
      · obtain ⟨v, hv2, hxv⟩ := mem_iUnion₂.mp hp2
        obtain ⟨y, hyU1, z, hz, rfl⟩ :=
          _root_.mem_closure_iff.mp ((open_region_image_and_dense T hT N v).2 hxv) U₁ hU₁ hp1
        exact (eq_empty_iff_forall_notMem.mp hdisj) (D.q z)
          ⟨⟨z, Or.inr (mem_iUnion.mpr ⟨v, hz⟩), rfl⟩, hyU1, hv2 ⟨z, hz, rfl⟩⟩
    · obtain ⟨v, hv1, hxv⟩ := mem_iUnion₂.mp hp1
      rcases h2 with ⟨hp2, _⟩ | hp2
      · obtain ⟨y, hyU2, z, hz, rfl⟩ :=
          _root_.mem_closure_iff.mp ((open_region_image_and_dense T hT N v).2 hxv) U₂ hU₂ hp2
        exact (eq_empty_iff_forall_notMem.mp hdisj) (D.q z)
          ⟨⟨z, Or.inr (mem_iUnion.mpr ⟨v, hz⟩), rfl⟩, hv1 ⟨z, hz, rfl⟩, hyU2⟩
      · obtain ⟨w, hw2, hxw⟩ := mem_iUnion₂.mp hp2
        obtain ⟨a, ha, haq⟩ := hxv
        obtain ⟨b, hb, hbq⟩ := hxw
        have hvw : v = w := by
          by_contra hne
          have hrel := (defining_q_eq_iff_related hT a b).mp (haq.trans hbq.symm)
          rcases hrel with rfl | hrel
          · exact disjoint_left.mp (disjoint_regions T (N + 1) hne) (interior_subset ha) (interior_subset hb)
          · obtain ⟨u, hau, hbu⟩ := hrel (N + 1)
            have h1 : v = u := by
              by_contra hvu; exact disjoint_left.mp (disjoint_regions T (N + 1) hvu) (interior_subset ha) hau
            have h2 : w = u := by
              by_contra hwu; exact disjoint_left.mp (disjoint_regions T (N + 1) hwu) (interior_subset hb) hbu
            exact hne (h1.trans h2.symm)
        subst hvw
        obtain ⟨z, hz, _⟩ := exists_mem_regionRetained_inter_annulus T hT N v hr₁_lt
        exact (eq_empty_iff_forall_notMem.mp hdisj) (D.q z)
          ⟨⟨z, Or.inr (mem_iUnion.mpr ⟨v, hz⟩), rfl⟩, hv1 ⟨z, hz, rfl⟩, hw2 ⟨z, hz, rfl⟩⟩
  have hSpre : IsPreconnected (D.q '' S) :=
    (isPreconnected_open_annulus T hr₁ hr₁_lt).image D.q D.q.continuous.continuousOn
  rcases (isPreconnected_iff_subset_of_disjoint.mp hSpre) V₁ V₂ hV₁ hV₂ hScov hSdisj with hS1 | hS2
  · left
    rintro p ⟨x, hx, rfl⟩
    have hE : D.q x ∈ E := ⟨x, hx, rfl⟩
    rcases hcov hE with hp1 | hp2
    · exact hp1
    · exfalso
      rcases hx with ⟨hxS, _⟩ | hxR
      · exact (eq_empty_iff_forall_notMem.mp hSdisj) (D.q x)
          ⟨⟨x, hxS, rfl⟩, hS1 ⟨x, hxS, rfl⟩, Or.inl ⟨hp2, hE_ret hE⟩⟩
      · obtain ⟨v, hxv⟩ := mem_iUnion.mp hxR
        obtain ⟨z, hzR, hzS⟩ := exists_mem_regionRetained_inter_annulus T hT N v hr₁_lt
        have hRv2 : R v ⊆ U₂ := by
          rcases hR_choice v with h1 | h2
          · exact ((eq_empty_iff_forall_notMem.mp hdisj) (D.q x) ⟨hE, h1 ⟨x, hxv, rfl⟩, hp2⟩).elim
          · exact h2
        exact (eq_empty_iff_forall_notMem.mp hSdisj) (D.q z)
          ⟨⟨z, hzS, rfl⟩, hS1 ⟨z, hzS, rfl⟩, Or.inl ⟨hRv2 ⟨z, hzR, rfl⟩,
            hE_ret ⟨z, Or.inr (mem_iUnion.mpr ⟨v, hzR⟩), rfl⟩⟩⟩
  · right
    rintro p ⟨x, hx, rfl⟩
    have hE : D.q x ∈ E := ⟨x, hx, rfl⟩
    rcases hcov hE with hp1 | hp2
    · exfalso
      rcases hx with ⟨hxS, _⟩ | hxR
      · exact (eq_empty_iff_forall_notMem.mp hSdisj) (D.q x)
          ⟨⟨x, hxS, rfl⟩, Or.inl ⟨hp1, hE_ret hE⟩, hS2 ⟨x, hxS, rfl⟩⟩
      · obtain ⟨v, hxv⟩ := mem_iUnion.mp hxR
        obtain ⟨z, hzR, hzS⟩ := exists_mem_regionRetained_inter_annulus T hT N v hr₁_lt
        have hRv1 : R v ⊆ U₁ := by
          rcases hR_choice v with h1 | h2
          · exact h1
          · exact ((eq_empty_iff_forall_notMem.mp hdisj) (D.q x) ⟨hE, hp1, h2 ⟨x, hxv, rfl⟩⟩).elim
        exact (eq_empty_iff_forall_notMem.mp hSdisj) (D.q z)
          ⟨⟨z, hzS, rfl⟩, Or.inl ⟨hRv1 ⟨z, hzR, rfl⟩,
            hE_ret ⟨z, Or.inr (mem_iUnion.mpr ⟨v, hzR⟩), rfl⟩⟩, hS2 ⟨z, hzS, rfl⟩⟩
    · exact hp2

/-- ONE-ENDEDNESS OF `D.Retained`: for any actual defining data and any compact `K ⊆ D.Retained`,
there is a larger compact `K' ⊇ K` and a preconnected end `E` with `K'ᶜ ⊆ E ⊆ Kᶜ`. -/
theorem exists_connected_end_retained (T : LevelTree) (hT : NoTerminalVertices T)
    (K : Set (ActualStableStage.definingData T hT).Retained) (hK : IsCompact K) :
    ∃ (K' E : Set (ActualStableStage.definingData T hT).Retained),
      IsCompact K' ∧ K ⊆ K' ∧ IsPreconnected E ∧ K'ᶜ ⊆ E ∧ E ⊆ Kᶜ := by
  let D := ActualStableStage.definingData T hT
  let e : rawRetained D ≃ₜ D.Retained := actualRetainedHomeomorph D (ActualStableStage.region_eq hT)
  let Kr : Set (rawRetained D) := e.symm '' K
  let Kf : Set (FullHandle T) := Subtype.val '' Kr
  have hKf : IsCompact Kf := (hK.image e.symm.continuous).image continuous_subtype_val
  have hnr_pos : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  obtain ⟨r₁, hr₁nn, hr₁lt, hr₁bound⟩ :
      ∃ r₁ : ℝ, 0 ≤ r₁ ∧ r₁ < normalRadius ∧ ∀ x ∈ Kf, ‖x.2.val‖ ≤ r₁ := by
    by_cases hne : Kf.Nonempty
    · obtain ⟨x₀, ⟨r₀, _, rfl⟩, hmax⟩ := hKf.exists_isMaxOn hne
        (continuous_subtype_val.comp continuous_snd).norm.continuousOn
      have hlt : ‖r₀.val.2.val‖ < normalRadius :=
        lt_of_le_of_ne (mem_closedBall_zero_iff.mp r₀.val.2.property) (fun h => r₀.property (Or.inl h))
      exact ⟨‖r₀.val.2.val‖, norm_nonneg _, hlt, fun x hx => hmax hx⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, hnr_pos, fun x hx => by rw [hne] at hx; exact hx.elim⟩
  have hKf_cov : Kf ⊆ ⋃ n : ℕ, (⋃ v : Vertex T (n + 1), region T (n + 1) v)ᶜ := by
    rintro _ ⟨r₀, _, rfl⟩
    have hnot : r₀.val ∉ D.limitSet := fun hl => r₀.property (Or.inr hl)
    by_contra h
    exact hnot (mem_iInter.mpr fun n => by by_contra hn; exact h (mem_iUnion.mpr ⟨n, hn⟩))
  obtain ⟨s, hs⟩ := hKf.elim_finite_subcover
    (fun n => (⋃ v : Vertex T (n + 1), region T (n + 1) v)ᶜ)
    (fun n => (isClosed_iUnion_of_finite fun v =>
      (isClosedEmbedding_nodeEmbedding T (n + 1) v).isClosed_range).isOpen_compl) hKf_cov
  let N : ℕ := s.sup id
  have hKf_miss : ∀ x ∈ Kf, x ∉ ⋃ v : Vertex T (N + 1), region T (N + 1) v := by
    intro x hx hxN
    obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp (hs hx)
    have hle : n + 1 ≤ N + 1 := Nat.succ_le_succ (Finset.le_sup (f := id) hn)
    exact hxn (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.antitone_levelSet T hle hxN)
  let Kf_big : Set (FullHandle T) :=
    {x | ‖x.2.val‖ ≤ r₁ ∧ x ∉ ⋃ v : Vertex T (N + 1), interior (region T (N + 1) v)}
  have hKf_big_closed : IsClosed Kf_big :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const).inter
      (isOpen_iUnion fun v => isOpen_interior).isClosed_compl
  have hKf_big_raw : Kf_big ⊆ range (Subtype.val : rawRetained D → FullHandle T) := by
    rintro x ⟨hxr, hxi⟩
    refine ⟨⟨x, ?_⟩, rfl⟩
    rintro (hrim | hlim)
    · exact hr₁lt.not_ge (hrim ▸ hxr)
    · obtain ⟨w, hw⟩ := mem_iUnion.mp (mem_iInter.mp hlim (N + 1))
      exact hxi (mem_iUnion.mpr ⟨CassonGeometricControl.parent T (N + 1) w,
        wholeChildStrictNesting_holds T (N + 1) w hw⟩)
  let K' : Set D.Retained := e '' (Subtype.val ⁻¹' Kf_big)
  have hK' : IsCompact K' :=
    (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hKf_big_closed.isCompact hKf_big_raw).image e.continuous
  have hKK' : K ⊆ K' := by
    intro y hy
    refine ⟨e.symm y, ⟨hr₁bound (e.symm y).val ⟨e.symm y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩, e.apply_symm_apply y⟩
    intro h
    obtain ⟨v, hv⟩ := mem_iUnion.mp h
    exact hKf_miss (e.symm y).val ⟨e.symm y, ⟨y, hy, rfl⟩, rfl⟩ (mem_iUnion.mpr ⟨v, interior_subset hv⟩)
  let S : Set (FullHandle T) := {z | r₁ < ‖z.2.val‖ ∧ ‖z.2.val‖ < normalRadius}
  let E_K : Set D.K := D.q '' ((S \ D.limitSet) ∪ ⋃ v : Vertex T (N + 1), regionRetained T hT N v)
  let E : Set D.Retained := Subtype.val ⁻¹' E_K
  have hE_pre : IsPreconnected E := by
    have hE_sub : E_K ⊆ range (Subtype.val : D.Retained → D.K) := by
      rintro _ ⟨x, (⟨⟨_, hxlt⟩, hxlim⟩ | hxR), rfl⟩
      · refine ⟨⟨D.q x, ?_⟩, rfl⟩
        rintro ⟨y, hy, hq⟩
        have heq := (quotient_singleton_off_limit D (ActualStableStage.region_eq hT) hxlim y).mp hq
        subst heq
        exact hy.elim hxlt.ne hxlim
      · obtain ⟨v, _, hxlt, hxlim⟩ := mem_iUnion.mp hxR
        refine ⟨⟨D.q x, ?_⟩, rfl⟩
        rintro ⟨y, hy, hq⟩
        have heq := (quotient_singleton_off_limit D (ActualStableStage.region_eq hT) hxlim y).mp hq
        subst heq
        exact hy.elim hxlt.ne hxlim
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, image_preimage_eq_iff.mpr hE_sub]
    exact isPreconnected_retained_end_in_K T hT hr₁nn hr₁lt N
  have hK'c : K'ᶜ ⊆ E := by
    intro y hy
    let r := e.symm y
    have hry : e r = y := e.apply_symm_apply y
    have hr_not : r.val ∉ Kf_big := fun h => hy ⟨r, h, hry⟩
    have hr_nr : ‖r.val.2.val‖ < normalRadius :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp r.val.2.property) (fun h => r.property (Or.inl h))
    have hr_lim : r.val ∉ D.limitSet := fun h => r.property (Or.inr h)
    change y.val ∈ E_K
    rw [← hry]
    change D.q r.val ∈ E_K
    by_cases h1 : ‖r.val.2.val‖ ≤ r₁
    · have h2 : r.val ∈ ⋃ v : Vertex T (N + 1), interior (region T (N + 1) v) := by
        by_contra hn; exact hr_not ⟨h1, hn⟩
      obtain ⟨v, hv⟩ := mem_iUnion.mp h2
      exact ⟨r.val, Or.inr (mem_iUnion.mpr ⟨v, interior_subset hv, hr_nr, hr_lim⟩), rfl⟩
    · exact ⟨r.val, Or.inl ⟨⟨lt_of_not_ge h1, hr_nr⟩, hr_lim⟩, rfl⟩
  have hEKc : E ⊆ Kᶜ := by
    intro y hyE hyK
    let r := e.symm y
    have hrKf : r.val ∈ Kf := ⟨r, ⟨y, hyK, rfl⟩, rfl⟩
    have hry : D.q r.val = y.val := congrArg Subtype.val (e.apply_symm_apply y)
    have hr_lim : r.val ∉ D.limitSet := fun h => r.property (Or.inr h)
    obtain ⟨x, hx, hxq⟩ := hyE
    have hrx : x = r.val := (quotient_singleton_off_limit D (ActualStableStage.region_eq hT)
      hr_lim x).mp (hxq.trans hry.symm)
    subst hrx
    rcases hx with ⟨⟨hgt, _⟩, _⟩ | hxR
    · exact hgt.not_ge (hr₁bound r.val hrKf)
    · obtain ⟨v, hxv, _, _⟩ := mem_iUnion.mp hxR
      exact hKf_miss r.val hrKf (mem_iUnion.mpr ⟨v, hxv⟩)
  exact ⟨K', E, hK', hKK', hE_pre, hK'c, hEKc⟩

end Poincare4D.R10F.R44
