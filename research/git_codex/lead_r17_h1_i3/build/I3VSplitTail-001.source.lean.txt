import I3VDegenerateCut
import I3UHalfBridgeObstruction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Split-tail lemmas for attach moves avoiding a closed component -/

/-- An attach-mode handle result supported off the closed component `X₂` splits cleanly
into `Y₁ ⊔ X₂`, leaving `X₂` untouched and keeping `Y₁` closed and disjoint from `X₂`. -/
theorem split_tail_attach_off_component {X X₁ X₂ Y O₁ : Set (W U)}
    (hSplit : X = X₁ ∪ X₂) (hX₁ : IsClosed X₁) (_hX₂ : IsClosed X₂) (hDisj : Disjoint X₁ X₂)
    (hY : IsClosed Y) (hXY : X ⊆ Y) (hOut : Y \ O₁ = X \ O₁) (hO₂ : Disjoint (closure O₁) X₂) :
    let Y₁ := Y \ X₂
    Y = Y₁ ∪ X₂ ∧ IsClosed Y₁ ∧ Disjoint Y₁ X₂ ∧ X₁ ⊆ Y₁ ∧ Y₁ ⊆ (interior X₂)ᶜ := by
  intro Y₁
  have hX₂Y : X₂ ⊆ Y := subset_union_right.trans (hSplit ▸ hXY)
  have hYeq : Y = Y₁ ∪ X₂ := (sdiff_union_of_subset hX₂Y).symm
  have hY₁eq : Y₁ = X₁ ∪ (Y ∩ closure O₁) := by
    ext x
    constructor
    · rintro ⟨hxY, hx2⟩
      by_cases hxO : x ∈ O₁
      · exact Or.inr ⟨hxY, subset_closure hxO⟩
      · have hxX : x ∈ X := (hOut ▸ (show x ∈ Y \ O₁ from ⟨hxY, hxO⟩)).1
        exact Or.inl ((hSplit ▸ hxX).resolve_right hx2)
    · rintro (hx1 | ⟨hxY, hxCl⟩)
      · exact ⟨hXY (hSplit.symm ▸ Or.inl hx1), fun hx2 => disjoint_left.mp hDisj hx1 hx2⟩
      · exact ⟨hxY, fun hx2 => disjoint_left.mp hO₂ hxCl hx2⟩
  refine ⟨hYeq, hY₁eq ▸ hX₁.union (hY.inter isClosed_closure), disjoint_sdiff_left, ?_, ?_⟩
  · intro x hx1
    exact ⟨hXY (hSplit.symm ▸ Or.inl hx1), fun hx2 => disjoint_left.mp hDisj hx1 hx2⟩
  · intro x hx1 hxInt
    exact hx1.2 (interior_subset hxInt)

/-- Restrict a stratified core retraction on `Y = Y₁ ⊔ X₂` to a stratum-preserving
retraction from `Y₁` onto `X₁ ∪ D`. -/
theorem split_stratified_core_retraction {X X₁ X₂ Y Y₁ D : Set (W U)}
    (hSplit : X = X₁ ∪ X₂) (hX₁ : IsClosed X₁) (hX₂ : IsClosed X₂) (_hDisj : Disjoint X₁ X₂)
    (hYeq : Y = Y₁ ∪ X₂) (hY₁ : IsClosed Y₁) (hDisjY : Disjoint Y₁ X₂)
    (hRet : StratRetract U (Y \ interior X) (frontier X ∪ D)) :
    ∃ F : C(Y₁, (X₁ ∪ D : Set (W U))),
      (∀ x : Y₁, x.val ∈ X₁ ∪ D → (F x).val = x.val) ∧
      ∀ s (x : Y₁), x.val ∈ sideSet U s → (F x).val ∈ sideSet U s := by
  classical
  have hX : IsClosed X := hSplit ▸ hX₁.union hX₂
  obtain ⟨_, H, hZero, hStay, hOne, hFix, hBot, hTop⟩ := hRet
  let f (p : Y₁) : W U :=
    if hx : p.val ∈ X₁ then p.val else
      H (1, ⟨p.val, hYeq.symm ▸ Or.inl p.property, fun hi => hx ((hSplit ▸ interior_subset hi).resolve_right
        (fun h2 => disjoint_left.mp hDisjY p.property h2))⟩)
  let L : Set Y₁ := Subtype.val ⁻¹' X₁
  let R : Set Y₁ := Subtype.val ⁻¹' (Y \ interior X)
  have hNotX2 (p : Y₁) : p.val ∉ X₂ := fun h2 => disjoint_left.mp hDisjY p.property h2
  have hfL (p : Y₁) (hp : p ∈ L) : f p = p.val := dite_eq_left hp
  have hfR (p : Y₁) (hp : p ∈ R) : f p = H (1, ⟨p.val, hp⟩) := by
    dsimp [f]
    split_ifs with hx
    · have hFr : p.val ∈ frontier X := ⟨subset_closure (hSplit.symm ▸ Or.inl hx), hp.2⟩
      exact (hFix 1 ⟨p.val, hp⟩ (Or.inl hFr)).symm
    · rfl
  have hL : IsClosed L := hX₁.preimage continuous_subtype_val
  have hR : IsClosed R := ((hYeq ▸ hY₁.union hX₂).inter isOpen_interior.isClosed_compl).preimage
    continuous_subtype_val
  have hCover : L ∪ R = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p.val ∈ X₁
    · exact Or.inl hp
    · exact Or.inr ⟨hYeq.symm ▸ Or.inl p.property,
        fun hi => hp ((hSplit ▸ interior_subset hi).resolve_right (hNotX2 p))⟩
  have hcL : ContinuousOn f L := continuous_subtype_val.continuousOn.congr hfL
  have hcR : ContinuousOn f R := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun p : R => H (1, ⟨p.val.val, p.property⟩)) :=
      H.continuous.comp (continuous_const.prodMk
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    exact hc.congr (fun p => (hfR p.val p.property).symm)
  have hc : Continuous f := by
    have hh := hcL.union_of_isClosed hcR hL hR
    rwa [hCover, continuousOn_univ] at hh
  have hIn (p : Y₁) : f p ∈ X₁ ∪ D := by
    by_cases hx : p.val ∈ X₁
    · exact hfL p hx ▸ Or.inl hx
    · have hpR : p ∈ R := ⟨hYeq.symm ▸ Or.inl p.property,
        fun hi => hx ((hSplit ▸ interior_subset hi).resolve_right (hNotX2 p))⟩
      rw [hfR p hpR]
      let γ : C(unitInterval, W U) :=
        ⟨fun t => H (t, ⟨p.val, hpR⟩), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hγY (t : unitInterval) : γ t ∈ Y₁ ∪ X₂ := hYeq ▸ (hStay t ⟨p.val, hpR⟩).1
      have hγ0 : γ 0 ∈ Y₁ := by
        change H (0, ⟨p.val, hpR⟩) ∈ Y₁
        rw [hZero]
        exact p.property
      have hConn : IsPreconnected (range γ) := (isConnected_range γ.continuous).2
      have hEnd1 : H (1, ⟨p.val, hpR⟩) ∈ Y₁ := by
        by_contra hNot
        have hEnd2 : γ 1 ∈ X₂ := (hγY 1).resolve_left hNot
        obtain ⟨_, ⟨s, rfl⟩, hs1, hs2⟩ := hConn X₂ᶜ Y₁ᶜ hX₂.isOpen_compl hY₁.isOpen_compl
          (by
            rintro _ ⟨u, rfl⟩
            rcases hγY u with hu1 | hu2
            · exact Or.inl (fun h2 => disjoint_left.mp hDisjY hu1 h2)
            · exact Or.inr (fun h1 => disjoint_left.mp hDisjY h1 hu2))
          ⟨γ 0, mem_range_self 0, fun h2 => disjoint_left.mp hDisjY hγ0 h2⟩
          ⟨γ 1, mem_range_self 1, hNot⟩
        exact (hγY s).elim hs2 hs1
      rcases hOne ⟨p.val, hpR⟩ with hFr | hD
      · have hInX : H (1, ⟨p.val, hpR⟩) ∈ X₁ ∪ X₂ := hSplit ▸ hX.frontier_subset hFr
        exact Or.inl (hInX.resolve_right (fun h2 => disjoint_left.mp hDisjY hEnd1 h2))
      · exact Or.inr hD
  refine ⟨⟨fun p => ⟨f p, hIn p⟩, hc.subtype_mk _⟩, ?_, ?_⟩
  · intro x hx
    by_cases hx1 : x.val ∈ X₁
    · exact hfL x hx1
    · have hpR : x ∈ R := ⟨hYeq.symm ▸ Or.inl x.property,
        fun hi => hx1 ((hSplit ▸ interior_subset hi).resolve_right (hNotX2 x))⟩
      exact (hfR x hpR).trans (hFix 1 ⟨x.val, hpR⟩ (Or.inr (hx.resolve_left hx1)))
  · intro s x hx
    change f x ∈ sideSet U s
    by_cases hx1 : x.val ∈ X₁
    · exact hfL x hx1 ▸ hx
    · have hpR : x ∈ R := ⟨hYeq.symm ▸ Or.inl x.property,
        fun hi => hx1 ((hSplit ▸ interior_subset hi).resolve_right (hNotX2 x))⟩
      rw [hfR x hpR]
      cases s
      · exact hBot 1 ⟨x.val, hpR⟩ hx
      · exact hTop 1 ⟨x.val, hpR⟩ hx

/-- A continuous disk hitting both disjoint closed components `Y₁` and `X₂` of `Y = Y₁ ⊔ X₂`
must have at least two connected components in its frontier preimage. -/
theorem two_frontier_components_of_split_hits {Y Y₁ X₂ : Set (W U)} {L : NeatFrontier U Y}
    (hY : Y = Y₁ ∪ X₂) (hY₁ : IsClosed Y₁) (hX₂ : IsClosed X₂) (hDisj : Disjoint Y₁ X₂)
    {f : Disk 2 → W U} (hf : ContinuousOn f cutDisk)
    {z₁ z₂ : Disk 2} (hz₁ : z₁ ∈ cutDisk) (hz₂ : z₂ ∈ cutDisk)
    (h₁ : f z₁ ∈ Y₁) (h₂ : f z₂ ∈ X₂) (hFin : Finite (contourComponents L f)) :
    2 ≤ Nat.card (contourComponents L f) := by
  classical
  let seg : ℝ → Disk 2 := fun t => (1 - t) • z₁ + t • z₂
  have hSegIn : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ cutDisk := fun t ht =>
    (convex_closedBall (0 : Disk 2) 1) hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hSegCont : ContinuousOn (f ∘ seg) (Icc (0 : ℝ) 1) :=
    hf.comp (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn (fun t ht => hSegIn t ht)
  let A₁ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | f (seg t) ∈ Y₁}
  have hA₁0 : (0 : ℝ) ∈ A₁ := ⟨⟨le_rfl, zero_le_one⟩, by simpa [seg] using h₁⟩
  have hA₁Bdd : BddAbove A₁ := ⟨1, fun _ ht => ht.1.2⟩
  let t₁ : ℝ := sSup A₁
  have ht₁I : t₁ ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hA₁Bdd hA₁0, csSup_le ⟨0, hA₁0⟩ (fun _ ht => ht.1.2)⟩
  have hA₁Closed : IsClosed A₁ :=
    hSegCont.preimage_isClosed_of_isClosed isClosed_Icc hY₁
  have ht₁Mem : t₁ ∈ A₁ := hA₁Closed.csSup_mem ⟨0, hA₁0⟩ hA₁Bdd
  have ht₁Lt1 : t₁ < 1 := lt_of_le_of_ne ht₁I.2 (fun he =>
    disjoint_left.mp hDisj (by simpa [seg, he] using ht₁Mem.2) h₂)
  have hw₁ : f (seg t₁) ∈ frontier Y₁ := by
    refine ⟨hY₁.closure_eq.symm ▸ ht₁Mem.2, fun hInt => ?_⟩
    have hMem : (f ∘ seg) ⁻¹' interior Y₁ ∈ 𝓝[Icc (0 : ℝ) 1] t₁ :=
      (hSegCont t₁ ht₁I) (isOpen_interior.mem_nhds hInt)
    obtain ⟨δ, hδ, hδSub⟩ := Metric.mem_nhdsWithin_iff.mp hMem
    let s := min (t₁ + δ / 2) 1
    have hs1 : t₁ < s := lt_min (by linarith) ht₁Lt1
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ht₁I.1.trans hs1.le, min_le_right _ _⟩
    have hsB : s ∈ ball t₁ δ := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]
      linarith [min_le_left (t₁ + δ / 2) 1]
    have hsY₁ : f (seg s) ∈ Y₁ := interior_subset (hδSub ⟨hsB, hsI⟩)
    exact not_lt_of_ge (le_csSup hA₁Bdd ⟨hsI, hsY₁⟩) hs1
  let A₂ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | f (seg t) ∈ X₂}
  have hA₂1 : (1 : ℝ) ∈ A₂ := ⟨⟨zero_le_one, le_rfl⟩, by simpa [seg] using h₂⟩
  have hA₂Bdd : BddBelow A₂ := ⟨0, fun _ ht => ht.1.1⟩
  let t₂ : ℝ := sInf A₂
  have ht₂I : t₂ ∈ Icc (0 : ℝ) 1 := ⟨le_csInf ⟨1, hA₂1⟩ (fun _ ht => ht.1.1), csInf_le hA₂Bdd hA₂1⟩
  have hA₂Closed : IsClosed A₂ :=
    hSegCont.preimage_isClosed_of_isClosed isClosed_Icc hX₂
  have ht₂Mem : t₂ ∈ A₂ := hA₂Closed.csInf_mem ⟨1, hA₂1⟩ hA₂Bdd
  have ht₂Gt0 : 0 < t₂ := lt_of_le_of_ne ht₂I.1 (fun he =>
    disjoint_left.mp hDisj h₁ (by simpa [seg, ← he] using ht₂Mem.2))
  have hw₂ : f (seg t₂) ∈ frontier X₂ := by
    refine ⟨hX₂.closure_eq.symm ▸ ht₂Mem.2, fun hInt => ?_⟩
    have hMem : (f ∘ seg) ⁻¹' interior X₂ ∈ 𝓝[Icc (0 : ℝ) 1] t₂ :=
      (hSegCont t₂ ht₂I) (isOpen_interior.mem_nhds hInt)
    obtain ⟨δ, hδ, hδSub⟩ := Metric.mem_nhdsWithin_iff.mp hMem
    let s := max (t₂ - δ / 2) 0
    have hs2 : s < t₂ := max_lt (by linarith) ht₂Gt0
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, hs2.le.trans ht₂I.2⟩
    have hsB : s ∈ ball t₂ δ := by
      rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs2)]
      linarith [le_max_left (t₂ - δ / 2) 0]
    have hsX₂ : f (seg s) ∈ X₂ := interior_subset (hδSub ⟨hsB, hsI⟩)
    exact not_lt_of_ge (csInf_le hA₂Bdd ⟨hsI, hsX₂⟩) hs2
  have hFr : frontier Y = frontier Y₁ ∪ frontier X₂ := hY ▸ frontier_union_disjoint_closed hY₁ hX₂ hDisj
  have hp₁ : seg t₁ ∈ diskFrontierPreimage L f := by
    rw [diskFrontierPreimage_eq, hFr]
    exact ⟨hSegIn t₁ ht₁I, Or.inl hw₁⟩
  have hp₂ : seg t₂ ∈ diskFrontierPreimage L f := by
    rw [diskFrontierPreimage_eq, hFr]
    exact ⟨hSegIn t₂ ht₂I, Or.inr hw₂⟩
  let c₁ : contourComponents L f := ⟨_, seg t₁, hp₁, rfl⟩
  let c₂ : contourComponents L f := ⟨_, seg t₂, hp₂, rfl⟩
  have hNe : c₁ ≠ c₂ := by
    intro hEq
    have hV : connectedComponentIn (diskFrontierPreimage L f) (seg t₁) =
        connectedComponentIn (diskFrontierPreimage L f) (seg t₂) := congrArg Subtype.val hEq
    have hMem : seg t₂ ∈ connectedComponentIn (diskFrontierPreimage L f) (seg t₁) := by
      rw [hV]
      exact mem_connectedComponentIn hp₂
    have hConn : IsPreconnected (f '' connectedComponentIn (diskFrontierPreimage L f) (seg t₁)) :=
      isPreconnected_connectedComponentIn.image f
        (hf.mono ((connectedComponentIn_subset _ _).trans (fun _ hz => hz.1)))
    have hSub : f '' connectedComponentIn (diskFrontierPreimage L f) (seg t₁) ⊆ X₂ᶜ ∪ Y₁ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      have hzF : f z ∈ frontier Y := by
        have hzP := connectedComponentIn_subset _ _ hz
        rw [diskFrontierPreimage_eq] at hzP
        exact hzP.2
      rw [hFr] at hzF
      rcases hzF with h1 | h2
      · exact Or.inl (fun hx2 => disjoint_left.mp hDisj (hY₁.frontier_subset h1) hx2)
      · exact Or.inr (fun hx1 => disjoint_left.mp hDisj hx1 (hX₂.frontier_subset h2))
    obtain ⟨w, ⟨z, hz, rfl⟩, hw1', hw2'⟩ := hConn X₂ᶜ Y₁ᶜ hX₂.isOpen_compl hY₁.isOpen_compl hSub
      ⟨f (seg t₁), mem_image_of_mem f (mem_connectedComponentIn hp₁),
        fun hx2 => disjoint_left.mp hDisj (hY₁.frontier_subset hw₁) hx2⟩
      ⟨f (seg t₂), mem_image_of_mem f hMem,
        fun hx1 => disjoint_left.mp hDisj hx1 (hX₂.frontier_subset hw₂)⟩
    have hzF : f z ∈ frontier Y := by
      have hzP := connectedComponentIn_subset _ _ hz
      rw [diskFrontierPreimage_eq] at hzP
      exact hzP.2
    rw [hFr] at hzF
    exact hzF.elim (fun h1 => hw2' (hY₁.frontier_subset h1)) (fun h2 => hw1' (hX₂.frontier_subset h2))
  let g : Fin 2 → contourComponents L f := fun k => if k = 0 then c₁ else c₂
  have hg : Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g, Ne.symm hNe]
  let _ : Fintype (contourComponents L f) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Fintype.card_le_of_injective g hg

end Poincare4D.H1.Handle.I3V
