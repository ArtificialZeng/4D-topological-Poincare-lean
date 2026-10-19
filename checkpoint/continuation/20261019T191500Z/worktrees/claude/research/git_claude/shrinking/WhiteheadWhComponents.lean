import WhiteheadWhSlices

/-!
# The components of `Wh` in the prototype are the slices

In the prototype `X_n = rotStage n × (depth-(n−1) cells)` we have `⋂ X_n = whSet = whSpatial × cantorSet`. This file
proves that the connected components of `whSet` are exactly the slices `whSlice c`, so Freedman's (3)/(4) hold for the
actual components `ω` of `Wh`:

* `isPreconnected_iInter_of_antitone`: a decreasing sequence of compact preconnected sets in a Hausdorff space has a
  preconnected intersection;
* `isConnected_rotStage`, `isPreconnected_whSpatial`: hence the spatial Whitehead continuum is preconnected;
* `exists_notMem_cantorSet_between`, `cantorSet_subsingleton_of_isPreconnected`: between two Cantor points there is a
  point of an open gap, so a preconnected subset of the Cantor set has at most one point;
* `connectedComponentIn_whSet`: the component of `x ∈ whSet` is `whSlice x.2.1`;
* `exists_outer_family_components`: the prototype outer induction with (3)/(4) for the components of `whSet`.

Not claimed: ramified or signed designs, the Casson pair, standardness, DET, the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology

section WhComponents

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- **Nested compact preconnected sets have a preconnected intersection** (Hausdorff space). -/
theorem isPreconnected_iInter_of_antitone {X : Type*} [TopologicalSpace X] [T2Space X] {K : ℕ → Set X}
    (hK : ∀ n, IsCompact (K n)) (hconn : ∀ n, IsPreconnected (K n)) (hanti : Antitone K) :
    IsPreconnected (⋂ n, K n) := by
  rw [isPreconnected_closed_iff]
  intro A B hA hB hAB hKA hKB
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hKc : IsCompact (⋂ n, K n) :=
    (hK 0).of_isClosed_subset (isClosed_iInter fun n => (hK n).isClosed) (iInter_subset _ 0)
  have hdisj : Disjoint ((⋂ n, K n) ∩ A) ((⋂ n, K n) ∩ B) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx, hxA⟩ ⟨-, hxB⟩
    have hmem : x ∈ (⋂ n, K n) ∩ (A ∩ B) := ⟨hx, hxA, hxB⟩
    rw [hne] at hmem
    exact hmem
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hKc.inter_right hA) (hKc.inter_right hB) hdisj
  have hsub : (⋂ n, K n) ⊆ U ∪ V := fun x hx =>
    (hAB hx).elim (fun h => Or.inl (hAU ⟨hx, h⟩)) (fun h => Or.inr (hBV ⟨hx, h⟩))
  -- some `K n` lies in `U ∪ V`
  obtain ⟨n, hn⟩ : ∃ n, Disjoint (K 0) (K n ∩ (U ∪ V)ᶜ) := by
    refine (hK 0).elim_directed_family_closed (fun n => K n ∩ (U ∪ V)ᶜ)
      (fun n => (hK n).isClosed.inter (hU.union hV).isClosed_compl) ?_ ?_
    · rw [Set.disjoint_left]
      intro x _ hx
      have hx' := mem_iInter.1 hx
      exact (hx' 0).2 (hsub (mem_iInter.2 fun n => (hx' n).1))
    · intro i j
      exact ⟨max i j, fun x hx => ⟨hanti (le_max_left i j) hx.1, hx.2⟩,
        fun x hx => ⟨hanti (le_max_right i j) hx.1, hx.2⟩⟩
  have hnsub : K n ⊆ U ∪ V := by
    intro x hx
    by_contra hxUV
    exact Set.disjoint_left.1 hn (hanti (Nat.zero_le n) hx) ⟨hx, hxUV⟩
  obtain ⟨a, ha⟩ := hKA
  obtain ⟨b, hb⟩ := hKB
  obtain ⟨z, -, hzU, hzV⟩ := (hconn n) U V hU hV hnsub ⟨a, mem_iInter.1 ha.1 n, hAU ha⟩
    ⟨b, mem_iInter.1 hb.1 n, hBV hb⟩
  exact Set.disjoint_left.1 hUV hzU hzV

theorem isConnected_stageT : IsConnected stageT := by
  have hc : IsConnected (univ ×ˢ closedBall (0 : ℂ) 2 : Set (ℝ × ℂ)) :=
    isConnected_univ.prod ((convex_closedBall (0 : ℂ) 2).isConnected (nonempty_closedBall.2 (by norm_num)))
  have himg : (fun q : ℝ × ℂ => ((q.1 : Real.Angle), q.2)) '' (univ ×ˢ closedBall (0 : ℂ) 2) = stageT := by
    ext x
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact ⟨mem_univ _, hq⟩
    · rintro ⟨-, hx⟩
      induction x using Prod.rec with
      | mk a z =>
        induction a using Real.Angle.induction_on with
        | h t => exact ⟨(t, z), ⟨mem_univ _, hx⟩, rfl⟩
  rw [← himg]
  exact hc.image _ ((Real.Angle.continuous_coe.comp continuous_fst).prodMk continuous_snd).continuousOn

theorem isConnected_rotStage (n : ℕ) : IsConnected (rotStage n) := by
  rw [show rotStage n = spatialParent n '' rotStage 0 from rotStage_add n 0]
  exact isConnected_stageT.image _ (continuousOn_spatialParent n)

/-- **The spatial Whitehead continuum of the prototype is preconnected.** -/
theorem isPreconnected_whSpatial : IsPreconnected whSpatial :=
  isPreconnected_iInter_of_antitone isCompact_rotStage (fun n => (isConnected_rotStage n).isPreconnected)
    (antitone_nat_of_succ_le rotStage_succ_subset)

theorem cantor_mem_children {w : List Bool} {x : ℝ} (hx : x ∈ cantorSet) (hw : x ∈ cell w) :
    x ≤ leftEndpoint w ∨ rightEndpoint w ≤ x := by
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hw
  by_contra h
  push Not at h
  have hmem : wordMap w s ∈ openGap w := ⟨h.1, h.2⟩
  exact notMem_cantorSet_of_mem_openGap hmem hx

/-- **Between two Cantor points there is a point of an open gap.** -/
theorem exists_notMem_cantorSet_between {x y : ℝ} (hx : x ∈ cantorSet) (hy : y ∈ cantorSet) (hxy : x < y) :
    ∃ z, x < z ∧ z < y ∧ z ∉ cantorSet := by
  by_contra hno
  push Not at hno
  -- common cells at every depth
  have hcells : ∀ n : ℕ, ∃ w : List Bool, w.length = n ∧ x ∈ cell w ∧ y ∈ cell w := by
    intro n
    induction n with
    | zero =>
      refine ⟨[], rfl, ?_, ?_⟩
      · rw [cell_nil]; exact cantorSet_subset_unitInterval hx
      · rw [cell_nil]; exact cantorSet_subset_unitInterval hy
    | succ n ih =>
      obtain ⟨w, hw, hxw, hyw⟩ := ih
      have hcx := cantor_mem_children hx hxw
      have hcy := cantor_mem_children hy hyw
      -- the children of the cell `w`
      have hleft : ∀ {z : ℝ}, z ∈ cell w → z ≤ leftEndpoint w → z ∈ cell (w ++ [false]) := by
        intro z hz hzl
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
        rw [cell_append, cell_single_false]
        refine ⟨s, ⟨hs0, ?_⟩, rfl⟩
        by_contra hs
        push Not at hs
        exact absurd hzl (not_le.2 (wordMap_strictMono w hs))
      have hright : ∀ {z : ℝ}, z ∈ cell w → rightEndpoint w ≤ z → z ∈ cell (w ++ [true]) := by
        intro z hz hzr
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
        rw [cell_append, cell_single_true]
        refine ⟨s, ⟨?_, hs1⟩, rfl⟩
        by_contra hs
        push Not at hs
        exact absurd hzr (not_le.2 (wordMap_strictMono w hs))
      have hlen : (w ++ [false]).length = n + 1 := by simp [hw]
      have hlen' : (w ++ [true]).length = n + 1 := by simp [hw]
      rcases hcx with hxl | hxr <;> rcases hcy with hyl | hyr
      · exact ⟨w ++ [false], hlen, hleft hxw hxl, hleft hyw hyl⟩
      · -- the open gap of `w` lies between `x` and `y`
        have hg := leftEndpoint_lt_rightEndpoint w
        have hz : gapCentre w ∈ openGap w := ⟨by unfold gapCentre; linarith, by unfold gapCentre; linarith⟩
        exact absurd (hno (gapCentre w) (by unfold gapCentre; linarith) (by unfold gapCentre; linarith))
          (notMem_cantorSet_of_mem_openGap hz)
      · have hg := leftEndpoint_lt_rightEndpoint w
        linarith
      · exact ⟨w ++ [true], hlen', hright hxw hxr, hright hyw hyr⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < y - x) (by norm_num : (1 / 3 : ℝ) < 1)
  obtain ⟨w, hw, hxw, hyw⟩ := hcells n
  have hd := abs_sub_le_of_mem_cell hyw hxw
  rw [hw, abs_of_pos (by linarith)] at hd
  linarith

/-- **A preconnected subset of the Cantor set has at most one point.** -/
theorem cantorSet_subsingleton_of_isPreconnected {S : Set ℝ} (hS : IsPreconnected S) (hSC : S ⊆ cantorSet) :
    S.Subsingleton := by
  intro x hx y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨z, hxz, hzy, hz⟩ := exists_notMem_cantorSet_between (hSC hx) (hSC hy) hlt
    exact hz (hSC (hS.Icc_subset hx hy ⟨hxz.le, hzy.le⟩))
  · obtain ⟨z, hyz, hzx, hz⟩ := exists_notMem_cantorSet_between (hSC hy) (hSC hx) hlt
    exact hz (hSC (hS.Icc_subset hy hx ⟨hyz.le, hzx.le⟩))

/-- `⋂ X_n` in the prototype: the spatial Whitehead continuum times the Cantor set. -/
def whSet : Set Ambient := {x | (x.1, x.2.2) ∈ whSpatial ∧ x.2.1 ∈ cantorSet}

theorem isPreconnected_whSlice (c : ℝ) : IsPreconnected (whSlice c) := by
  have himg : (fun y : Real.Angle × ℂ => ((y.1, c, y.2) : Ambient)) '' whSpatial = whSlice c := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
    · rintro ⟨hx, hc⟩
      exact ⟨(x.1, x.2.2), hx, by rw [← hc]⟩
  rw [← himg]
  exact isPreconnected_whSpatial.image _
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn

/-- **The components of `⋂ X_n` are the slices.** -/
theorem connectedComponentIn_whSet {x : Ambient} (hx : x ∈ whSet) : connectedComponentIn whSet x = whSlice x.2.1 := by
  apply Subset.antisymm
  · intro y hy
    have hyW : y ∈ whSet := connectedComponentIn_subset _ _ hy
    have hpc : IsPreconnected ((fun z : Ambient => z.2.1) '' connectedComponentIn whSet x) :=
      (isPreconnected_connectedComponentIn).image _ (continuous_fst.comp continuous_snd).continuousOn
    have hsub : (fun z : Ambient => z.2.1) '' connectedComponentIn whSet x ⊆ cantorSet := by
      rintro _ ⟨z, hz, rfl⟩
      exact (connectedComponentIn_subset _ _ hz).2
    have hss := cantorSet_subsingleton_of_isPreconnected hpc hsub
    exact ⟨hyW.1, hss ⟨y, hy, rfl⟩ ⟨x, mem_connectedComponentIn hx, rfl⟩⟩
  · refine (isPreconnected_whSlice x.2.1).subset_connectedComponentIn ⟨hx.1, rfl⟩ ?_
    rintro y ⟨hy, hc⟩
    exact ⟨hy, by rw [hc]; exact hx.2⟩

/-- **The prototype outer induction with Freedman's (3)/(4) for the components of `Wh`.** Besides the tagged output and
(1), (2) of `exists_outer_family`:
* (3) every placed disk meets every component `connectedComponentIn whSet x` of `⋂ X_n` in at most one point;
* (4) every component meets at most one placed disk, over all gaps and tags. -/
theorem exists_outer_family_components (I : List Bool → Type*) [∀ v, Finite (I v)] :
    ∃ (W : List Bool → ℝ) (θ : (v : List Bool) → I v → ℝ × ℝ → ℝ) (ε κ : List Bool → ℝ),
      (∀ v, 0 < ε v ∧ 0 < κ v ∧ ε v + κ v < (1 / 3 : ℝ) ^ (v.length + 1) ∧
        TaggedOutput (I v) v (ε v) (κ v) (W v) (θ v)) ∧
      (∀ v (t : I v), ∀ x ∈ placedDisk v (θ v t),
        x.2.1 ∈ Ioo 0 1 ∧ x ∉ middleThirdBoxes ∧ x ∉ futureUpperBoxes v) ∧
      (∀ v v' : List Bool, v ≠ v' → ∀ (t : I v) (t' : I v'),
        Disjoint (placedDisk v (θ v t)) (placedDisk v' (θ v' t'))) ∧
      (∀ v (t : I v), ∀ x ∈ whSet, (placedDisk v (θ v t) ∩ connectedComponentIn whSet x).Subsingleton) ∧
      (∀ x ∈ whSet, ∀ (a b : Σ v, I v), (placedDisk a.1 (θ a.1 a.2) ∩ connectedComponentIn whSet x).Nonempty →
        (placedDisk b.1 (θ b.1 b.2) ∩ connectedComponentIn whSet x).Nonempty → a = b) := by
  obtain ⟨W, θ, ε, κ, hgood, h1, h2, h3, h4⟩ := exists_outer_family_wh I
  refine ⟨W, θ, ε, κ, hgood, h1, h2, fun v t x hx => ?_, fun x hx a b ha hb => ?_⟩
  · rw [connectedComponentIn_whSet hx]
    exact h3 v t x.2.1
  · rw [connectedComponentIn_whSet hx] at ha hb
    exact h4 x.2.1 a b ha hb

end WhComponents

end Poincare4D.BingShrinking.Whitehead
