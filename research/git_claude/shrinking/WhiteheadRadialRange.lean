import WhiteheadGapFamily
import WhiteheadUpperDiagonal

/-!
# Radial range of the placed disks: separation from every shallower or equal-depth gap

Freedman 1982, p. 402: `A = H − (𝔅 ∪ int(D' × int D'))`, where the middle-third boxes `𝔅 = ⋃_k int(X_k) ∩ (k-th
middle thirds)`. A disk over the gap `v` has its heights within `ε + κ` of the closed gap `v`
(`SubinductionDisk.mem_window`, `6d4a31e2`). This file proves the radial half of the membership in `A`:

* `gap_separated_of_length_le`: a closed gap `e ≠ v` with `|e| ≤ |v|` is at distance `≥ (1/3)^(|v|+1)` from the
  closed gap `v` (DS045 words; the bound is attained, e.g. `e = []`, `v = [false]`).
* `window_disjoint_closedGap`: hence a window of radius `δ < (1/3)^(|v|+1)` around `closedGap v` misses every such
  closed gap, in particular every shallower and every other equal-depth middle third.
* `window_subset_unit`: such a window lies in the open radial interval `(0, 1)`.

Not claimed: the spatial half (the deeper boxes are `WhiteheadUpperDiagonal`, the own box is the placed open box), the
identification of `X_n`, `𝔅` and `A` for the signed/ramified designs, or the outer induction.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology

section RadialRange

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- **Gap separation for `|e| ≤ |v|`.** Distinct closed gaps with `|e| ≤ |v|` are at distance `≥ (1/3)^(|v|+1)`. -/
theorem gap_separated_of_length_le : ∀ (e v : List Bool), e.length ≤ v.length → e ≠ v →
    rightEndpoint e + (1 / 3 : ℝ) ^ (v.length + 1) ≤ leftEndpoint v ∨
      rightEndpoint v + (1 / 3 : ℝ) ^ (v.length + 1) ≤ leftEndpoint e
  | [], [], _, h => absurd rfl h
  | _ :: _, [], hl, _ => by simp at hl
  | [], false :: w, _, _ => by
    right
    have hr := rightEndpoint_le_one_sub w
    rw [rightEndpoint_false, leftEndpoint_nil, List.length_cons, pow_succ]
    linarith
  | [], true :: w, _, _ => by
    left
    have hl := pow_le_leftEndpoint w
    rw [rightEndpoint_nil, leftEndpoint_true, List.length_cons, pow_succ]
    linarith
  | false :: e, false :: w, hl, h => by
    have hl' : e.length ≤ w.length := by simpa using hl
    have hw : e ≠ w := fun h' => h (by rw [h'])
    rcases gap_separated_of_length_le e w hl' hw with hlt | hlt
    · left
      rw [rightEndpoint_false, leftEndpoint_false, List.length_cons, pow_succ]
      linarith
    · right
      rw [rightEndpoint_false, leftEndpoint_false, List.length_cons, pow_succ]
      linarith
  | true :: e, true :: w, hl, h => by
    have hl' : e.length ≤ w.length := by simpa using hl
    have hw : e ≠ w := fun h' => h (by rw [h'])
    rcases gap_separated_of_length_le e w hl' hw with hlt | hlt
    · left
      rw [rightEndpoint_true, leftEndpoint_true, List.length_cons, pow_succ]
      linarith
    · right
      rw [rightEndpoint_true, leftEndpoint_true, List.length_cons, pow_succ]
      linarith
  | false :: e, true :: w, _, _ => by
    left
    have hr := rightEndpoint_lt_one e
    have hl0 := zero_lt_leftEndpoint w
    have hP : (1 / 3 : ℝ) ^ (w.length + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [rightEndpoint_false, leftEndpoint_true, List.length_cons, pow_succ]
    linarith
  | true :: e, false :: w, _, _ => by
    right
    have hr := rightEndpoint_lt_one w
    have hl0 := zero_lt_leftEndpoint e
    have hP : (1 / 3 : ℝ) ^ (w.length + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [rightEndpoint_false, leftEndpoint_true, List.length_cons, pow_succ]
    linarith

/-- **The radial window misses every shallower or equal-depth closed gap.** -/
theorem window_disjoint_closedGap {e v : List Bool} (hlen : e.length ≤ v.length) (hne : e ≠ v) {δ : ℝ}
    (hδ : δ < (1 / 3 : ℝ) ^ (v.length + 1)) :
    Disjoint (Ioo (leftEndpoint v - δ) (rightEndpoint v + δ)) (closedGap e) := by
  rw [Set.disjoint_left]
  intro y hy hye
  have hye' : leftEndpoint e ≤ y ∧ y ≤ rightEndpoint e := hye
  rcases gap_separated_of_length_le e v hlen hne with hs | hs
  · linarith [hy.1, hye'.2]
  · linarith [hy.2, hye'.1]

/-- **The radial window lies in `(0, 1)`.** -/
theorem window_subset_unit (v : List Bool) {δ : ℝ} (hδ : δ ≤ (1 / 3 : ℝ) ^ (v.length + 1)) :
    Ioo (leftEndpoint v - δ) (rightEndpoint v + δ) ⊆ Ioo 0 1 := by
  intro y hy
  have h1 := pow_le_leftEndpoint v
  have h2 := rightEndpoint_le_one_sub v
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- For a sub-induction disk with `ε + κ < (1/3)^(|v|+1)`: every height avoids every closed gap `e ≠ v` with
`|e| ≤ |v|`, and lies in `(0, 1)`. -/
theorem SubinductionDisk.radial_range {v : List Bool} {κ W ε : ℝ} {θ : ℝ × ℝ → ℝ} (hd : SubinductionDisk v κ W θ)
    (hW0 : 0 ≤ W) (hWε : W < gapHalfWidth v + ε) (hsmall : ε + κ < (1 / 3 : ℝ) ^ (v.length + 1)) (p : ℝ × ℝ) :
    θ p ∈ Ioo 0 1 ∧ ∀ e : List Bool, e.length ≤ v.length → e ≠ v → θ p ∉ closedGap e := by
  have hw := hd.mem_window hW0 hWε p
  have hw' : θ p ∈ Ioo (leftEndpoint v - (ε + κ)) (rightEndpoint v + (ε + κ)) :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  exact ⟨window_subset_unit v hsmall.le hw', fun e he hne hpe =>
    Set.disjoint_left.1 (window_disjoint_closedGap he hne hsmall) hw' hpe⟩

end RadialRange

/-! ### The spatial half: interiors of the placed stages and the own open box -/

section OwnBox

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- If `f` is continuous and injective on an open `U ⊇ S` and `f s` is interior to `f '' S`, then `s` is interior to
`S`. -/
theorem mem_interior_of_mem_interior_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {U S : Set X} (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U) (hSU : S ⊆ U) {s : X} (hs : s ∈ S)
    (hy : f s ∈ interior (f '' S)) : s ∈ interior S := by
  refine mem_interior.2 ⟨U ∩ f ⁻¹' interior (f '' S), ?_, hf.isOpen_inter_preimage hU isOpen_interior, hSU hs, hy⟩
  rintro s' ⟨hs'U, hs'⟩
  obtain ⟨s'', hs'', he⟩ := interior_subset hs'
  rwa [← hinj (hSU hs'') hs'U he]

/-- The open chart domain `‖ζ‖ < wtR` of `tubeChart`. -/
def chartDomain : Set (Real.Angle × ℂ) := {x | ‖x.2‖ < wtR}

theorem isOpen_chartDomain : IsOpen chartDomain := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

theorem stageT_subset_chartDomain : stageT ⊆ chartDomain := fun x hx =>
  lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx.2) (by unfold wtR; norm_num)

theorem continuousOn_rotChart_chartDomain : ContinuousOn rotChart chartDomain :=
  tubeChart.continuousOn.comp continuous_rotSrc.continuousOn (fun _ hx => mem_tubeChart_source hx)

theorem injOn_rotChart_chartDomain : InjOn rotChart chartDomain := by
  intro x hx y hy h
  have h' := tubeChart.injOn (mem_tubeChart_source (x := rotSrc x) hx) (mem_tubeChart_source (x := rotSrc y) hy) h
  have h1 : x.1 + (rotA : Real.Angle) = y.1 + (rotA : Real.Angle) := by have := congrArg Prod.fst h'; exact this
  have h2 : x.2 = y.2 := by have := congrArg Prod.snd h'; exact this
  exact Prod.ext (add_right_cancel h1) h2

/-- Removing the parent maps preserves interior points: a point whose parent image is interior to stage `n + 1` is
interior to stage `1`. -/
theorem mem_interior_rotStage_one_of_parent {y : Real.Angle × ℂ} (hy : y ∈ stageT) :
    ∀ n : ℕ, spatialParent n y ∈ interior (rotStage (n + 1)) → y ∈ interior (rotStage 1)
  | 0, h => h
  | n + 1, h => by
    have hmem : spatialParent n y ∈ rotStage (n + 1) := by
      have h1 : spatialParent (n + 1) y ∈ rotStage (n + 1 + 1) := interior_subset h
      exact (spatialParent_mem_rotStage_iff n 1 hy).2 ((spatialParent_mem_rotStage_iff (n + 1) 1 hy).1 h1)
    rw [spatialParent_succ] at h
    have hstep : spatialParent n y ∈ interior (rotStage (n + 1)) :=
      mem_interior_of_mem_interior_image isOpen_chartDomain continuousOn_rotChart_chartDomain
        injOn_rotChart_chartDomain ((rotStage_subset_stageT _).trans stageT_subset_chartDomain) hmem h
    exact mem_interior_rotStage_one_of_parent hy n hstep

/-- The interior of the first stage lies in the OPEN tube `tubeChart '' (univ ×ˢ ball 0 2)`. -/
theorem interior_rotStage_one_subset : interior (rotStage 1) ⊆ tubeChart '' (univ ×ˢ ball (0 : ℂ) 2) := by
  intro y hy
  rw [rotStage_one] at hy
  obtain ⟨s, hs, rfl⟩ := interior_subset hy
  have hsrc : stageT ⊆ tubeChart.source := fun x hx => mem_tubeChart_source (stageT_subset_chartDomain hx)
  have hint := mem_interior_of_mem_interior_image tubeChart.open_source tubeChart.continuousOn tubeChart.injOn hsrc
    hs hy
  have hint' : interior stageT = univ ×ˢ ball (0 : ℂ) 2 := by
    rw [stageT, interior_prod_eq, interior_univ, interior_closedBall _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hint'] at hint
  exact ⟨s, hint, rfl⟩

theorem rotStage_succ_subset (k : ℕ) : rotStage (k + 1) ⊆ rotStage k := by
  have h0 : rotStage k = spatialParent k '' rotStage 0 := rotStage_add k 0
  rw [rotStage_add k 1, h0]
  exact image_mono (rotStage_subset_stageT 1)

theorem openGap_subset_closedGap (e : List Bool) : openGap e ⊆ closedGap e := Ioo_subset_Icc_self

/-- The open diagonal (middle-third) box of the word `e` in the prototype: the interior of the spatial stage
`|e| + 1` times the open gap `e` (Freedman's `int(X_k) ∩ (k-th middle thirds)`, `k = |e| + 1`). -/
def diagonalBox (e : List Bool) : Set Ambient :=
  {x | (x.1, x.2.2) ∈ interior (rotStage (e.length + 1)) ∧ x.2.1 ∈ openGap e}

/-- All open middle-third boxes `𝔅` of the prototype. -/
def middleThirdBoxes : Set Ambient := {x | ∃ e : List Bool, x ∈ diagonalBox e}

/-- **The own box**: the placed disk of the gap `v` misses its own open diagonal box. This is the per-disk open-box
avoidance, transported through the `|v|` parent maps by interiors. -/
theorem placedDisk_disjoint_ownBox (v : List Bool) (θ : ℝ × ℝ → ℝ)
    (hbox : Disjoint (heightLift θ '' truncDisk 2) (spanOpenBox 2 (gapCentre v) (gapHalfWidth v))) :
    Disjoint (placedDisk v θ) (diagonalBox v) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨hsp, hlev⟩
  have hint := mem_interior_rotStage_one_of_parent (spanMap_mem_stageT_of_truncDisk hp) v.length hsp
  have htube := interior_rotStage_one_subset hint
  refine Set.disjoint_left.1 hbox ⟨p, hp, rfl⟩ ⟨htube, ?_⟩
  have hl := gapCentre_sub v
  have hr := gapCentre_add v
  have hlev' : θ p ∈ openGap v := hlev
  exact ⟨by rw [hl]; exact hlev'.1, by rw [hr]; exact hlev'.2⟩

/-- **Membership of the placed disk in `A − J`** (prototype). A sub-induction disk over the gap `v` with
`ε + κ < (1/3)^(|v|+1)`, placed through its `|v|` parent maps, has:
* radial coordinate in `(0, 1)`;
* no point in any open middle-third box. Shallower and other equal-depth boxes are excluded radially, the own box
  by the placed open-box avoidance, and deeper boxes because they lie in the future upper boxes;
* no point in any future upper box (`J`). -/
theorem placedDisk_mem_A {v : List Bool} {κ W ε : ℝ} {θ : ℝ × ℝ → ℝ} (hd : SubinductionDisk v κ W θ)
    (hW0 : 0 ≤ W) (hWε : W < gapHalfWidth v + ε) (hsmall : ε + κ < (1 / 3 : ℝ) ^ (v.length + 1)) :
    ∀ x ∈ placedDisk v θ, x.2.1 ∈ Ioo 0 1 ∧ x ∉ middleThirdBoxes ∧ x ∉ futureUpperBoxes v := by
  have hfut := placedDisk_disjoint_futureUpperBoxes v θ hd.2.2.2.1 hd.2.2.2.2.2.2.2.1
  have hown := placedDisk_disjoint_ownBox v θ hd.2.2.2.2.2.2.2.2.1
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hrange := hd.radial_range hW0 hWε hsmall p
  refine ⟨hrange.1, ?_, Set.disjoint_left.1 hfut ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩
  rintro ⟨e, hsp, hlev⟩
  rcases lt_trichotomy e.length v.length with hlt | heq | hgt
  · exact hrange.2 e hlt.le (fun h => by rw [h] at hlt; exact lt_irrefl _ hlt) (openGap_subset_closedGap e hlev)
  · by_cases hev : e = v
    · subst hev
      exact Set.disjoint_left.1 hown ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨hsp, hlev⟩
    · exact hrange.2 e heq.le hev (openGap_subset_closedGap e hlev)
  · exact Set.disjoint_left.1 hfut ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      ⟨e, hgt, rotStage_succ_subset e.length (interior_subset hsp), openGap_subset_closedGap e hlev⟩

/-- **The tagged family placed in `A − J`**, with the finite-layer clearance: for `ε + κ < (1/3)^(|v|+1)`, the complete
output of `exists_tagged_subinduction`, every tag's placed disk in `A − J` (radially in `(0, 1)`, outside `𝔅` and
outside the future upper boxes), and the finite-layer radial clearance. -/
theorem exists_tagged_placed_in_A (I : Type*) [Finite I] (v : List Bool) (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ)
    (hsmall : ε + κ < (1 / 3 : ℝ) ^ (v.length + 1)) :
    ∃ (W : ℝ) (θ : I → ℝ × ℝ → ℝ),
      TaggedOutput I v ε κ W θ ∧
      (∀ t : I, IsCompact (placedDisk v (θ t)) ∧
        ∀ x ∈ placedDisk v (θ t), x.2.1 ∈ Ioo 0 1 ∧ x ∉ middleThirdBoxes ∧ x ∉ futureUpperBoxes v) ∧
      (∀ m : ℕ, v.length < m → ∃ r : ℝ, 0 < r ∧
        ∀ (t : I) (e : List Bool), e.length = m → Disjoint (placedDisk v (θ t)) (radialThickening e r)) := by
  obtain ⟨W, θ, hout, hcpt, hclear⟩ := exists_tagged_upper_diagonal_clearance I v ε κ hε hκ
  have hout' := hout
  obtain ⟨hW1, hW2, -, -, hdisk, -⟩ := hout'
  have hW0 : 0 ≤ W := by linarith [gapHalfWidth_pos v]
  exact ⟨W, θ, hout, fun t => ⟨(hcpt t).1, placedDisk_mem_A (hdisk t) hW0 hW2 hsmall⟩, hclear⟩

end OwnBox

end Poincare4D.BingShrinking.Whitehead
