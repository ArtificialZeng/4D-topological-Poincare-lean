import WhiteheadOuterInduction

/-!
# The Whitehead slices of the prototype and Freedman's properties (3)/(4)

In the prototype `X_n = rotStage n × (depth-(n−1) cells)`, the intersection `⋂ X_n` is
`whSpatial × cantorSet`, where `whSpatial = ⋂ rotStage n`. Its slices `whSlice c` (`c` a Cantor level) are the
candidates for the components `ω` of `Wh`. Proving that they ARE the components needs the connectedness of
`whSpatial`, which is not formalized here; the properties below are stated for the slices.

* `spanMap_truncEdge_not_mem_rotStage_two`: the original truncated boundary never reaches stage `2`, since stage `2`
  lies in the tube of normal radius `17/64`.
* `placed_mem_whSpatial_iff`: hence a placed point in `whSpatial` comes from the model limit set `hatchLimitSet`.
* `exists_outer_family_wh` combines this with the prototype outer induction (`exists_outer_family`, `c934b3a0`):
  * (3) each placed disk meets each slice in at most one point;
  * (4) each slice meets at most one placed disk (over all gaps and tags);
  * together with (1) and (2) as before.

Not claimed: that the slices are exactly the components of `Wh` (connectedness of `whSpatial`), ramified or signed
designs, the Casson pair, standardness, DET, the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology

section WhSlices

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- The spatial Whitehead continuum of the prototype: the intersection of all rotated stages. -/
def whSpatial : Set (Real.Angle × ℂ) := ⋂ n, rotStage n

/-- The slice of `⋂ X_n` at the radial level `c`. -/
def whSlice (c : ℝ) : Set Ambient := {x | (x.1, x.2.2) ∈ whSpatial ∧ x.2.1 = c}

/-- Stage `2` lies in the tube of normal radius `17/64`. -/
theorem rotStage_two_subset : rotStage 2 ⊆ tubeChart '' (univ ×ˢ closedBall (0 : ℂ) (17 / 64)) := by
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  refine ⟨rotSrc (rotChart s), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
  show ‖(tubeChart (rotSrc s)).2‖ ≤ 17 / 64
  exact norm_tubeChart_le_seventeen_sixtyfourths (u := (rotSrc s).1) (z := s.2) (mem_closedBall_zero_iff.1 hs.2)

/-- Points of the original truncated boundary never reach stage `2`. -/
theorem spanMap_truncEdge_not_mem_rotStage_two {p : ℝ × ℝ} (hp : p ∈ truncEdge 2) : spanMap p ∉ rotStage 2 := by
  have hmem : boxLift 0 0 p ∈ boxLift 0 0 '' truncEdge 2 := ⟨p, hp, rfl⟩
  rw [boxLift_image_truncEdge (by norm_num) le_rfl 0 0] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hsp : spanMap p = tubeChart (u, ((2 : ℝ) : ℂ) * collarNormal u) := by
    have h1 := congrArg Prod.fst hu
    have h2 := congrArg (fun x : Ambient => x.2.2) hu
    exact Prod.ext h1.symm h2.symm
  intro h2
  obtain ⟨y, ⟨-, hy⟩, hyx⟩ := rotStage_two_subset h2
  have hnu := norm_inner_normal (R := 2) (by norm_num) u
  have hyR : ‖y.2‖ ≤ 17 / 64 := mem_closedBall_zero_iff.1 hy
  have hy2 : ‖y.2‖ ≤ 2 := by linarith
  have := tubeChart.injOn (mem_tubeChart_source_of_norm_le le_rfl hy2)
    (mem_tubeChart_source_of_norm_le le_rfl hnu.le) (hyx.trans hsp)
  rw [this, hnu] at hyR
  norm_num at hyR

/-- A point of the truncated disk whose image lies in every stage is in the model limit set. -/
theorem mem_hatchLimitSet_of_forall {p : ℝ × ℝ} (hp : p ∈ truncDisk 2) (h : ∀ n, spanMap p ∈ rotStage n) :
    p ∈ hatchLimitSet := by
  rcases truncDisk_stage_cases (q := 1) hp (h 2) with hE | ⟨hh, z, hz, rfl⟩
  · exact absurd (h 2) (spanMap_truncEdge_not_mem_rotStage_two hE)
  · exact ⟨hh, z, hz, rfl, fun j => h (j + 1)⟩

/-- A placed point of the gap `v` lying in the spatial Whitehead continuum comes from the model limit set. -/
theorem placed_mem_whSpatial_iff {v : List Bool} {θ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ truncDisk 2)
    (h : ((parentLift v.length (heightLift θ p)).1, (parentLift v.length (heightLift θ p)).2.2) ∈ whSpatial) :
    p ∈ hatchLimitSet := by
  refine mem_hatchLimitSet_of_forall hp fun n => ?_
  have hn : spatialParent v.length (spanMap p) ∈ rotStage (v.length + n) := mem_iInter.1 h (v.length + n)
  exact (spatialParent_mem_rotStage_iff v.length n (spanMap_mem_stageT_of_truncDisk hp)).1 hn

/-- **The prototype outer induction with Freedman's (3)/(4) for the Whitehead slices.** The output of
`exists_outer_family` (tagged output, (1), (2)) and in addition:
* (3) every placed disk meets every slice `whSlice c` in at most one point;
* (4) every slice meets at most one placed disk, over all gaps and tags. -/
theorem exists_outer_family_wh (I : List Bool → Type*) [∀ v, Finite (I v)] :
    ∃ (W : List Bool → ℝ) (θ : (v : List Bool) → I v → ℝ × ℝ → ℝ) (ε κ : List Bool → ℝ),
      (∀ v, 0 < ε v ∧ 0 < κ v ∧ ε v + κ v < (1 / 3 : ℝ) ^ (v.length + 1) ∧
        TaggedOutput (I v) v (ε v) (κ v) (W v) (θ v)) ∧
      (∀ v (t : I v), ∀ x ∈ placedDisk v (θ v t),
        x.2.1 ∈ Ioo 0 1 ∧ x ∉ middleThirdBoxes ∧ x ∉ futureUpperBoxes v) ∧
      (∀ v v' : List Bool, v ≠ v' → ∀ (t : I v) (t' : I v'),
        Disjoint (placedDisk v (θ v t)) (placedDisk v' (θ v' t'))) ∧
      (∀ v (t : I v) (c : ℝ), (placedDisk v (θ v t) ∩ whSlice c).Subsingleton) ∧
      (∀ (c : ℝ) (a b : Σ v, I v), (placedDisk a.1 (θ a.1 a.2) ∩ whSlice c).Nonempty →
        (placedDisk b.1 (θ b.1 b.2) ∩ whSlice c).Nonempty → a = b) := by
  obtain ⟨W, θ, ε, κ, hgood, h1, h2, hinj⟩ := exists_outer_family I
  refine ⟨W, θ, ε, κ, hgood, h1, h2, ?_, ?_⟩
  · rintro v t c x ⟨hx, hxs⟩ x' ⟨hx', hxs'⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨p', hp', rfl⟩, rfl⟩ := hx'
    have hl := placed_mem_whSpatial_iff hp hxs.1
    have hl' := placed_mem_whSpatial_iff hp' hxs'.1
    have hc : θ v t p = θ v t p' := hxs.2.trans hxs'.2.symm
    have hpair := @hinj (⟨v, t⟩, p) hl (⟨v, t⟩, p') hl' hc
    have hpp : p = p' := congrArg Prod.snd hpair
    subst hpp
    rfl
  · rintro c ⟨v, t⟩ ⟨v', t'⟩ ⟨x, hx, hxs⟩ ⟨x', hx', hxs'⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨p', hp', rfl⟩, rfl⟩ := hx'
    have hl := placed_mem_whSpatial_iff hp hxs.1
    have hl' := placed_mem_whSpatial_iff hp' hxs'.1
    have hc : θ v t p = θ v' t' p' := hxs.2.trans hxs'.2.symm
    have hpair := @hinj (⟨v, t⟩, p) hl (⟨v', t'⟩, p') hl' hc
    exact congrArg Prod.fst hpair

end WhSlices

end Poincare4D.BingShrinking.Whitehead
