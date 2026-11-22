import H2KJointLayout

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem zero_middle_bevel (O : AnchoredOutput seed) {r : ℝ} (hr : 0 < r) :
    profileFor O 0 (false,.middle) hr = swapProfile (bevelProfile hr) := by
  have hzero := first_zero_of_e1R2 (canonical_selection O)
  have hs : lowerSide (canonicalWindows O) 0 = .bottom := by rw [lowerSide,hzero]; decide
  have h : sameMark O 0 (false,.middle) = false := by simp [sameMark,endSide,hs]
  simp [profileFor,h]

private theorem zero_origin_off_image (O : AnchoredOutput seed) {r : ℝ} (hr : 0 < r)
    {S : Set (ℝ × ℝ)} (h : ∀ p ∈ S, 0 ≤ p.2) :
    (0,0) ∉ (fun p => (profileFor O 0 (false,.middle) hr).change (1,p)) '' S := by
  rintro ⟨p,hp,he⟩
  rw [zero_middle_bevel O hr] at he
  change ((pairedBevel r (1,(p.2,p.1))).2,(pairedBevel r (1,(p.2,p.1))).1) = (0,0) at he
  have hf : p.1 = 0 := congrArg Prod.fst he
  have hg := congrArg Prod.snd he
  have hm := (pairedBevel_fiber_strict hr 1 0).monotone (h p hp)
  rw [hf] at hg
  change (pairedBevel r (1,(p.2,0))).1 = 0 at hg
  rw [hg] at hm
  have hz : (pairedBevel r (1,(0,0))).1 = r := by
    change 0+(1:ℝ)*bevelRise r 0*rimGate r 0 = r
    rw [rimGate_plateau hr (by simpa using (show 0 ≤ 4*r by positivity))]
    simp [bevelRise,max_eq_right hr.le]
  rw [hz] at hm
  exact hr.not_ge hm

/-- At zero a real vertex of the shared ridge belonged to both squeezed
raw chambers. The common bevel removes it from both final carriers. -/
theorem indexZero_bevel_changes_both (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ∃ x ∈ ridgeAt O 0 (false,.middle),
      x ∈ rawY O 0 ∩ rawQ O 0 ∧
      x ∉ ((jointLayout O B X).Yplus 0).carrier ∪ ((jointLayout O B X).Qplus 0).carrier := by
  let j : Bool × CutRole := (false,.middle)
  have hn : 0 < cutIndex O 0 j.2 := Nat.zero_lt_of_lt ((canonical_selection O).1.2.2.1 0).1
  let A := chosenBox O 0 j hn
  obtain ⟨x,hx⟩ := ridgeAt_nonempty O 0 j hn
  have hxR := A.localBox.K_in hx
  have hxC := A.source_within hxR
  have hc := (chosenClearance_spec O 0 j).2.2
  have hf : (A.depths.cut x,ridgeDepth O 0 j.1 x) = (0,0) := (A.depths.zero_iff x hxC).2 hx
  have hYQ := rawYQZ_read A.depths hc hxC
  have hy : x ∈ rawY O 0 := hYQ.1.2 (by rw [hf]; exact ⟨le_rfl,le_rfl⟩)
  have hq : x ∈ rawQ O 0 := hYQ.2.1.2 (by rw [hf]; exact ⟨le_rfl,le_rfl⟩)
  have hfree := (germRegion_clear O 0 j (hc hxC)).1
  have hnoslab : x ∉ (Yslabs O 0).carrier ∪ (Qslabs O 0).carrier :=
    fun h => disjoint_left.1 (freeBand_off_slabs O 0) hfree h
  have hM := A.motion_images hc hxR
  refine ⟨x,hx,⟨hy,hq⟩,?_⟩
  intro h
  change x ∈ yCarrier O 0 ∪ qCarrier O 0 at h
  rcases h with (h | h) | (h | h)
  · have h' : x ∈ (rawPatch O 0 j).finish '' rawY O 0 :=
      ((rawMotionAt_image O 0 j (rawY O 0)) ▸ (show x ∈ _ ∩ chosenClearance O 0 j from ⟨h,hxC⟩)).1
    rw [rawPatch_of_positive O 0 j hn] at h'
    have hz := hM.1.1 h'
    change (A.depths.cut x,ridgeDepth O 0 j.1 x) ∈ _ at hz
    rw [hf] at hz
    exact zero_origin_off_image O A.radius_pos (fun _ h => h.1) hz
  · exact hnoslab (Or.inl h)
  · have h' : x ∈ (rawPatch O 0 j).finish '' rawQ O 0 :=
      ((rawMotionAt_image O 0 j (rawQ O 0)) ▸ (show x ∈ _ ∩ chosenClearance O 0 j from ⟨h,hxC⟩)).1
    rw [rawPatch_of_positive O 0 j hn] at h'
    have hz := hM.2.1.1 h'
    change (A.depths.cut x,ridgeDepth O 0 j.1 x) ∈ _ at hz
    rw [hf] at hz
    exact zero_origin_off_image O A.radius_pos (fun _ h => h.1) hz
  · exact hnoslab (Or.inr h)

end Poincare4D.H2K
