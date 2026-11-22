import H2KActualBoxes
import H2KProfileChoice
import H2KRidgeSupports
import H2KCompose
import H2KCutModels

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

def chosenClearance (O : AnchoredOutput seed) (i : ℕ) : Bool × CutRole → Set (W U) :=
  Classical.choose (rawRidge_clearances O i)

theorem chosenClearance_spec (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) :
    IsCompact (chosenClearance O i j) ∧ ridgeAt O i j ⊆ interior (chosenClearance O i j) ∧
      chosenClearance O i j ⊆ germRegion O i j :=
  (Classical.choose_spec (rawRidge_clearances O i)).1 j

theorem chosenClearance_pairwise (O : AnchoredOutput seed) (i : ℕ) :
    Pairwise (fun j k => Disjoint (chosenClearance O i j) (chosenClearance O i k)) :=
  (Classical.choose_spec (rawRidge_clearances O i)).2

def chosenBox (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    (hn : 0 < cutIndex O i j.2) : ActualRidgeBox O i j (chosenClearance O i j) :=
  let h := chosenClearance_spec O i j
  Classical.choice (actualRidgeBox_nonempty O i j hn h.1 h.2.2 h.2.1)

namespace ActualRidgeBox

variable {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C : Set (W U)}
    (B : ActualRidgeBox O i j C)

def radius : ℝ := B.scale/16

theorem radius_pos : 0 < B.radius := by
  unfold radius
  positivity [B.scale_pos]

theorem radius_small : 8*B.radius < B.scale := by
  unfold radius
  linarith [B.scale_pos]

theorem source_within : B.localBox.region ⊆ C :=
  (show B.localBox.region ⊆ interior B.boxContainer from by rw [B.localBox.region_eq]; exact inter_subset_left).trans
    (interior_subset.trans (B.within.trans interior_subset))

def chartMotion : ChartMotion B.localBox.prodChart :=
  profileLift B.localBox (ridgeAt_compact O i j) B.radius_small (profileFor O i j B.radius_pos)

def motion (hC : C ⊆ germRegion O i j) : RawMotion O i :=
  rawMotionOfChart B.chartMotion (B.source_within.trans (hC.trans (germRegion_clear O i j)))

theorem motion_off (hC : C ⊆ germRegion O i j) (t : unitInterval) {x : W U} (hx : x ∉ C) :
    (B.motion hC).move (t,x) = x :=
  B.chartMotion.paste_off_support t (fun h => hx (B.source_within (B.chartMotion.cylinderSupport_in h)))

theorem motion_images (hC : C ⊆ germRegion O i j) {x : W U} (hx : x ∈ B.localBox.region) :
    let d := fun x => (B.depths.cut x,ridgeDepth O i j.1 x)
    let f := fun p => (profileFor O i j B.radius_pos).change (1,p)
    (x ∈ (B.motion hC).finish '' rawY O i ↔ d x ∈ f '' yCutModel j.2) ∧
    (x ∈ (B.motion hC).finish '' rawQ O i ↔ d x ∈ f '' qCutModel j.2) ∧
    (x ∈ (B.motion hC).finish '' rawZ O i ↔ d x ∈ f '' zCutModel j.2) := by
  let read := fun y (hy : y ∈ B.localBox.region) => rawYQZ_read B.depths hC (B.source_within hy)
  exact ⟨profileLift_image B.localBox _ _ _ (fun y hy => (read y hy).1) 1 hx,
    profileLift_image B.localBox _ _ _ (fun y hy => (read y hy).2.1) 1 hx,
    profileLift_image B.localBox _ _ _ (fun y hy => (read y hy).2.2) 1 hx⟩

end ActualRidgeBox

def rawPatch (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) : RawMotion O i :=
  if hn : 0 < cutIndex O i j.2 then (chosenBox O i j hn).motion (chosenClearance_spec O i j).2.2
  else RawMotion.identity O i

theorem rawPatch_of_positive (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    (hn : 0 < cutIndex O i j.2) :
    rawPatch O i j = (chosenBox O i j hn).motion (chosenClearance_spec O i j).2.2 := by
  simp [rawPatch,hn]

theorem rawPatch_off (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole)
    (t : unitInterval) {x : W U} (hx : x ∉ chosenClearance O i j) :
    (rawPatch O i j).move (t,x) = x := by
  unfold rawPatch
  split
  · exact (chosenBox O i j ‹_›).motion_off (chosenClearance_spec O i j).2.2 t hx
  · rfl

/-- One common closed raw motion per index, using the selected fit. -/
def rawMotionAt (O : AnchoredOutput seed) (i : ℕ) : RawMotion O i :=
  RawMotion.compose (ridgeLabels.map (rawPatch O i))

theorem rawMotionAt_image (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) (S : Set (W U)) :
    ((rawMotionAt O i).finish '' S) ∩ chosenClearance O i j =
      ((rawPatch O i j).finish '' S) ∩ chosenClearance O i j := by
  obtain ⟨l,r,h⟩ := List.append_of_mem (ridgeLabels_complete j)
  have hnd : (l ++ j :: r).Nodup := h ▸ ridgeLabels_nodup
  rw [rawMotionAt,h,List.map_append,List.map_cons]
  apply RawMotion.compose_keeps_patch_image
  · exact fun t _ hx => rawPatch_off O i j t hx
  · intro N hN t x hx
    rw [← List.map_append] at hN
    obtain ⟨k,hk,rfl⟩ := List.mem_map.1 hN
    have hne : j ≠ k := by
      rintro rfl
      rcases List.mem_append.1 hk with hm | hm
      · exact (List.disjoint_of_nodup_append hnd) hm List.mem_cons_self
      · exact (List.nodup_cons.1 (List.nodup_append'.1 hnd).2.1).1 hm
    exact rawPatch_off O i k t (fun h => disjoint_left.1 (chosenClearance_pairwise O i hne) hx h)

def yCarrier (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  (rawMotionAt O i).finish '' rawY O i ∪ (Yslabs O i).carrier

def qCarrier (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  (rawMotionAt O i).finish '' rawQ O i ∪ (Qslabs O i).carrier

def zCarrier (O : AnchoredOutput seed) (i : ℕ) : Set (W U) :=
  (rawMotionAt O i).finish '' rawZ O i ∪ ((Yslabs O i).carrier ∪ (Qslabs O i).carrier)

end Poincare4D.H2K
