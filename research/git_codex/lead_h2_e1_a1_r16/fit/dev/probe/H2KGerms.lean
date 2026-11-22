import H2KRidges

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def endRead (b : ℝ) (s : Bool) : W U → W U :=
  if s then topPreimage b else bottomPreimage b

def endReadBand (b : ℝ) (s : Bool) : Set (W U) :=
  if s then topReadBand b else bottomReadBand b

def ridgeDepth (O : AnchoredOutput seed) (i : ℕ) (s : Bool) : W U → ℝ :=
  endDepth O i (if s then .top else .bottom)

theorem ridgeDepth_smooth (O : AnchoredOutput seed) (i : ℕ) (s : Bool) :
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (ridgeDepth O i s) := by
  cases s
  · exact level_smooth.sub contMDiff_const
  · exact contMDiff_const.sub level_smooth

theorem topPreimage_continuousOn_cap (b : ℝ) : ContinuousOn (topPreimage (U := U) b) (backedByCap U) := by
  have hc : Continuous (fun x : W U => projIcc 0 1 zero_le_one (2*level U x-1+b)) :=
    continuous_projIcc.comp (((continuous_const.mul (continuous_level U)).sub continuous_const).add continuous_const)
  rw [continuousOn_iff_continuous_domRestrict]
  let f : backedByCap U → W U := fun x =>
    ⟨(x.val.val.1,projIcc 0 1 zero_le_one (2*level U x.val-1+b)),Or.inr x.property⟩
  have hf : Continuous f := Continuous.subtype_mk
    (((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val).prodMk
      (hc.comp continuous_subtype_val)) _
  exact hf.congr fun x => by
    symm
    change topPreimage b x.val = f x
    have hx : x.val.val.1 ∈ U := x.property
    rw [topPreimage,dite_eq_left hx]

/-- Away from the other two cuts the complete carrier germ uses only one
signed cut and the inward depth of the chosen physical end. -/
def cutZone (O : AnchoredOutput seed) (i : ℕ) : CutRole → Set (W U)
  | .first => (tail (canonicalWindows O) ((canonicalWindows O).middle i))ᶜ
  | .middle => interior (tail (canonicalWindows O) ((canonicalWindows O).first i)) \ tail (canonicalWindows O) ((canonicalWindows O).finish i)
  | .finish => interior (tail (canonicalWindows O) ((canonicalWindows O).middle i))

theorem cutZone_open (O : AnchoredOutput seed) (i : ℕ) (j : CutRole) :
    IsOpen (cutZone O i j) := by
  cases j
  · exact (O.ends.raw.closed _).isOpen_compl
  · exact isOpen_interior.sdiff (O.ends.raw.closed _)
  · exact isOpen_interior

def germRegion (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) : Set (W U) :=
  ridgeRegion O i j.1 ∩ (endRead (squeezeScale O i) j.1) ⁻¹' cutZone O i j.2

theorem germRegion_open (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) :
    IsOpen (germRegion O i j) := by
  rcases j with ⟨s,k⟩
  cases s
  · exact (ridgeRegion_open O i false).inter ((cutZone_open O i k).preimage (bottomPreimage_continuous _))
  · exact ((topPreimage_continuousOn_cap (U := U) (squeezeScale O i)).mono inter_subset_left).isOpen_inter_preimage
      (ridgeRegion_open O i true) (cutZone_open O i k)

theorem germRegion_clear (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) :
    germRegion O i j ⊆ freeBand O i ∩ range (boundaryCollar U).map :=
  inter_subset_left.trans (ridgeRegion_clear O i j.1)

private theorem frontier_in_zone (O : AnchoredOutput seed) (i : ℕ) (k : CutRole) {x : W U}
    (hx : x ∈ frontier (tail (canonicalWindows O) (cutIndex O i k))) :
    x ∈ cutZone O i k := by
  have hfm := ((canonical_selection O).1.2.2.1 i).1
  have hmf := ((canonical_selection O).1.2.2.1 i).2.1
  have hcl := (O.ends.raw.closed _).frontier_subset hx
  cases k
  · exact fun h => hx.2 (e1a_nested_interior O hfm h)
  · exact ⟨e1a_nested_interior O hfm hcl,fun h => hx.2 (e1a_nested_interior O hmf h)⟩
  · exact e1a_nested_interior O hmf hcl

theorem ridge_in_germRegion (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) :
    ridgeAt O i j ⊆ germRegion O i j := by
  intro x hx
  refine ⟨ridgeAt_inside O i j hx,?_⟩
  rcases j with ⟨s,k⟩
  cases s
  · obtain ⟨p,hp,rfl⟩ := hx
    change bottomPreimage (squeezeScale O i)
      (bottomSlice U (squeezeScale_pos O i) ((squeezeScale_le O i).trans (by norm_num)) p) ∈ cutZone O i k
    rw [bottomSlice_read]
    exact frontier_in_zone O i k hp
  · obtain ⟨p,hp,rfl⟩ := hx
    change topPreimage (squeezeScale O i)
      (topSlice U (squeezeScale_pos O i) ((squeezeScale_le O i).trans (by norm_num)) p) ∈ cutZone O i k
    rw [topSlice_read]
    exact frontier_in_zone O i k hp

theorem smoothImage_germ_read (O : AnchoredOutput seed) (i : ℕ) {j : Bool × CutRole}
    {S : Set (W U)} (hS : S ⊆ whole O i) {x : W U} (hx : x ∈ germRegion O i j) :
    x ∈ smoothImage O i hS ↔ 0 ≤ ridgeDepth O i j.1 x ∧
      endRead (squeezeScale O i) j.1 x ∈ S := by
  rcases j with ⟨s,k⟩
  have hr : x ∈ ridgeRegion O i s := hx.1
  cases s
  · have hhi : level U x < 3*squeezeScale O i/4 := hr.2
    constructor
    · intro h
      have hlo := (smoothImage_bounds O i hS h).1
      exact ⟨sub_nonneg.2 hlo,(smoothImage_bottom_read O i hS ⟨hlo,hhi.le⟩).1 h⟩
    · rintro ⟨hg,h⟩
      exact (smoothImage_bottom_read O i hS ⟨sub_nonneg.1 hg,hhi.le⟩).2 h
  · have hcap : x ∈ backedByCap U := hr.1
    have hlo : 1-3*squeezeScale O i/4 < level U x := hr.2.1
    constructor
    · intro h
      have hhi := (smoothImage_bounds O i hS h).2
      exact ⟨sub_nonneg.2 hhi,(smoothImage_top_read O i hS ⟨hcap,hlo.le,hhi⟩).1 h⟩
    · rintro ⟨hg,h⟩
      exact (smoothImage_top_read O i hS ⟨hcap,hlo.le,sub_nonneg.1 hg⟩).2 h

end Poincare4D.H2K
