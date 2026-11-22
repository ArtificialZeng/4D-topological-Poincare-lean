import H2KTrack
import H2JTopTrack
import H2JBottomTrack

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

variable (O : AnchoredOutput seed) (i : ℕ)

def smoothImage {S : Set (W U)} (hS : S ⊆ whole O i) : Set (W U) :=
  range (fun x : S => smoothTrack O i (1,⟨x.val,hS x.property⟩))

theorem smoothImage_mono {S T : Set (W U)} {hS : S ⊆ whole O i} {hT : T ⊆ whole O i}
    (hST : S ⊆ T) : smoothImage O i hS ⊆ smoothImage O i hT := by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,hST x.property⟩,rfl⟩

theorem smoothImage_free {S : Set (W U)} (hS : S ⊆ whole O i) :
    smoothImage O i hS ⊆ freeBand O i := by
  rintro _ ⟨x,rfl⟩
  exact smoothTrack_finish_free O i ⟨x.val,hS x.property⟩

theorem smoothImage_read {S : Set (W U)} (hS : S ⊆ whole O i) {x z : W U}
    (hbase : x.val.1 = z.val.1)
    (hlev : level U x = smoothSqueeze (squeezeScale O i) (level U z)) :
    x ∈ smoothImage O i hS ↔ z ∈ S := by
  constructor
  · rintro ⟨y,hy⟩
    have h₁ := congrArg (fun x : W U => x.val.1) hy
    have h₂ := congrArg (level U) hy
    change level U (smoothTrack O i (1,⟨y.val,hS y.property⟩)) = level U x at h₂
    rw [smoothTrack_finish_level,hlev] at h₂
    have he := (smoothSqueeze_strict (squeezeScale_pos O i)).injective h₂
    have h : y.val = z := Subtype.ext (Prod.ext (h₁.trans hbase) (Subtype.ext he))
    exact h ▸ y.property
  · intro hx
    refine ⟨⟨z,hx⟩,Subtype.ext (Prod.ext hbase.symm (Subtype.ext ?_))⟩
    change level U (smoothTrack O i (1,⟨z,hS hx⟩)) = level U x
    rw [smoothTrack_finish_level,hlev]

theorem smoothImage_bottom_read {S : Set (W U)} (hS : S ⊆ whole O i) {x : W U}
    (hx : x ∈ bottomReadBand (squeezeScale O i)) :
    x ∈ smoothImage O i hS ↔ bottomPreimage (squeezeScale O i) x ∈ S := by
  let b := squeezeScale O i
  have hb := squeezeScale_pos O i
  have hb' := squeezeScale_le O i
  have h₁ : b/2 ≤ level U x := hx.1
  have h₂ : level U x ≤ 3*b/4 := hx.2
  have he : level U (bottomPreimage b x) = 2*level U x-b := by
    change max 0 (min (1/2) (2*level U x-b)) = _
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
  apply smoothImage_read O i hS (x := x) (z := bottomPreimage b x) rfl
  change level U x = smoothSqueeze b (level U (bottomPreimage b x))
  rw [he,smoothSqueeze_bottom hb hb' (by linarith)]
  ring

theorem smoothImage_top_read {S : Set (W U)} (hS : S ⊆ whole O i) {x : W U}
    (hx : x ∈ topReadBand (squeezeScale O i)) :
    x ∈ smoothImage O i hS ↔ topPreimage (squeezeScale O i) x ∈ S := by
  let b := squeezeScale O i
  have hb := squeezeScale_pos O i
  have hb' := squeezeScale_le O i
  have h₁ : 1-3*b/4 ≤ level U x := hx.2.1
  have h₂ : level U x ≤ 1-b/2 := hx.2.2
  have hcap : x.val.1 ∈ U := hx.1
  have hval : 2*level U x-1+b ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have he : level U (topPreimage b x) = 2*level U x-1+b := by
    unfold topPreimage
    rw [dite_eq_left hcap]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hval)
  have hbase : x.val.1 = (topPreimage b x).val.1 := by simp [topPreimage,hcap]
  apply smoothImage_read O i hS hbase
  change level U x = smoothSqueeze b (level U (topPreimage b x))
  rw [he,smoothSqueeze_top hb hb' (by linarith)]
  ring

/-- Data carried by the exact imposed pair of depths on the actual push. -/
theorem smoothImage_bounds {S : Set (W U)} (hS : S ⊆ whole O i) {x : W U}
    (hx : x ∈ smoothImage O i hS) :
    level U x ∈ Icc (squeezeScale O i/2) (1-squeezeScale O i/2) := by
  obtain ⟨y,rfl⟩ := hx
  rw [smoothTrack_finish_level]
  exact squeezed_level_bounds (squeezeScale_pos O i) (squeezeScale_le O i) y.val.val.2.property

end Poincare4D.H2K
