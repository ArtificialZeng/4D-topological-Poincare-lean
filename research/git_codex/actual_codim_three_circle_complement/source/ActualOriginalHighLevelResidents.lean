import OriginalCompactEndControl
import OrderedCutResident

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalLevelResidents
open ProperCobordism OriginalCountableMorseDecomposition
  ActualImprovedCompactEndComponents ActualOrderedSlabCut CountableMorseSupplier
  ActualRegularMiddleLevelBoundary

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The SAME actual W has points above every threshold for ANY function with
compact sublevels. Original cap noncompactness is supplied internally from R;
no chosen high point or unboundedness certificate is an input. -/
theorem original_function_unbounded_above (R : OriginalRealization U)
    {g : CappedCylinder (U:Set P)→ℝ}
    (hsub : ∀a : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (a : ℝ) : ∃x : CappedCylinder (U:Set P),a<g x := by
  classical
  by_contra h
  have hle : ∀x : CappedCylinder (U:Set P),g x≤a :=
    fun x=>not_lt.mp (fun hx=>h ⟨x,hx⟩)
  have he : {x : CappedCylinder (U:Set P) | g x≤a}=univ :=
    eq_univ_iff_forall.mpr hle
  apply original_noncompact_univ R
  simpa only [he] using hsub a

/-- A real original low point and compact sublevels now supply a resident of
EVERY higher literal full level. The actual W path and actual high point are
internally produced; the target is not merely a chart image. -/
theorem original_full_level_nonempty_of_le (R : OriginalRealization U)
    {g : CappedCylinder (U:Set P)→ℝ} (hg : Continuous g)
    (hsub : ∀a : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤a})
    (p : CappedCylinder (U:Set P)) {t : ℝ} (hpt : g p≤t) :
    Nonempty (FullLevel U g t) := by
  by_cases he : g p=t
  · exact ⟨⟨p,he⟩⟩
  · obtain ⟨q,hq⟩ := original_function_unbounded_above R hsub t
    letI : SimplyConnectedSpace (CappedCylinder (U:Set P)) := R.simply_connected
    exact full_level_nonempty_of_joined_brackets hg (lt_of_le_of_ne hpt he) hq
      (PathConnectedSpace.joined p q)

/-- A concrete physical basepoint of the ORIGINAL W: the original cap chart's
Euclidean origin. No critical-point resident is chosen or postulated. -/
def originalTopSeed (R : OriginalRealization U) : U :=
  (Classical.choice R.cap_euclidean).symm 0

/-- For the SAME original R all sufficiently high original full levels are
inhabited, at the explicit unchanged physical seed height. -/
theorem original_high_full_levels_nonempty (R : OriginalRealization U) {t : ℝ}
    (ht : R.top_function (originalTopSeed R)≤t) :
    Nonempty (FullLevel U R.function t) := by
  apply original_full_level_nonempty_of_le R R.data.smooth.continuous R.data.sublevels
    (top (U:Set P) (originalTopSeed R))
  simpa only [R.top_baseline] using ht

/-- This supplies actual sorted-cut residents even if one or both critical
index groups are empty. The already returned R' shares the ORIGINAL physical
top function, so its own actual full level is inhabited above the original
seed height. No low/high critical residents, path, level-PC/SC or new atlas is
an input. This statement does not assert connectedness of that full level. -/
theorem sorted_full_level_nonempty_of_original_top_seed
    (R R' : OriginalRealization U) (htop : R'.top_function=R.top_function)
    {a t : ℝ} (hseed : R.top_function (originalTopSeed R)<a) (hat : a<t) :
    Nonempty (FullLevel U R'.function t) := by
  apply original_full_level_nonempty_of_le R R'.data.smooth.continuous R'.data.sublevels
    (top (U:Set P) (originalTopSeed R))
  rw [R'.top_baseline,htop]
  exact (hseed.trans hat).le

end Poincare4D.ActualOriginalLevelResidents
