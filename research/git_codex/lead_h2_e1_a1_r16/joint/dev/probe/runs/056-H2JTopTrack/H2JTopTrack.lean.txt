import H2JTopDepth
import H2JSqueeze

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem topPreimage_continuousOn (b : ℝ) : ContinuousOn (topPreimage (U := U) b) (backedByCap U) := by
  have h : ContinuousOn (fun x : W U => (x.val.1,projIcc 0 1 zero_le_one (2*level U x-1+b))) (backedByCap U) :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_projIcc.comp (((continuous_const.mul (continuous_level U)).sub continuous_const).add continuous_const))).continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at h ⊢
  have hc : Continuous (fun x : backedByCap U =>
      (⟨(x.val.val.1,projIcc 0 1 zero_le_one (2*level U x.val-1+b)),Or.inr x.property⟩ : W U)) :=
    h.subtype_mk (fun x => Or.inr x.property)
  apply hc.congr
  intro x
  have hU : x.val.val.1 ∈ U := x.property
  simp [topPreimage,hU]

/-- Exact top inverse on the cap-backed affine range of the fitted push. -/
theorem top_image_read {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
    (D : FittedPatches w i) {S : Set (W U)} (hS : S ⊆ w.whole i) {y : W U}
    (hy : y ∈ topReadBand (U := U) D.b) :
    y ∈ range (fun x : S => D.track (1,⟨x.val,hS x.property⟩)) ↔ topPreimage D.b y ∈ S := by
  have hU : y.val.1 ∈ U := hy.1
  have hlow : 1-3*D.b/4 ≤ level U y := hy.2.1
  have hhi : level U y ≤ 1-D.b/2 := hy.2.2
  have hb' : 1-D.b < level U y := by linarith [D.b_pos]
  have hval : 2*level U y-1+D.b ∈ Icc (0:ℝ) 1 := ⟨by linarith [D.b_le],by linarith⟩
  have hinv : level U (topPreimage D.b y) = 2*level U y-1+D.b := by
    unfold topPreimage
    rw [dite_eq_left hU]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hval)
  have hbase : (topPreimage D.b y).val.1 = y.val.1 := by simp [topPreimage,hU]
  have htrack (z : w.whole i) : level U (D.track (1,z)) = squeeze D.b (1-D.b) (level U z.val) := by
    change (1-1)*level U z.val+(1:ℝ)*squeeze D.b (1-D.b) (level U z.val) = _
    ring
  constructor
  · rintro ⟨x,hx⟩
    let z : w.whole i := ⟨x.val,hS x.property⟩
    have hle : level U y = squeeze D.b (1-D.b) (level U x.val) :=
      (congrArg (level U) hx).symm.trans (htrack z)
    have he : level U x.val = 2*level U y-1+D.b := by
      have h := squeezeInverse_leftInverse D.b_le (level U x.val)
      rw [← hle] at h
      exact h.symm.trans (show squeezeInverse D.b (level U y) = 2*level U y-1+D.b by
        have hlo : ¬ level U y ≤ D.b := by linarith [D.b_le]
        simp [squeezeInverse,hlo,not_le_of_gt hb'])
    have hb₀ := congrArg (fun q : W U => q.val.1) hx
    have hb : x.val.val.1 = y.val.1 := hb₀
    have hr : topPreimage D.b y = x.val := by
      apply Subtype.ext
      apply Prod.ext
      · exact hbase.trans hb.symm
      apply Subtype.ext
      change level U (topPreimage D.b y) = level U x.val
      rw [hinv,he]
    rw [hr]
    exact x.property
  · intro h
    refine ⟨⟨topPreimage D.b y,h⟩,?_⟩
    let x : w.whole i := ⟨topPreimage D.b y,hS h⟩
    change D.track (1,x) = y
    apply Subtype.ext
    apply Prod.ext
    · exact hbase
    apply Subtype.ext
    change level U (D.track (1,x)) = level U y
    rw [htrack,squeeze_top_branch D.b_le (by change 1-D.b ≤ level U (topPreimage D.b y); rw [hinv]; linarith)]
    change (level U (topPreimage D.b y)+1-D.b)/2 = level U y
    rw [hinv]
    ring

end Poincare4D.H2J
