import H2KSmoothSqueeze
import H2KFootprints

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def smoothSqueezeAt (b : ℝ) (t : unitInterval) (r : ℝ) : ℝ :=
  (1-(t:ℝ))*r + (t:ℝ)*smoothSqueeze b r

theorem smoothSqueezeAt_strict {b : ℝ} (hb : 0 < b) (t : unitInterval) :
    StrictMono (smoothSqueezeAt b t) := by
  intro x y hxy
  have hf := smoothSqueeze_strict hb hxy
  rcases eq_or_lt_of_le t.property.1 with h | h
  · simp [smoothSqueezeAt,← h,hxy]
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 t.property.2))
      (mul_lt_mul_of_pos_left hf h)

theorem smoothSqueezeAt_continuous (b : ℝ) :
    Continuous (fun z : unitInterval × ℝ => smoothSqueezeAt b z.1 z.2) := by
  have ht : Continuous (fun z : unitInterval × ℝ => (z.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hs := (smoothSqueeze_smooth b).continuous.comp
    (continuous_snd : Continuous (Prod.snd : unitInterval × ℝ → ℝ))
  exact ((continuous_const.sub ht).mul continuous_snd).add (ht.mul hs)

theorem squeezed_level_bounds {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    smoothSqueeze b r ∈ Icc (b/2) (1-b/2) := by
  have h := smoothSqueeze_strict hb
  have h0 := h.monotone hr.1
  have h1 := h.monotone hr.2
  rw [(smoothSqueeze_endpoints hb hb').1] at h0
  rw [(smoothSqueeze_endpoints hb hb').2] at h1
  exact ⟨h0,h1⟩

variable (O : AnchoredOutput seed) (i : ℕ)

abbrev whole : Set (W U) := (canonicalWindows O).whole i

/-- The new smooth numerical squeezing on the actual literal whole shell. -/
def smoothTrack : C(unitInterval × whole O i,W U) where
  toFun z :=
    let b := squeezeScale O i
    let r := level U z.2.val
    have hr : r ∈ Icc (0:ℝ) 1 := z.2.val.val.2.property
    have hb := squeezeScale_pos O i
    have hs := squeezed_level_bounds hb (squeezeScale_le O i) hr
    have hl : 0 ≤ smoothSqueeze b r := (by linarith : 0 ≤ b/2).trans hs.1
    have hu : smoothSqueeze b r < 1 := hs.2.trans_lt (by linarith)
    have ht := z.1.property
    have hf0 : 0 ≤ smoothSqueezeAt b z.1 r :=
      add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hr.1) (mul_nonneg ht.1 hl)
    have hf1 : smoothSqueezeAt b z.1 r ≤ max r (smoothSqueeze b r) := by
      unfold smoothSqueezeAt
      have h := add_le_add (mul_le_mul_of_nonneg_left (le_max_left r (smoothSqueeze b r)) (sub_nonneg.2 ht.2))
        (mul_le_mul_of_nonneg_left (le_max_right r (smoothSqueeze b r)) ht.1)
      linarith
    ⟨(z.2.val.val.1,⟨smoothSqueezeAt b z.1 r,hf0,hf1.trans (max_le hr.2 hu.le)⟩),by
      rcases z.2.val.property with hr' | hU
      · exact Or.inl (hf1.trans_lt (max_lt hr' hu))
      · exact Or.inr hU⟩
  continuous_toFun := by
    have hlevel : Continuous (fun z : unitInterval × whole O i => level U z.2.val) :=
      (continuous_level U).comp (continuous_subtype_val.comp continuous_snd)
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)) _
    · exact continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    · exact (smoothSqueezeAt_continuous (squeezeScale O i)).comp (continuous_fst.prodMk hlevel)

@[simp] theorem smoothTrack_horizontal (z : unitInterval × whole O i) :
    (smoothTrack O i z).val.1 = z.2.val.val.1 := rfl

theorem smoothTrack_level (z : unitInterval × whole O i) :
    level U (smoothTrack O i z) = smoothSqueezeAt (squeezeScale O i) z.1 (level U z.2.val) := rfl

theorem smoothTrack_start (x : whole O i) : smoothTrack O i (0,x) = x.val := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change smoothSqueezeAt (squeezeScale O i) 0 (level U x.val) = level U x.val
  simp [smoothSqueezeAt]

theorem smoothTrack_embedding (t : unitInterval) :
    IsClosedEmbedding (fun x : whole O i => smoothTrack O i (t,x)) := by
  let : CompactSpace (whole O i) := isCompact_iff_compactSpace.mp (tail_shell_compact O _ _)
  apply ((smoothTrack O i).continuous.comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
  intro x y hxy
  have h1 := congrArg (fun z : W U => z.val.1) hxy
  have h2 := congrArg (level U) hxy
  change level U (smoothTrack O i (t,x)) = level U (smoothTrack O i (t,y)) at h2
  rw [smoothTrack_level,smoothTrack_level] at h2
  exact Subtype.ext (Subtype.ext (Prod.ext h1 (Subtype.ext ((smoothSqueezeAt_strict (squeezeScale_pos O i) t).injective h2))))

theorem smoothTrack_fixed (t : unitInterval) (x : whole O i) (hx : x.val ∉ range (boundaryCollar U).map) :
    smoothTrack O i (t,x) = x.val := by
  rw [range_boundaryCollar,range_bottomStrip,range_topStrip] at hx
  have hb := squeezeScale_le O i
  have hl : 1/4 < level U x.val := lt_of_not_ge fun h => hx (Or.inl h)
  have hr : level U x.val ≤ 1-5*squeezeScale O i/4 := by
    by_cases hU : x.val.val.1 ∈ U
    · have h : level U x.val < 3/4 := lt_of_not_ge fun h => hx (Or.inr ⟨hU,h⟩)
      linarith
    · have h := (designedFit O i).upperCut x.val x.property hU
      unfold squeezeScale
      linarith [(designedFit O i).b_pos]
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change smoothSqueezeAt (squeezeScale O i) t (level U x.val) = level U x.val
  unfold smoothSqueezeAt
  rw [smoothSqueeze_middle (squeezeScale_pos O i) (by linarith) hr]
  ring

@[simp] theorem smoothTrack_finish_level (x : whole O i) :
    level U (smoothTrack O i (1,x)) = smoothSqueeze (squeezeScale O i) (level U x.val) := by
  rw [smoothTrack_level]
  simp [smoothSqueezeAt]

theorem smoothTrack_finish_free (x : whole O i) : smoothTrack O i (1,x) ∈ freeBand O i := by
  change level U (smoothTrack O i (1,x)) ∈ Ioo (3*squeezeScale O i/8) (1-3*squeezeScale O i/8)
  rw [smoothTrack_finish_level]
  have hb := squeezeScale_pos O i
  obtain ⟨hl,hh⟩ := squeezed_level_bounds hb (squeezeScale_le O i) (show level U x.val ∈ Icc 0 1 from x.val.val.2.property)
  exact ⟨by linarith,by linarith⟩

def smoothPushFor (L : Layout (canonicalWindows O)) : SlabPushR2 (slabsFor O L) i where
  Y_in := forward_Y_in_whole i ((canonical_selection O).1.2.2.1 i).2.1.le
  Q_in := forward_Q_in_whole i ((canonical_selection O).1.2.2.1 i).1.le
  push := smoothTrack O i
  start := smoothTrack_start O i
  embedding := smoothTrack_embedding O i
  fixed := smoothTrack_fixed O i

end Poincare4D.H2K
