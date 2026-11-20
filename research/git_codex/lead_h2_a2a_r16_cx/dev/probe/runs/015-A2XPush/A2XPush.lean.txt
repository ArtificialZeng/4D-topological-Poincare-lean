import A2XCollar
import H2FSanityR2

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}

/-- Choose an upper cutoff beyond every point of a given compact set over
the complement of the open cap. -/
theorem exists_upperCut {C : Set (W U)} (hC : IsCompact C) :
    ∃ c : ℝ, 3/4 ≤ c ∧ c < 1 ∧
      ∀ x ∈ C, x.val.1 ∉ U → level U x ≤ c := by
  let B := C ∩ (fun x : W U => x.val.1) ⁻¹' (U : Set P)ᶜ
  have hcB : IsCompact B :=
    hC.inter_right (U.isOpen.isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val))
  by_cases hnB : B.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hcB.exists_isMaxOn hnB (continuous_level U).continuousOn
    have hlt : level U z < 1 := z.property.resolve_right hz.2
    exact ⟨max (3/4) (level U z), le_max_left _ _, max_lt (by norm_num) hlt,
      fun x hx hU => (hmax ⟨hx,hU⟩).trans (le_max_right _ _)⟩
  · exact ⟨3/4, le_rfl, by norm_num, fun x hx hU =>
      False.elim (hnB ⟨x,hx,hU⟩)⟩

/-- Move the ends inward while fixing every level in the middle. The
lower cutoff is adjustable within the accepted bottom collar. -/
def squeeze (b c r : ℝ) : ℝ :=
  let s := max r ((r + b) / 2)
  min s ((s + c) / 2)

theorem squeeze_strict (b c : ℝ) : StrictMono (squeeze b c) := by
  have h (a : ℝ) : StrictMono (fun s : ℝ => (s + a) / 2) := by
    intro x y hxy
    dsimp
    linarith
  have hlo : StrictMono (fun s : ℝ => max s ((s + b) / 2)) := by
    intro x y hxy
    exact max_lt (hxy.trans_le (le_max_left _ _)) ((h b hxy).trans_le (le_max_right _ _))
  have hhi : StrictMono (fun s : ℝ => min s ((s + c) / 2)) := by
    intro x y hxy
    exact lt_min ((min_le_left _ _).trans_lt hxy) ((min_le_right _ _).trans_lt (h c hxy))
  exact hhi.comp hlo

theorem squeeze_eq_self {b c r : ℝ} (hb : b ≤ r) (hc : r ≤ c) :
    squeeze b c r = r := by
  unfold squeeze
  rw [max_eq_left (show (r + b) / 2 ≤ r by linarith),
    min_eq_left (show r ≤ (r + c) / 2 by linarith)]

theorem squeeze_zero {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) :
    squeeze b c 0 = b/2 := by
  unfold squeeze
  rw [zero_add, max_eq_right (by linarith : 0 ≤ b/2),
    min_eq_left (by linarith : b/2 ≤ (b/2+c)/2)]

theorem squeeze_one {b c : ℝ} (hb : b ≤ 1) (hc : c ≤ 1) :
    squeeze b c 1 = (1+c)/2 := by
  unfold squeeze
  rw [max_eq_left (by linarith : (1+b)/2 ≤ 1),
    min_eq_right (by linarith : (1+c)/2 ≤ 1)]

def squeezeAt (b c : ℝ) (t : unitInterval) (r : ℝ) : ℝ :=
  (1 - (t : ℝ)) * r + (t : ℝ) * squeeze b c r

theorem squeezeAt_strict (b c : ℝ) (t : unitInterval) : StrictMono (squeezeAt b c t) := by
  intro x y hxy
  unfold squeezeAt
  have hf := squeeze_strict b c hxy
  have ht0 := t.property.1
  have ht1 := t.property.2
  by_cases ht : (t : ℝ) = 0
  · simpa [ht] using hxy
  · have htp : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.mpr ht1))
      (mul_lt_mul_of_pos_left hf htp)

section Track
variable {b c : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) (hc : 3/4 ≤ c) (hc' : c < 1)
variable {C : Set (W U)}

def compactTrack : C(unitInterval × C, W U) where
  toFun z :=
    let r := level U z.2.val
    have hr0 : 0 ≤ r := z.2.val.val.2.property.1
    have hr1 : r ≤ 1 := z.2.val.val.2.property.2
    have hf0 := (squeeze_strict b c).monotone hr0
    have hf1 := (squeeze_strict b c).monotone hr1
    have hz0 : 0 ≤ squeeze b c r := by
      rw [squeeze_zero hb.le (by linarith)] at hf0
      linarith
    have hz1 : squeeze b c r < 1 := by
      rw [squeeze_one (by linarith) hc'.le] at hf1
      linarith
    have ht0 := z.1.property.1
    have ht1 := z.1.property.2
    have hlow : 0 ≤ squeezeAt b c z.1 r := by
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hr0) (mul_nonneg ht0 hz0)
    have hu : squeezeAt b c z.1 r ≤ max r (squeeze b c r) := by
      unfold squeezeAt
      have h := add_le_add (mul_le_mul_of_nonneg_left
        (le_max_left r (squeeze b c r)) (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left (le_max_right r (squeeze b c r)) ht0)
      linarith
    ⟨(z.2.val.val.1, ⟨squeezeAt b c z.1 r, hlow, hu.trans (max_le hr1 hz1.le)⟩),
      by
        change squeezeAt b c z.1 r < 1 ∨ z.2.val.val.1 ∈ U
        rcases z.2.val.property with hl | hU
        · have hr : r < 1 := hl
          exact Or.inl (hu.trans_lt (max_lt hr hz1))
        · exact Or.inr hU⟩
  continuous_toFun := by
    have hlevel : Continuous (fun z : unitInterval × C => level U z.2.val) :=
      (continuous_level U).comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous (fun z : unitInterval × C => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)) _
    · exact continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))
    · unfold squeezeAt squeeze
      fun_prop

theorem compactTrack_level (z : unitInterval × C) :
    level U (compactTrack hb hb' hc hc' z) = squeezeAt b c z.1 (level U z.2.val) := rfl

theorem compactTrack_start (x : C) : compactTrack hb hb' hc hc' (0,x) = x.val := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change squeezeAt b c 0 (level U x.val) = level U x.val
  simp [squeezeAt]

theorem compactTrack_embedding (hC : IsCompact C) (t : unitInterval) :
    IsClosedEmbedding (fun x : C => compactTrack hb hb' hc hc' (t,x)) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  apply ((compactTrack hb hb' hc hc').continuous.comp (continuous_const.prodMk continuous_id)
    ).isClosedEmbedding
  intro x y hxy
  have h1 := congrArg (fun z : W U => z.val.1) hxy
  have h2 := (squeezeAt_strict b c t).injective (congrArg (level U) hxy)
  exact Subtype.ext (Subtype.ext (Prod.ext h1 (Subtype.ext h2)))

theorem compactTrack_fixed
    (hcut : ∀ x ∈ C, x.val.1 ∉ U → level U x ≤ c)
    (t : unitInterval) (x : C) (hx : x.val ∉ range (boundaryCollar U).map) :
    compactTrack hb hb' hc hc' (t,x) = x.val := by
  rw [range_boundaryCollar, range_bottomStrip, range_topStrip] at hx
  have hl : b ≤ level U x.val := by
    apply hb'.trans
    by_contra! h
    exact hx (Or.inl h.le)
  have hr : level U x.val ≤ c := by
    by_cases hU : x.val.val.1 ∈ U
    · apply le_trans _ hc
      by_contra! h
      exact hx (Or.inr ⟨hU,h.le⟩)
    · exact hcut x.val x.property hU
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change squeezeAt b c t (level U x.val) = level U x.val
  unfold squeezeAt
  rw [squeeze_eq_self hl hr]
  ring

theorem level_compactTrack_one (x : C) :
    b/2 ≤ level U (compactTrack hb hb' hc hc' (1,x)) ∧
      level U (compactTrack hb hb' hc hc' (1,x)) ≤ (1+c)/2 := by
  rw [compactTrack_level]
  change b/2 ≤ (1 - (1:ℝ)) * level U x.val + 1 * squeeze b c (level U x.val) ∧
    (1 - (1:ℝ)) * level U x.val + 1 * squeeze b c (level U x.val) ≤ (1+c)/2
  simp only [sub_self, zero_mul, one_mul, zero_add]
  have h0 := (squeeze_strict b c).monotone x.val.val.2.property.1
  have h1 := (squeeze_strict b c).monotone x.val.val.2.property.2
  rw [squeeze_zero hb.le (by linarith)] at h0
  rw [squeeze_one (by linarith) hc'.le] at h1
  exact ⟨h0,h1⟩

end Track

section Window

variable [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]
variable {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem forward_Y_in_whole (i : ℕ) (h : w.middle i ≤ w.finish i) :
    w.Y i ⊆ w.whole i :=
  fun _ hx => ⟨hx.1, fun hn => hx.2 (interior_mono (tail_antitone (O := O) h) hn)⟩

theorem forward_Q_in_whole (i : ℕ) (h : w.first i ≤ w.middle i) :
    w.Q i ⊆ w.whole i :=
  fun _ hx => ⟨tail_antitone (O := O) h hx.1, hx.2⟩

/-- The single time family acts on the whole literal shell. -/
def slabPushOfCut {L : Layout w} (S : SlabLayout L)
    (hK : S.collar = boundaryCollar U) (i : ℕ)
    (hfm : w.first i ≤ w.middle i) (hmf : w.middle i ≤ w.finish i)
    {b c : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4) (hc : 3/4 ≤ c) (hc' : c < 1)
    (hcut : ∀ x ∈ w.whole i, x.val.1 ∉ U → level U x ≤ c) : SlabPushR2 S i where
  Y_in := forward_Y_in_whole i hmf
  Q_in := forward_Q_in_whole i hfm
  push := compactTrack hb hb' hc hc'
  start := compactTrack_start hb hb' hc hc'
  embedding := compactTrack_embedding hb hb' hc hc'
    (tail_shell_compact O (w.first i) (w.finish i))
  fixed := by
    rw [hK]
    exact compactTrack_fixed hb hb' hc hc' hcut

end Window
end Poincare4D.A2X
