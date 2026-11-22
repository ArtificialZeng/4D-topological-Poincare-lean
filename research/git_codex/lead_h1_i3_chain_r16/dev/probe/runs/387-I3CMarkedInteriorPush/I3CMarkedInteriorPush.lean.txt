import I3CStrip

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
open I3UpperSide I3AttachingCircle I3AttachingAnnulus I3Collar
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private def middleHeight (a b : unitInterval) : unitInterval :=
  ⟨(1-(a:ℝ))*(b:ℝ)+(a:ℝ)/2, by
    have ha := a.property
    have hb := b.property
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hb.1) (by linarith [ha.1])
    · have h := mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr ha.2)
      linarith [ha.1]⟩

private theorem middleHeight_zero (b : unitInterval) : middleHeight 0 b = b := by
  apply Subtype.ext
  change (1-0)*(b:ℝ)+0/2 = b
  ring

private theorem middleHeight_strict {a b : unitInterval} (ha : 0 < (a:ℝ)) :
    (middleHeight a b : ℝ) ∈ Ioo 0 1 := by
  have h := a.property.2
  have hb := b.property
  have hl := mul_nonneg (sub_nonneg.mpr h) hb.1
  have hu := mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr h)
  change 0 < (1-(a:ℝ))*(b:ℝ)+(a:ℝ)/2 ∧ (1-(a:ℝ))*(b:ℝ)+(a:ℝ)/2 < 1
  constructor <;> linarith

private def inwardPush (p : unitInterval × W U) : W U :=
  ⟨(p.2.val.1,middleHeight p.1 p.2.val.2), by
    by_cases h : (p.1:ℝ) = 0
    · have h₀ : p.1 = 0 := Subtype.ext h
      have he : (p.2.val.1,middleHeight p.1 p.2.val.2) = p.2.val := by
        rw [h₀,middleHeight_zero]
      exact he.symm ▸ p.2.property
    · exact Or.inl (middleHeight_strict (lt_of_le_of_ne p.1.property.1 (Ne.symm h))).2⟩

private theorem inwardPush_continuous : Continuous (inwardPush (U := U)) := by
  have hA : Continuous (fun p : unitInterval × W U => (p.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hB : Continuous (fun p : unitInterval × W U => (p.2.val.2:ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have h : Continuous (fun p : unitInterval × W U => middleHeight p.1 p.2.val.2) :=
    (((continuous_const.sub hA).mul hB).add (hA.div_const 2)).subtype_mk _
  exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk h).subtype_mk _

private theorem inwardPush_zero (w : W U) : inwardPush (0,w) = w := by
  apply Subtype.ext
  exact Prod.ext rfl (middleHeight_zero _)

private theorem inwardPush_interior (a : unitInterval) (w : W U) (ha : 0 < (a:ℝ)) :
    inwardPush (a,w) ∈ interiorStratum U := by
  have h := middleHeight_strict (b := w.val.2) ha
  exact interiorStratum_of_depth h.1 h.2

/-- Move a given original filling off both physical sides on the open disk.
Its marked outer shell is kept pointwise, and compactness provides a common
time which keeps the entire disk in the original open band. -/
theorem marked_filling_with_interior_read {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {s : Side} {p q : W U} {L A : Path p q}
    {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}
    {E : FullLowerEmbedding D} {K : FullUpperEmbedding T} (M : OriginalMarkedAnnulus E K)
    {v : ℝ} (hv : M.r < v) (hv₁ : v < 1) (F : C(ClosedDisk,W U))
    (hF : ∀ z, F z ∈ H1.band R m b)
    (hEq : ∀ z (hz : v ≤ diskRadius z), F z = M.collar (diskInAnnulus z (hv.le.trans hz))) :
    ∃ G : C(ClosedDisk,W U), (∀ z, G z ∈ H1.band R m b) ∧
      (∀ z, diskRadius z < 1 → G z ∈ interiorStratum U) ∧
      (∀ z (hz : v ≤ diskRadius z), G z = M.collar (diskInAnnulus z (hv.le.trans hz))) := by
  let weight (z : ClosedDisk) := max 0 (v - diskRadius z)
  have hWeight : Continuous weight :=
    continuous_const.max (continuous_const.sub (continuous_norm.comp continuous_subtype_val))
  have hWeight₀ (z : ClosedDisk) : 0 ≤ weight z := le_max_left _ _
  have hWeight₁ (z : ClosedDisk) : weight z ≤ 1 := by
    apply max_le zero_le_one
    change v - ‖z.val‖ ≤ 1
    linarith [norm_nonneg z.val]
  let time (p : unitInterval × ClosedDisk) : unitInterval :=
    ⟨(p.1:ℝ)*weight p.2,mul_nonneg p.1.property.1 (hWeight₀ p.2),
      mul_le_one₀ p.1.property.2 (hWeight₀ p.2) (hWeight₁ p.2)⟩
  have hTime : Continuous time :=
    (((continuous_subtype_val.comp continuous_fst).mul (hWeight.comp continuous_snd))).subtype_mk _
  let push (p : unitInterval × ClosedDisk) : W U := inwardPush (time p,F p.2)
  have hPush : Continuous push :=
    inwardPush_continuous.comp (hTime.prodMk (F.continuous.comp continuous_snd))
  have hPush₀ (z : ClosedDisk) : push (0,z) = F z :=
    show inwardPush (time (0,z),F z) = F z from
      (congrArg (fun a => inwardPush (a,F z)) (Subtype.ext (zero_mul _))).trans (inwardPush_zero _)
  have hOpen : IsOpen (H1.band R m b) :=
    (isOpen_lt continuous_const R.data.smooth.continuous).inter
      (isOpen_lt R.data.smooth.continuous continuous_const)
  let G := push ⁻¹' H1.band R m b
  have hG : IsOpen G := hOpen.preimage hPush
  have hStrip : ({0} : Set unitInterval) ×ˢ (univ : Set ClosedDisk) ⊆ G := by
    rintro ⟨t,z⟩ ⟨ht,_⟩
    have ht₀ : t = 0 := mem_singleton_iff.mp ht
    subst t
    change push (0,z) ∈ H1.band R m b
    rw [hPush₀]
    exact hF z
  obtain ⟨B, V, hB, _, hB₀, hV, hBV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ : IsCompact (univ : Set ClosedDisk)) hG hStrip
  have ht : ∃ a ∈ B, 0 < (a : unitInterval) := by
    have hcl : (0 : unitInterval) ∈ closure (Ioi (0 : unitInterval)) := by
      have hz : (0 : unitInterval) ∈ closure (Ioo (0 : unitInterval) 1) := by
        rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from zero_ne_one)]
        exact ⟨le_rfl,zero_le_one⟩
      exact closure_mono Ioo_subset_Ioi_self hz
    obtain ⟨a,ha,haB⟩ := mem_closure_iff_nhds.mp hcl B (hB.mem_nhds (hB₀ (by simp)))
    exact ⟨a,ha,haB⟩
  obtain ⟨a,haB,ha⟩ := ht
  have hs (z : ClosedDisk) (hz : v ≤ diskRadius z) : push (a,z) = F z := by
    have h : weight z = 0 := max_eq_left (sub_nonpos.mpr hz)
    have he : time (a,z) = 0 := Subtype.ext (by change (a:ℝ)*weight z = 0; rw [h,mul_zero])
    change inwardPush (time (a,z),F z) = _
    rw [he,inwardPush_zero]
  refine ⟨⟨fun z => push (a,z),hPush.comp (continuous_const.prodMk continuous_id)⟩,
    fun z => hBV ⟨haB,hV (mem_univ z)⟩,?_,?_⟩
  · intro z hz
    change push (a,z) ∈ interiorStratum U
    by_cases h : v ≤ diskRadius z
    · rw [hs z h,hEq z h]
      exact M.interior _ hz
    · exact inwardPush_interior _ _ (mul_pos ha (lt_of_lt_of_le
        (sub_pos.mpr (lt_of_not_ge h)) (le_max_right _ _)))
  · intro z hz
    exact (hs z hz).trans (hEq z hz)

end Poincare4D.H1.Handle.I3C
