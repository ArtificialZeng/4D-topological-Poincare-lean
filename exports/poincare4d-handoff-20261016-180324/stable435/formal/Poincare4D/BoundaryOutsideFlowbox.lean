import Poincare4D.GlobalPlumbingInteriorCharts
import Poincare4D.GlobalPlumbingBoundaryLoop
import Poincare4D.BoundaryPhaseCoordinates

/-!
Actual outside-boundary coordinates away from both ports. The normal factor
is a sphere of the actual normal radius. Its equality is deduced from boundary
membership when reconstructing the whole range in the actual quotient.
-/

noncomputable section

namespace Poincare4D.BoundaryOutsideFlowbox

open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

def baseSet : Set Plane :=
  {z | ‖z‖ < 3 ∧ portRadius < dist z 1 ∧ portRadius < dist z (-1)}

theorem isOpen_baseSet : IsOpen baseSet :=
  (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)))

def baseLift : baseSet → outsideBase :=
  fun z => ⟨z.1, mem_closedBall_zero_iff.mpr z.2.1.le, by
    rintro (h | h)
    · exact (not_lt_of_ge z.2.2.1.le) h
    · exact (not_lt_of_ge z.2.2.2.le) h⟩

theorem continuous_baseLift : Continuous baseLift := continuous_subtype_val.subtype_mk _

abbrev Source := baseSet × sphere (0 : Plane) normalRadius

def outsideLift (p : Source) : Outside :=
  (baseLift p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr
    (mem_sphere_zero_iff_norm.mp p.2.2).le⟩)

theorem continuous_outsideLift : Continuous outsideLift :=
  (continuous_baseLift.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

theorem isEmbedding_outsideLift : IsEmbedding outsideLift := by
  have h : IsEmbedding (fun p : Source => ((p.1 : Plane), (p.2 : Plane))) :=
    (IsEmbedding.subtypeVal (p := fun z : Plane => z ∈ baseSet)).prodMap
    (IsEmbedding.subtypeVal (p := fun z : Plane => z ∈ sphere 0 normalRadius))
  exact IsEmbedding.of_comp continuous_outsideLift
    GlobalPlumbingInteriorCharts.isEmbedding_outsideCoordinates.continuous h

def outsideWindow : Set Outside := {p | (p.1 : Plane) ∈ baseSet}

theorem isOpen_outsideWindow : IsOpen outsideWindow :=
  isOpen_baseSet.preimage (continuous_subtype_val.comp continuous_fst)

theorem outsidePorts_not_mem_window (a : Ports) : outsidePorts a ∉ outsideWindow := by
  have hz : ‖(a.2.1 : Plane)‖ = portRadius := mem_sphere_zero_iff_norm.mp a.2.1.2
  intro h
  change ‖center a.1 + (a.2.1 : Plane)‖ < 3 ∧
    portRadius < dist (center a.1 + (a.2.1 : Plane)) 1 ∧
    portRadius < dist (center a.1 + (a.2.1 : Plane)) (-1) at h
  cases hb : a.1
  · have hd : dist (center a.1 + (a.2.1 : Plane)) 1 = portRadius := by
      simp [hb, GlobalSelfPlumbing.center, dist_eq_norm, hz]
    exact (not_lt_of_ge hd.le) h.2.1
  · have hd : dist (center a.1 + (a.2.1 : Plane)) (-1) = portRadius := by
      simp [hb, GlobalSelfPlumbing.center, dist_eq_norm, hz]
    exact (not_lt_of_ge hd.le) h.2.2

theorem isOpen_window_image (negative : Bool) :
    IsOpen (outsideInclusion negative '' outsideWindow) :=
  GlobalPlumbingInteriorCharts.isOpen_outsideInclusion_image negative
    isOpen_outsideWindow outsidePorts_not_mem_window

theorem outsideLift_mem_boundary (negative : Bool) (p : Source) :
    outsideInclusion negative (outsideLift p) ∈ boundarySet negative := by
  rw [outsideInclusion_mem_iff]
  intro h
  have hn := mem_sphere_zero_iff_norm.mp p.2.2
  exact (not_lt_of_ge hn.ge) h.2

def boundaryChart (negative : Bool) : Source → BoundarySpace negative :=
  fun p => ⟨outsideInclusion negative (outsideLift p), outsideLift_mem_boundary negative p⟩

theorem isEmbedding_boundaryChart (negative : Bool) : IsEmbedding (boundaryChart negative) :=
  ((isClosedEmbedding_outsideInclusion negative).isEmbedding.comp
    isEmbedding_outsideLift).codRestrict (boundarySet negative) _

theorem range_boundaryChart (negative : Bool) :
    range (boundaryChart negative) =
      Subtype.val ⁻¹' (outsideInclusion negative '' outsideWindow) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨outsideLift p, p.1.2, rfl⟩
  · rintro ⟨p, hp, he⟩
    have hb : p ∈ outsideBoundary := (outsideInclusion_mem_iff negative p).mp (he ▸ x.2)
    have hn : ‖(p.2 : Plane)‖ = normalRadius := by
      apply le_antisymm (mem_closedBall_zero_iff.mp p.2.2)
      apply le_of_not_gt
      intro hlt
      exact hb ⟨hp.1, hlt⟩
    refine ⟨(⟨(p.1 : Plane), hp⟩, ⟨(p.2 : Plane), mem_sphere_zero_iff_norm.mpr hn⟩), ?_⟩
    apply Subtype.ext
    change outsideInclusion negative (outsideLift _) = x.1
    have hl : outsideLift (⟨(p.1 : Plane), hp⟩,
        ⟨(p.2 : Plane), mem_sphere_zero_iff_norm.mpr hn⟩) = p :=
      Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
    rw [hl]
    exact he

theorem isOpenEmbedding_boundaryChart (negative : Bool) :
    IsOpenEmbedding (boundaryChart negative) := by
  refine ⟨isEmbedding_boundaryChart negative, ?_⟩
  rw [range_boundaryChart]
  exact (isOpen_window_image negative).preimage continuous_subtype_val

theorem outsideBasePath_mem_baseSet (t : unitInterval) (ht0 : 0 < (t : ℝ))
    (ht1 : (t : ℝ) < 1) : GlobalPlumbingBoundaryLoop.outsideBasePath t ∈ baseSet := by
  refine ⟨(GlobalPlumbingBoundaryLoop.outsideBasePath_norm t).trans_lt (by norm_num), ?_, ?_⟩
  · have hre : (GlobalPlumbingBoundaryLoop.outsideBasePath t - 1).re ≠ 0 := by
      have he : (GlobalPlumbingBoundaryLoop.outsideBasePath t - 1).re = -2 * (t : ℝ) := by
        simp [GlobalPlumbingBoundaryLoop.outsideBasePath, GlobalPlumbingBoundaryLoop.imaginary]
      rw [he]
      linarith
    have hn := Complex.abs_im_lt_norm.mpr hre
    simpa [GlobalPlumbingBoundaryLoop.outsideBasePath, GlobalPlumbingBoundaryLoop.imaginary,
      dist_eq_norm, portRadius] using hn
  · have hre : (GlobalPlumbingBoundaryLoop.outsideBasePath t - (-1)).re ≠ 0 := by
      simp [GlobalPlumbingBoundaryLoop.outsideBasePath, GlobalPlumbingBoundaryLoop.imaginary]
      linarith
    have hn := Complex.abs_im_lt_norm.mpr hre
    simpa [GlobalPlumbingBoundaryLoop.outsideBasePath, GlobalPlumbingBoundaryLoop.imaginary,
      dist_eq_norm, portRadius] using hn

def outsidePathSource (t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) : Source :=
  (⟨GlobalPlumbingBoundaryLoop.outsideBasePath t, outsideBasePath_mem_baseSet t ht0 ht1⟩,
   ⟨GlobalPlumbingBoundaryLoop.imaginary normalRadius,
     mem_sphere_zero_iff_norm.mpr GlobalPlumbingBoundaryLoop.norm_iNormal⟩)

theorem boundaryChart_outsidePathSource (negative : Bool) (t : unitInterval)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    boundaryChart negative (outsidePathSource t ht0 ht1) =
      GlobalPlumbingBoundaryLoop.outsideBoundaryPath negative t := by
  apply Subtype.ext
  rfl

/-- Longitudinal coordinate is the original outside-path time. -/
def baseCoordinates : (ℝ × ℝ) ≃ₜ Plane where
  toFun p := ((1 - 2 * p.1 : ℝ) : ℂ) +
    GlobalPlumbingBoundaryLoop.imaginary (portRadius + p.2)
  invFun z := ((1 - z.re) / 2, z.im - portRadius)
  left_inv p := by
    apply Prod.ext
    · simp [GlobalPlumbingBoundaryLoop.imaginary]
    · simp [GlobalPlumbingBoundaryLoop.imaginary]
  right_inv z := by
    apply Complex.ext
    · simp [GlobalPlumbingBoundaryLoop.imaginary]
      ring
    · simp [GlobalPlumbingBoundaryLoop.imaginary]
  continuous_toFun := by unfold GlobalPlumbingBoundaryLoop.imaginary; fun_prop
  continuous_invFun := by fun_prop

theorem baseCoordinates_core (t : unitInterval) :
    baseCoordinates (t, 0) = GlobalPlumbingBoundaryLoop.outsideBasePath t := by
  simp [baseCoordinates, GlobalPlumbingBoundaryLoop.outsideBasePath]

def baseCoordinateHomeomorph : (baseCoordinates ⁻¹' baseSet) ≃ₜ baseSet :=
  baseCoordinates.sets rfl

def cartesianSource : Set ((ℝ × ℝ) × ℝ) :=
  {p | baseCoordinates p.1 ∈ baseSet ∧ p.2 ∈ Ioo (-Real.pi) Real.pi}

theorem isOpen_cartesianSource : IsOpen cartesianSource :=
  (isOpen_baseSet.preimage (baseCoordinates.continuous.comp continuous_fst)).inter
    (isOpen_Ioo.preimage continuous_snd)

def sourceHomeomorph : cartesianSource ≃ₜ
    (baseCoordinates ⁻¹' baseSet) × BoundaryPhaseCoordinates.AngleWindow where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  invFun p := ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def flowboxSource (p : cartesianSource) : Source :=
  (baseCoordinateHomeomorph (sourceHomeomorph p).1,
    BoundaryPhaseCoordinates.radiusWindow normalRadius (by norm_num)
      (Real.pi / 2) (sourceHomeomorph p).2)

theorem isOpenEmbedding_flowboxSource : IsOpenEmbedding flowboxSource :=
  (baseCoordinateHomeomorph.isOpenEmbedding.prodMap
    (BoundaryPhaseCoordinates.isOpenEmbedding_radiusWindow normalRadius (by norm_num)
      (Real.pi / 2))).comp sourceHomeomorph.isOpenEmbedding

def flowbox (negative : Bool) : cartesianSource → BoundarySpace negative :=
  boundaryChart negative ∘ flowboxSource

theorem isOpenEmbedding_flowbox (negative : Bool) : IsOpenEmbedding (flowbox negative) :=
  (isOpenEmbedding_boundaryChart negative).comp isOpenEmbedding_flowboxSource

theorem flowbox_coordinates (p : cartesianSource) :
    GlobalPlumbingInteriorCharts.outsideCoordinates (outsideLift (flowboxSource p)) =
      (baseCoordinates p.1.1,
        normalRadius • (Circle.exp (Real.pi / 2 + p.1.2) : ℂ)) := rfl

def coreSource (t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    cartesianSource :=
  ⟨((t, 0), 0), by
    constructor
    · rw [baseCoordinates_core]
      exact outsideBasePath_mem_baseSet t ht0 ht1
    · constructor <;> linarith [Real.pi_pos]⟩

theorem flowboxSource_coreSource (t : unitInterval) (ht0 : 0 < (t : ℝ))
    (ht1 : (t : ℝ) < 1) :
    flowboxSource (coreSource t ht0 ht1) = outsidePathSource t ht0 ht1 := by
  apply Prod.ext
  · apply Subtype.ext
    exact baseCoordinates_core t
  · apply Subtype.ext
    exact BoundaryPhaseCoordinates.radiusWindow_pi_div_two_zero normalRadius (by norm_num)

theorem flowbox_core (negative : Bool) (t : unitInterval) (ht0 : 0 < (t : ℝ))
    (ht1 : (t : ℝ) < 1) :
    flowbox negative (coreSource t ht0 ht1) =
      GlobalPlumbingBoundaryLoop.outsideBoundaryPath negative t := by
  change boundaryChart negative (flowboxSource (coreSource t ht0 ht1)) = _
  rw [flowboxSource_coreSource]
  exact boundaryChart_outsidePathSource negative t ht0 ht1

/-- A compact middle subarc has a genuine uniform transverse rectangle.
The endpoint restriction is essential: a full strip at a port meets a hole. -/
theorem exists_uniform_strip {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ u v : ℝ, |u| < δ → |v| < δ →
      ((t, u), v) ∈ cartesianSource := by
  let reassociate : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ :=
    fun p => ((p.1, p.2.1), p.2.2)
  have hc : Continuous reassociate := by fun_prop
  have hopen : IsOpen (reassociate ⁻¹' cartesianSource) :=
    isOpen_cartesianSource.preimage hc
  have hzero : Icc a b ×ˢ {(0 : ℝ × ℝ)} ⊆ reassociate ⁻¹' cartesianSource := by
    rintro ⟨t, q⟩ ⟨ht, hq⟩
    have hq' : q = 0 := mem_singleton_iff.mp hq
    subst q
    let s : unitInterval := ⟨t, (ha.le.trans ht.1), (ht.2.trans hb.le)⟩
    exact (coreSource s (ha.trans_le ht.1) (ht.2.trans_lt hb)).2
  obtain ⟨U, V, _hU, hV, hUcontains, hVcontains, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hzero
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV 0 (hVcontains (by simp))
  refine ⟨δ, hδ, ?_⟩
  intro t ht u v hu hv
  change (t, (u, v)) ∈ reassociate ⁻¹' cartesianSource
  apply hUV
  refine ⟨hUcontains ht, hball ?_⟩
  rw [mem_ball, dist_eq_norm, sub_zero, Prod.norm_def]
  simpa only [Real.norm_eq_abs] using max_lt hu hv

end Poincare4D.BoundaryOutsideFlowbox
