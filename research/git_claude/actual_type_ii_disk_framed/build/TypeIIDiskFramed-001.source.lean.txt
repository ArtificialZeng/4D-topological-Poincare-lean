import TypeIIBoundaryPointwiseTarget

/-!
# CL-ACTUAL-TYPE-II-DISK-FRAMED: proofs

Root approval: `integration 083baf6cb`.

* **The chart is a homeomorphism.** `diskFramedBox` maps the compact model `S¹ × D²(R) × [-1, 1]` into the ORIGINAL
  `spanBox R L w`, since `collarNormal` has norm one. It is injective because `tubeChart` is injective on its source
  (`R ≤ 2 < wtR`), `collarNormal ≠ 0` and `w > 0`. It is onto: a box point `(tubeChart (u, ζ), level)` is the image
  of `(u, conj (collarNormal u) · ζ, (level - L) / w)`. Compact-to-Hausdorff then gives the homeomorphism.
* **The intersection clause.** It is the ORIGINAL `boxLift_image_inter_spanBox` with `boxLift_image_truncEdge`, read in
  the chart.
* **The identification.** Unit algebra: `u² · conj (u² · conj n) · z = n z`.
* **The pointwise boundary.** `spanMap_innerCircleMap` and `boxHeight_of_truncEdge`, as in the original
  `boxLift_image_truncEdge`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIDiskFramed

open Set Metric Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTwistedLongitudeFraming (relativeFrame)

/-! ### Unit algebra -/

theorem collarNormal_mul_conj (u : Real.Angle) : collarNormal u * (starRingEnd ℂ) (collarNormal u) = 1 := by
  rw [Complex.mul_conj', norm_collarNormal]
  simp

theorem toCircle_mul_conj (u : Real.Angle) :
    ((u.toCircle : ℂ)) * (starRingEnd ℂ) ((u.toCircle : ℂ)) = 1 := by
  rw [Complex.mul_conj', Circle.norm_coe]
  simp

theorem twisted_fiber (u : Real.Angle) (z : ℂ) :
    ((u.toCircle : ℂ) ^ 2) * ((starRingEnd ℂ) (relativeFrame u) * z) = collarNormal u * z := by
  rw [relativeFrame, map_mul, map_pow, Complex.conj_conj]
  calc ((u.toCircle : ℂ) ^ 2) * ((starRingEnd ℂ) ((u.toCircle : ℂ)) ^ 2 * collarNormal u * z)
      = (((u.toCircle : ℂ)) * (starRingEnd ℂ) ((u.toCircle : ℂ))) ^ 2 * (collarNormal u * z) := by ring
    _ = collarNormal u * z := by rw [toCircle_mul_conj, one_pow, one_mul]

/-- **Clause 3: the original-to-corrected identification.** -/
theorem diskFramed_eq_twisted (L w : ℝ) (p : Real.Angle × ℂ × ℝ) :
    diskFramedBox L w p = twistedBox L w (p.1, (starRingEnd ℂ) (relativeFrame p.1) * p.2.1, p.2.2) := by
  simp only [diskFramedBox, twistedBox, twisted_fiber]

/-! ### The boundary circle in the chart -/

theorem diskFramedBox_boundary (L w : ℝ) (R : ℝ) (u : Real.Angle) :
    diskFramedBox L w (u, ((R : ℝ) : ℂ), 0) =
      (((tubeChart (u, (R : ℂ) * collarNormal u)).1, L, (tubeChart (u, (R : ℂ) * collarNormal u)).2) : Ambient) := by
  simp only [diskFramedBox, mul_zero, add_zero, mul_comm (collarNormal u)]

theorem diskFramedBox_image_circle (L w R : ℝ) :
    diskFramedBox L w '' (univ ×ˢ {((R : ℝ) : ℂ)} ×ˢ {(0 : ℝ)}) =
      range fun u : Real.Angle => (((tubeChart (u, (R : ℂ) * collarNormal u)).1, L,
        (tubeChart (u, (R : ℂ) * collarNormal u)).2) : Ambient) := by
  ext x
  constructor
  · rintro ⟨⟨u, z, y⟩, ⟨-, hz, hy⟩, rfl⟩
    simp only [mem_singleton_iff] at hz hy
    subst hz
    subst hy
    exact ⟨u, (diskFramedBox_boundary L w R u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(u, ((R : ℝ) : ℂ), 0), ⟨trivial, rfl, rfl⟩, diskFramedBox_boundary L w R u⟩

/-- **Clause 2: the ORIGINAL type II disk meets the box exactly in `S¹ × {R} × {0}` of the chart.** -/
theorem typeII_inter_box {R W w : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (hw : 0 < w) (hwW : w < W) (L : ℝ) :
    boxLift W L '' truncDisk R ∩ spanBox R L w =
      diskFramedBox L w '' (univ ×ˢ {((R : ℝ) : ℂ)} ×ˢ {(0 : ℝ)}) := by
  rw [boxLift_image_inter_spanBox hR hR2 hw.le hwW L, boxLift_image_truncEdge hR hR2 W L,
    diskFramedBox_image_circle]

/-! ### Clause 1: the chart is a homeomorphism onto the ORIGINAL closed box -/

theorem norm_collarNormal_mul (u : Real.Angle) (z : ℂ) : ‖collarNormal u * z‖ = ‖z‖ := by
  rw [norm_mul, norm_collarNormal, one_mul]

theorem diskFramedBox_mem {R : ℝ} {L w : ℝ} (hw : 0 < w) {p : Real.Angle × ℂ × ℝ} (hp : p ∈ boxModel R) :
    diskFramedBox L w p ∈ spanBox R L w := by
  obtain ⟨-, hz, hy⟩ := hp
  refine ⟨⟨(p.1, collarNormal p.1 * p.2.1), ⟨trivial, ?_⟩, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_collarNormal_mul]
    exact mem_closedBall_zero_iff.1 hz
  · obtain ⟨hy1, hy2⟩ := hy
    show L + w * p.2.2 ∈ Icc (L - w) (L + w)
    constructor <;> nlinarith

theorem diskFramedBox_injOn {R : ℝ} (hR2 : R ≤ 2) {L w : ℝ} (hw : 0 < w) :
    InjOn (diskFramedBox L w) (boxModel R) := by
  rintro ⟨u, z, y⟩ ⟨-, hz, -⟩ ⟨u', z', y'⟩ ⟨-, hz', -⟩ h
  have hz0 : ‖((u, collarNormal u * z) : Real.Angle × ℂ).2‖ ≤ R := by
    show ‖collarNormal u * z‖ ≤ R
    rw [norm_collarNormal_mul]; exact mem_closedBall_zero_iff.1 hz
  have hz0' : ‖((u', collarNormal u' * z') : Real.Angle × ℂ).2‖ ≤ R := by
    show ‖collarNormal u' * z'‖ ≤ R
    rw [norm_collarNormal_mul]; exact mem_closedBall_zero_iff.1 hz'
  have h1 : (diskFramedBox L w (u, z, y)).1 = (diskFramedBox L w (u', z', y')).1 := by rw [h]
  have h2 : (diskFramedBox L w (u, z, y)).2.1 = (diskFramedBox L w (u', z', y')).2.1 := by rw [h]
  have h3 : (diskFramedBox L w (u, z, y)).2.2 = (diskFramedBox L w (u', z', y')).2.2 := by rw [h]
  simp only [diskFramedBox] at h1 h2 h3
  have ht : tubeChart (u, collarNormal u * z) = tubeChart (u', collarNormal u' * z') := Prod.ext h1 h3
  have hp := tubeChart.injOn (mem_tubeChart_source_of_norm_le hR2 hz0)
    (mem_tubeChart_source_of_norm_le hR2 hz0') ht
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl, hn⟩ := hp
  have hne : collarNormal u ≠ 0 := by
    intro h0; have := norm_collarNormal u; rw [h0, norm_zero] at this; norm_num at this
  have hzz : z = z' := mul_left_cancel₀ hne hn
  have hyy : y = y' := by
    have : w * y = w * y' := by linarith
    exact mul_left_cancel₀ hw.ne' this
  rw [hzz, hyy]

theorem diskFramedBox_surjOn {R : ℝ} {L w : ℝ} (hw : 0 < w) :
    SurjOn (diskFramedBox L w) (boxModel R) (spanBox R L w) := by
  rintro x ⟨⟨⟨u, ζ⟩, ⟨-, hζ⟩, hx⟩, hl1, hl2⟩
  refine ⟨(u, (starRingEnd ℂ) (collarNormal u) * ζ, (x.2.1 - L) / w), ⟨trivial, ?_, ?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_conj, norm_collarNormal, one_mul]
    exact mem_closedBall_zero_iff.1 hζ
  · rw [le_div_iff₀ hw]; linarith
  · rw [div_le_iff₀ hw]; linarith
  · have hn : collarNormal u * ((starRingEnd ℂ) (collarNormal u) * ζ) = ζ := by
      rw [← mul_assoc, collarNormal_mul_conj, one_mul]
    have hl : L + w * ((x.2.1 - L) / w) = x.2.1 := by field_simp; ring
    simp only [diskFramedBox, hn, hl, hx]

theorem continuousOn_diskFramedBox {R : ℝ} (hR2 : R ≤ 2) (L w : ℝ) :
    ContinuousOn (diskFramedBox L w) (boxModel R) := by
  have hin : ContinuousOn (fun p : Real.Angle × ℂ × ℝ => (p.1, collarNormal p.1 * p.2.1)) (boxModel R) :=
    (continuous_fst.prodMk ((continuous_collarNormal.comp continuous_fst).mul
      (continuous_fst.comp continuous_snd))).continuousOn
  have hmaps : MapsTo (fun p : Real.Angle × ℂ × ℝ => (p.1, collarNormal p.1 * p.2.1)) (boxModel R)
      tubeChart.source := by
    rintro ⟨u, z, y⟩ ⟨-, hz, -⟩
    refine mem_tubeChart_source_of_norm_le hR2 ?_
    show ‖collarNormal u * z‖ ≤ R
    rw [norm_collarNormal_mul]; exact mem_closedBall_zero_iff.1 hz
  have hT := tubeChart.continuousOn.comp hin hmaps
  have hlev : Continuous (fun p : Real.Angle × ℂ × ℝ => L + w * p.2.2) :=
    continuous_const.add (continuous_const.mul (continuous_snd.comp continuous_snd))
  exact (continuous_fst.comp_continuousOn hT).prodMk
    (hlev.continuousOn.prodMk (continuous_snd.comp_continuousOn hT))

theorem isCompact_boxModel (R : ℝ) : IsCompact (boxModel R) :=
  isCompact_univ.prod ((isCompact_closedBall (0 : ℂ) R).prod isCompact_Icc)

/-- **Clause 1: the disk-framed chart is a homeomorphism onto the ORIGINAL closed box.** -/
theorem exists_diskFramed_homeomorph {R : ℝ} (hR2 : R ≤ 2) {L w : ℝ} (hw : 0 < w) :
    ∃ e : boxModel R ≃ₜ spanBox R L w, ∀ p : boxModel R, (e p : Ambient) = diskFramedBox L w p := by
  have : CompactSpace (boxModel R) := isCompact_iff_compactSpace.1 (isCompact_boxModel R)
  let F : boxModel R → spanBox R L w := fun p => ⟨diskFramedBox L w p, diskFramedBox_mem hw p.2⟩
  have hF : Function.Bijective F := by
    constructor
    · intro p q h
      exact Subtype.ext (diskFramedBox_injOn hR2 hw p.2 q.2 (congrArg Subtype.val h))
    · rintro ⟨x, hx⟩
      obtain ⟨p, hp, rfl⟩ := diskFramedBox_surjOn hw hx
      exact ⟨⟨p, hp⟩, rfl⟩
  have hc : Continuous F :=
    ((continuousOn_diskFramedBox hR2 L w).domRestrict).subtype_mk _
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF) hc), fun p => rfl⟩

/-- **The approved corrected type II consumer** (frozen `typeIIDiskFramedTarget`). -/
theorem typeIIDiskFramed_holds : typeIIDiskFramedTarget := by
  intro R W w hR hR2 hw hwW L
  exact ⟨exists_diskFramed_homeomorph hR2 hw, typeII_inter_box hR hR2 hw hwW L, diskFramed_eq_twisted L w⟩

/-! ### The pointwise boundary -/

theorem boxLift_innerCircleMap {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) (W L : ℝ) (u : Real.Angle) :
    boxLift W L (innerCircleMap R u) =
      (((tubeChart (u, (R : ℂ) * collarNormal u)).1, L, (tubeChart (u, (R : ℂ) * collarNormal u)).2) : Ambient) := by
  have hE : truncEdge R = range (innerCircleMap R) := by rw [truncEdge_eq hR hR2, range_innerCircleMap]
  have hb := boxHeight_of_truncEdge W hR.le hR2 (hE ▸ mem_range_self u : innerCircleMap R u ∈ truncEdge R)
  have hs := spanMap_innerCircleMap hR hR2 u
  show (((innerCircleMap R u).1 : Real.Angle), L + boxHeight W (innerCircleMap R u),
    ((innerCircleMap R u).2 : ℂ) * WI (innerCircleMap R u).1) = _
  rw [hb, add_zero, ← hs]
  rfl

/-- **The pointwise boundary** (frozen `typeIIBoundaryPointwiseTarget`). -/
theorem typeIIBoundaryPointwise_holds : typeIIBoundaryPointwiseTarget := by
  intro R hR hR2 W L w u
  have h1 : boxLift W L (innerCircleMap R u) = diskFramedBox L w (u, ((R : ℝ) : ℂ), 0) := by
    rw [boxLift_innerCircleMap hR hR2 W L u, diskFramedBox_boundary]
  exact ⟨h1, h1.trans (diskFramed_eq_twisted L w _)⟩

end Poincare4D.ActualTypeIIDiskFramed
