import H3NativeLensActualCorners

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge

namespace Poincare4D.H3.OriginalNativeLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}

structure CornerPair (N₀ : ActualCorner C false G₀) (N₁ : ActualCorner C true G₁) where
  η : ℝ
  η_pos : 0 < η
  η_small : η ≤ 1/64
  rooms : OriginalRooms C (η/4)
  left : ActualNativeCorner N₀ rooms.ra
  right : ActualNativeCorner N₁ rooms.ra
  left_wide : letI := (T.Nsmooth i 7).charts; 8*η ≤ left.data.radius
  right_wide : letI := (T.Nsmooth i 7).charts; 8*η ≤ right.data.radius
  aligned : CornerAlignment N₀ N₁ (η/4)

theorem original_native_corner_pair (N₀ : ActualCorner C false G₀)
    (N₁ : ActualCorner C true G₁) {rd ra : ℝ} (hrd : 0 < rd) (hra : 0 < ra)
    (hRd : descCurve C '' trim 0 ⊆ ball (0 : ℂ) rd)
    (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) ra) :
    ∃ Q : CornerPair N₀ N₁, Q.rooms.rd = rd ∧ Q.rooms.ra = ra := by
  let := (T.Nsmooth i 7).charts
  obtain ⟨D₀⟩ := actual_native_corner N₀ hra hRa
  obtain ⟨D₁⟩ := actual_native_corner N₁ hra hRa
  let η := min (1/64 : ℝ) (min D₀.data.radius D₁.data.radius / 8)
  have hη : 0 < η := lt_min (by norm_num) (div_pos (lt_min D₀.data.radius_pos D₁.data.radius_pos) (by norm_num))
  have hmax : η ≤ 1/64 := min_le_left _ _
  have hwide : 8*η ≤ min D₀.data.radius D₁.data.radius := by
    have hb : η ≤ min D₀.data.radius D₁.data.radius / 8 := min_le_right _ _
    linarith
  have hleft := hwide.trans (min_le_left _ _)
  have hright := hwide.trans (min_le_right _ _)
  have hδ : 0 < η/4 := by positivity
  have hsub : trim (η/4) ⊆ trim 0 := by
    intro t ht
    exact ⟨hδ.le.trans ht.1, ht.2.trans (by linarith)⟩
  obtain ⟨V, hd, ha⟩ := original_rooms_at_radii C hδ hrd hra
    ((image_mono hsub).trans hRd) ((image_mono hsub).trans hRa)
  have hAlign := corner_alignment N₀ N₁ hδ (show η/4 < (1:ℝ)/2 by linarith)
    (show η/4 < N₀.model.radius by linarith [D₀.radius_le])
    (show η/4 < N₁.model.radius by linarith [D₁.radius_le])
  have retain (v : ℝ) (hv : v = ra) :
      (8*η ≤ (hv ▸ D₀ : ActualNativeCorner N₀ v).data.radius) ∧
      (8*η ≤ (hv ▸ D₁ : ActualNativeCorner N₁ v).data.radius) := by
    subst v
    exact ⟨hleft, hright⟩
  exact ⟨⟨η,hη,hmax,V,ha ▸ D₀,ha ▸ D₁,(retain _ ha).1,(retain _ ha).2,hAlign⟩,hd,ha⟩

/-- Start the cut only after choosing both genuine corner neighborhoods. -/
theorem original_native_corner_pair_exists (N₀ : ActualCorner C false G₀)
    (N₁ : ActualCorner C true G₁) : Nonempty (CornerPair N₀ N₁) := by
  obtain ⟨rd, hrd, hRd⟩ := disk_radius (curve_smooth C.descending).continuous 0
  obtain ⟨ra, hra, hRa⟩ := disk_radius (ascCurve_smooth C).continuous 0
  obtain ⟨Q, _, _⟩ := original_native_corner_pair N₀ N₁ hrd hra hRd hRa
  exact ⟨Q⟩

/-- The two reads are the diameter and reversed upper arc of the existing
physical lens boundary. -/
theorem native_lens_boundary_read (C : BPairCertificate B first second χd χa ud vd ua va)
    (t : unitInterval) :
    (descSheet B k ∘ descPath C) t.val = B.d C.pair.k (C.pair.dArc t) ∧
    (sheetRead (B.a j) χa ∘ ascCurve C) t.val =
      B.a C.pair.j (C.pair.aArc (unitInterval.symm t)) := by
  rw [descPath_read]
  rw [show (sheetRead (B.d k) χd ∘ descCurve C) t.val = _ from desc_boundary_read C t,
    show (sheetRead (B.a j) χa ∘ ascCurve C) t.val = _ from asc_boundary_read C t,
    C.circle.interval_read, C.circle.interval_read]
  exact ⟨C.circle.d_half t, C.circle.a_half (unitInterval.symm t)⟩

end Poincare4D.H3.OriginalNativeLens
