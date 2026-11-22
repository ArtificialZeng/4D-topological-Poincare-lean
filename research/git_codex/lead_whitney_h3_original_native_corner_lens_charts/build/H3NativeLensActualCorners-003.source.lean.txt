import H3NativeLensData
import CanonicalCellSphere

noncomputable section
set_option linter.style.haveILetI false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open Poincare4D.ActualSmoothMorseNormalProducts (cellBoundary3Sphere)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamTime)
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

abbrev descSheet (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three) :
    CellBoundary 3 → T.N i 7 := B.d k ∘ cellBoundary3Sphere

abbrev descPath (C : BPairCertificate B first second χd χa ud vd ua va) :
    ℝ → CellBoundary 3 := cellBoundary3Sphere.symm ∘ χd.e.symm ∘ descCurve C

theorem descSheet_range (B : BSystem T i) (k : Fin (Bc.raw.Bhandles i).three) :
    range (descSheet B k) = range (B.d k) := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨cellBoundary3Sphere v, rfl⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨w, rfl⟩ := cellBoundary3Sphere.surjective v
    exact ⟨w, rfl⟩

theorem descPath_read (C : BPairCertificate B first second χd χa ud vd ua va) :
    descSheet B k ∘ descPath C = sheetRead (B.d k) χd ∘ descCurve C := by
  funext t
  change B.d k (cellBoundary3Sphere (cellBoundary3Sphere.symm (χd.e.symm (descCurve C t)))) = _
  rw [cellBoundary3Sphere.apply_symm_apply]
  rfl

variable {rev : Bool} {G : ActualGerms C rev}

theorem signed_corner_edges (N : ActualCorner C rev G) :
    letI := (T.Nsmooth i 7).charts
    ∀ t ∈ ball (0 : ℝ) N.model.radius,
      N.model.chart ((t : ℂ), 0) = descSheet B k (descPath C (seamTime rev t)) ∧
      N.model.chart (0, (t : ℂ)) = sheetRead (B.a j) χa (ascCurve C (seamTime rev t)) := by
  letI := (T.Nsmooth i 7).charts
  intro t ht
  have htC : (t : ℂ) ∈ ball (0 : ℂ) N.model.radius := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real] using ht
  constructor
  · rw [N.model.desc_axis _ htC]
    change B.d k (nativeRead χd C.descending.curve rev (t : ℂ)) =
      (descSheet B k ∘ descPath C) (seamTime rev t)
    rw [descPath_read]
    cases rev <;> simp [nativeRead, sourceMap, outward, seamTime, sheetRead]
  · rw [N.model.asc_axis _ htC]
    change B.a j (nativeRead χa C.ascending.curve (!rev) (t : ℂ)) = _
    cases rev <;> simp [nativeRead, sourceMap, outward, seamTime, sheetRead, ascCurve]

abbrev ActualNativeCorner (N : ActualCorner C rev G) (ra : ℝ) :=
  letI := (T.Nsmooth i 7).charts
  NativeCorner N.model.chart N.model.radius (descSheet B k) (sheetRead (B.a j) χa) ra
    (descPath C) (ascCurve C) rev

/-- The selected ascending disk captures its full sphere on the retained
corner room. This uses compact exclusion on the same original puncture disk. -/
theorem actual_native_corner (N : ActualCorner C rev G) {ra : ℝ} (hra : 0 < ra)
    (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) ra) :
    Nonempty (ActualNativeCorner N ra) := by
  letI := (T.Nsmooth i 7).charts
  obtain ⟨V, _, Va⟩ := sheetRoom_exists (B.a j) χa (original_ascending_embedding B j).injective
    hra hRa isOpen_univ (subset_univ _)
  have ht : seamTime rev 0 ∈ trim 0 := by
    cases rev <;> simp [trim, seamTime]
  have hcenter : N.model.chart (0 : Four) ∈ V := by
    have h := (signed_corner_edges N 0 (mem_ball_self N.model.radius_pos)).2
    have hEq : N.model.chart (0 : Four) =
        sheetRead (B.a j) χa (ascCurve C (seamTime rev 0)) := h
    rw [hEq]
    exact Va.trace_in_room ⟨_,ht,rfl⟩
  have h₀ := mem_ball_self (x := (0 : ℂ)) N.model.radius_pos
  have hc := N.model.chart.contMDiffOn.continuousOn.continuousAt
    (N.model.chart.open_source.mem_nhds (N.model.square_mem 0 h₀ 0 h₀))
  obtain ⟨b, hb, hbV⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (Va.open_room.mem_nhds hcenter))
  obtain ⟨ε, hε, hεr, _, hs⟩ := N.selected_sheets C
  let r := min (min b ε) (1/8 : ℝ)
  have hr : 0 < r := lt_min (lt_min hb hε) (by norm_num)
  have hrb : r ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have hre : r ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hrr : r ≤ N.model.radius := hre.trans hεr
  refine ⟨nativeCornerOfPolydisk N.model.chart hr (min_le_right _ _) hrr ?_ ?_ ?_ ?_⟩
  · intro z hz
    exact N.model.square_mem z.1 (ball_subset_ball hrr hz.1) z.2 (ball_subset_ball hrr hz.2)
  · intro z hz
    have hV := hbV (show z ∈ ball (0 : Four) b from
      max_lt ((mem_ball.mp hz.1).trans_le hrb) ((mem_ball.mp hz.2).trans_le hrb))
    have hS := hs z.1 (ball_subset_ball hre hz.1) z.2 (ball_subset_ball hre hz.2)
    exact ⟨(descSheet_range B k ▸ hS.1), (Va.captures_closed _ hV).symm.trans hS.2⟩
  · exact fun t ht => (signed_corner_edges N t (ball_subset_ball hrr ht)).1.symm
  · exact fun t ht => (signed_corner_edges N t (ball_subset_ball hrr ht)).2.symm

end Poincare4D.H3.OriginalNativeLens
