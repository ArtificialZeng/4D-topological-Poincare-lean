import H3MiddleDiskAdmission
import NativeWhitneyMiddleTubeChartCore
import NativeWhitneyMiddleArcDataTarget

noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.ActualNativeWhitneyMiddleTubeChart (nativeWhitneyMiddleTubeChartTarget_holds)
open Poincare4D.ActualNativeWhitneyDiskMiddleTube (nativeWhitneyDiskMiddleTubeTarget_holds)
open Poincare4D.ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open Poincare4D.ActualOriginalResidualNormalTubes (FullDiskNormalFamily SubcoreTube)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.Section10Skeleton (Sphere2)
open Poincare4D.H3.OriginalSheetPair (NativeChart)

namespace Poincare4D.H3.OriginalMiddleEdge

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The chart is selected from the actual tube family over the original disk
read. The incidence and kernel below are expressed on the literal sheet. -/
structure SheetTube (f : C(Sphere2, X)) (χ : NativeChart) (γ : ℝ → ℂ) (δ r : ℝ)
    (V : Set X) where
  extension : DiskExtension (sheetRead f χ) r
  family : FullDiskNormalFamily extension.map (closedBall (0 : ℂ) r)
  tube : SubcoreTube family (γ '' trim δ) V
  base : Set ℂ
  open_base : IsOpen base
  base_in_disk : base ⊆ ball (0 : ℂ) r
  trace_in_base : γ '' trim δ ⊆ base
  radius : ℝ
  radius_pos : 0 < radius
  chart : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞
  source_eq : chart.source = base ×ˢ ball (0 : ℂ) radius
  family_eq : (chart : (ℂ × ℂ) → X) = family.H
  target_in_room : chart.target ⊆ V
  full_incidence : ∀ z ∈ chart.source, chart z ∈ range f ↔ z.2 = 0
  axis : ∀ z ∈ base, chart (z,0) = sheetRead f χ z ∧
    chart.symm (sheetRead f χ z) = (z,0)
  kernel : ∀ z ∈ base, ∀ v : TangentSpace JFour (sheetRead f χ z),
    (mfderiv JFour TubeModel chart.symm (sheetRead f χ z) v).2 = 0 ↔
      v ∈ LinearMap.range (mfderiv IPlane JFour (sheetRead f χ) z).toLinearMap

theorem sheetTube_exists (f : C(Sphere2, X)) (χ : NativeChart) {γ : ℝ → ℂ}
    {δ r : ℝ} {V : Set X} (L : SheetRoom f χ γ δ r V)
    (A : DiskAdmission (sheetRead f χ) r) (hδ : 0 < δ) (hhalf : δ < 1/2)
    (hγ : Continuous γ) : Nonempty (SheetTube f χ γ δ r V) := by
  obtain ⟨G⟩ := extend_disk L.radius_pos A
  let d := sheetRead f χ
  let K := γ '' trim δ
  have hjet (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      mfderiv IPlane JFour G.map z = mfderiv IPlane JFour d z :=
    (G.agrees_near_disk hz).mfderiv_eq
  have hRank : ∀ z ∈ closedBall (0 : ℂ) r, Injective (mfderiv IPlane JFour G.map z) := by
    intro z hz
    rw [hjet z hz]
    exact A.rank z hz
  have hInt : ∀ z ∈ closedBall (0 : ℂ) r, JFour.IsInteriorPoint (G.map z) := by
    intro z hz
    rw [G.agrees_on_disk hz]
    exact A.interior z hz
  have hKV : G.map '' K ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    rw [G.agrees_on_disk (ball_subset_closedBall (L.curve_in_disk hz))]
    obtain ⟨t, ht, rfl⟩ := hz
    exact L.trace_in_room ⟨t,ht,rfl⟩
  have hsame :
      (fun z : closedBall (0 : ℂ) r => G.map z.val) = fun z => d z.val :=
    funext fun z => G.agrees_on_disk z.property
  have hClosed : IsClosedEmbedding (V.restrictPreimage
      (fun z : closedBall (0 : ℂ) r => G.map z.val)) := hsame ▸ L.relative_embedding
  obtain ⟨F, D, W, ρ, hW, hKW, hWD, hρ, hρD, _, _, hMap, _, _, hSheet⟩ :=
    nativeWhitneyDiskMiddleTubeTarget_holds X G.map γ r δ V L.radius_pos hδ hhalf G.smooth
      hγ hRank hInt L.curve_in_disk L.open_room hKV hClosed
  obtain ⟨Φ, hSrc, hTgt, hΦ, hAxis, hKer⟩ :=
    nativeWhitneyMiddleTubeChartTarget_holds X G.map (closedBall (0 : ℂ) r) K W V ρ F D
      hW (fun _ hz => (hWD hz).1) hρ hρD.le
  have hTarget : Φ.target ⊆ V := by
    rw [hTgt]
    rintro _ ⟨z,hz,rfl⟩
    exact hMap hz
  have hGdisk : G.map '' closedBall (0 : ℂ) r = d '' closedBall (0 : ℂ) r := by
    apply subset_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨z,hz,(G.agrees_on_disk hz).symm⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨z,hz,G.agrees_on_disk hz⟩
  refine ⟨⟨G,F,D,W,hW,fun _ hz => (hWD hz).2,hKW,ρ,hρ,Φ,hSrc,hΦ,hTarget,?_,?_,?_⟩⟩
  · intro z hz
    have hy := hTarget (Φ.toPartialEquiv.mapsTo hz)
    rw [L.captures_closed (Φ z) hy, ← hGdisk, hΦ]
    exact hSheet z (hSrc ▸ hz)
  · intro z hz
    have hn := G.agrees_on_disk (ball_subset_closedBall (hWD hz).2)
    rw [← hn]
    exact hAxis z hz
  · intro z hz v
    have hb := ball_subset_closedBall (hWD hz).2
    rw [← G.agrees_on_disk hb, ← hjet z hb]
    exact hKer z hz v

omit [T2Space X] in
theorem SheetTube.arcChartProperty {f : C(Sphere2, X)} {χ : NativeChart} {γ : ℝ → ℂ}
    {δ r : ℝ} {V : Set X} (M : SheetTube f χ γ δ r V)
    {l u : ℝ} (hγ : ContDiff ℝ ∞ γ) (hι : Ioo l u ⊆ Icc (0 : ℝ) 1)
    (hInj : InjOn γ (Icc (0 : ℝ) 1)) (hReg : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hBase : MapsTo γ (Ioo l u) M.base) :
    nativeMiddleArcChartProperty M.chart M.base V (range f) M.radius l u M.extension.map γ
      (sheetRead f χ ∘ γ) := by
  have hEq (z : ℂ) (hz : z ∈ M.base) : M.extension.map z = sheetRead f χ z :=
    M.extension.agrees_on_disk (ball_subset_closedBall (M.base_in_disk hz))
  have hTarget (z : ℂ) (hz : z ∈ M.base) : sheetRead f χ z ∈ M.chart.target := by
    rw [← (M.axis z hz).1]
    apply M.chart.toPartialEquiv.mapsTo
    rw [M.source_eq]
    exact ⟨hz,mem_ball_self M.radius_pos⟩
  refine ⟨M.radius_pos,M.open_base,M.source_eq,M.target_in_room,M.full_incidence,
    hγ.contDiffOn,hInj.mono hι,(fun t ht => hReg t (hι ht)),?_⟩
  intro t ht
  have hz := hBase ht
  obtain ⟨haxis, hinv⟩ := M.axis (γ t) hz
  refine ⟨hz,haxis,hinv,hEq _ hz,M.open_base,M.extension.smooth,?_,hz,?_,?_⟩
  · intro z hz'
    rw [hEq z hz']
    exact ⟨χ.e.symm z,rfl⟩
  · rw [hEq _ hz]
    exact hTarget _ hz
  · rw [hEq _ hz, (M.extension.agrees_near_disk (ball_subset_closedBall
      (M.base_in_disk hz))).mfderiv_eq]
    exact M.kernel _ hz

end Poincare4D.H3.OriginalMiddleEdge
