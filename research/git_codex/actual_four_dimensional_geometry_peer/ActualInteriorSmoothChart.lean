import ActualBoundarySmoothCharts
import SliceAmbientSmoothChart

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open DifferentialGeometry.Manifold.RegularLevel DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The original native INTERIOR regular point supplies a retained genuine
ambient slice. The reference pointwise IFT applies at this one interior
point; the whole original W remains a manifold WITH boundary. -/
theorem exists_actual_interior_smooth_level_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ) (w : FullLevel U g c)
    (hi : nativeModel.IsInteriorPoint w.val) (hr : ¬IsCriticalPointAt nativeModel g w.val) :
    Nonempty (AmbientSmoothLevelChart nativeModel (fun x => g x=c) (actualEnds U) w) := by
  let Ψ : CappedCylinder (U : Set P) → ℝ := fun x => g x-c
  let dg : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    mfderiv nativeModel 𝓘(ℝ,ℝ) g w.val
  let dc : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    mfderiv nativeModel 𝓘(ℝ,ℝ) (fun _ : CappedCylinder (U : Set P) => c) w.val
  have hdc : dc=0 := mfderiv_const
  have hd : (mfderiv nativeModel 𝓘(ℝ,ℝ) Ψ w.val :
      (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ)=dg := by
    have hh : (mfderiv nativeModel 𝓘(ℝ,ℝ) Ψ w.val :
        (Euclidean4 × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ)=dg-dc :=
      mfderiv_sub (hg.mdifferentiableAt (by simp)) mdifferentiableAt_const
    exact hh.trans ((congrArg (fun L => dg-L) hdc).trans (sub_zero _))
  have hsurj : Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ) Ψ w.val) := by
    rw [hd]
    exact real_clm_surjective dg hr
  have hdim : Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1))=
      3+1+Module.finrank ℝ ℝ := by simp [Euclidean4]
  obtain ⟨Φ,hx,hpos,hΦ⟩ := exists_sliceChart_of_pos (d := 3) hdim
    (hg.sub contMDiff_const) (contMDiff_const (I := nativeModel) (c := (1 : ℝ))) hi
    (show (0 : ℝ)<1 by norm_num) hsurj
  have hspec (x : CappedCylinder (U : Set P)) (hx : x∈Φ.source) :
      g x=c ↔ ((Φ x).2=0 ∧ (0 : ℝ)≤(Φ x).1.val 0) := by
    simpa only [Ψ,zero_le_one,and_true,sub_eq_zero] using hΦ x hx
  have hnot : ¬actualEnds U w.val := by
    change w.val∉range (bottom (U : Set P)) ∪ range (top (U : Set P))
    rw [← CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint w.val).mp hi
  have hb : (Φ w.val).1.val 0=0 ↔ actualEnds U w.val :=
    iff_of_false (hpos w.val hx).ne' hnot
  exact ⟨sliceAmbientSmoothChart (fun x => g x=c) (actualEnds U) Φ 0 le_rfl hspec w hx hb⟩

end Poincare4D.ActualRegularMiddleLevelSmooth
