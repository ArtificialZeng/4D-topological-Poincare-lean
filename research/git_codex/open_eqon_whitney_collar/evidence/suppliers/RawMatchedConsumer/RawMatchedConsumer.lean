import ActualJoinRank
import IntervalCornerRank

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality PrescribedLocalCornerPatch
open PrescribedCornerImmersion SmoothSignedWhitneyBoundaries
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

private theorem corner_coordinate_data {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A) (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hA0 : A 0=p) (hB0 : B 0=p) :
    ((C.chart.chart (B 0)).1=0 ∧
      HasDerivAt (fun σ=>(C.chart.chart (B σ)).1) (cornerLowerNormal O T Q S a b C) 0) ∧
    ((C.chart.chart (A 0)).2=0 ∧
      HasDerivAt (fun σ=>(C.chart.chart (A σ)).2) (cornerUpperNormal O T Q S a b C) 0) := by
  have h0 : (0:ℝ)∈Ioo (-2*C.radius) (2*C.radius) := by constructor <;> linarith [C.radius_pos]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [hB0,C.chart.center_eq]; rfl
  · exact (chart_curve_differentiableAt O T Q S a b C.chart B hB 0 (C.patch.curves_source 0 h0).2).fst.hasFDerivAt.hasDerivAt
  · rw [hA0,C.chart.center_eq]; rfl
  · exact (chart_curve_differentiableAt O T Q S a b C.chart A hA 0 (C.patch.curves_source 0 h0).1).snd.hasFDerivAt.hasDerivAt

/-- All four constructed joins have injective actual ambient differential
at EVERY local edge point, in particular on each closed transition trim.
The extension is used only to express derivatives in the original plane. -/
def allFourJoinAxesRegular (A : TubeArcData O T Q S a b)
    {γL γR : ℝ→CellBoundary 3} (F : FourCornerJoins O T Q S a b A γL γR) : Prop :=
  (∀ t,t∈Ioo (-F.width) F.width → Injective (mfderiv planeModel (𝓡∂ 4)
    (joinExtension F.zeroLower (A.arcs.leftExtension 0)) (0,t))) ∧
  (∀ t,t∈Ioo (-F.width) F.width → Injective (mfderiv planeModel (𝓡∂ 4)
    (joinExtension F.zeroUpper (A.arcs.leftExtension 0)) (0,t))) ∧
  (∀ t,1-t∈Ioo (-F.width) F.width → Injective (mfderiv planeModel (𝓡∂ 4)
    (joinExtension F.oneLower (A.arcs.leftExtension 0)) (0,t))) ∧
  (∀ t,1-t∈Ioo (-F.width) F.width → Injective (mfderiv planeModel (𝓡∂ 4)
    (joinExtension F.oneUpper (A.arcs.leftExtension 0)) (0,t)))

theorem four_actual_join_axes_regular (A : TubeArcData O T Q S a b)
    {γL γR : ℝ→CellBoundary 3} (F : FourCornerJoins O T Q S a b A γL γR)
    (hLr : ∀ t,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t))
    (hRr : ∀ t,Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t)) :
    allFourJoinAxesRegular O T Q S a b A F := by
  have h0 := corner_coordinate_data O T Q S a b F.C₀ A.arcs.left_smooth A.arcs.right_smooth
    A.left_zero (A.right_zero.trans A.meet₀.symm)
  have hsL : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t=>A.arcs.leftExtension (1-t)) :=
    A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id)
  have hsR : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t=>A.arcs.rightExtension (1-t)) :=
    A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id)
  have h1 := corner_coordinate_data O T Q S a b F.C₁ hsL hsR
    (by simpa only [sub_zero] using A.left_one)
    (by simpa only [sub_zero] using A.right_one.trans A.meet₁.symm)
  have hv0 := corner_normal_velocities O T Q S a b F.C₀ A.arcs.left_smooth A.arcs.right_smooth
    A.left_sheet A.right_sheet hLr hRr
  have hv1 := corner_normal_velocities O T Q S a b F.C₁ hsL hsR
    (fun t=>A.left_sheet (1-t)) (fun t=>A.right_sheet (1-t))
    (curve_reverse_regular _ A.arcs.left_smooth hLr) (curve_reverse_regular _ A.arcs.right_smooth hRr)
  have heL : (fun t=>normalSlice O T a (γL t))=A.arcs.leftExtension := funext F.left_arc
  have heR : (fun t=>normalSlice Q S b (γR t))=A.arcs.rightExtension := funext F.right_arc
  have hl (t : ℝ) : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun q=>normalSlice O T a (γL q)) t 1≠0 := by
    rw [heL]
    exact curve_velocity_ne_zero _ hLr t
  have hr (t : ℝ) : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun q=>normalSlice Q S b (γR q)) t 1≠0 := by
    rw [heR]
    exact curve_velocity_ne_zero _ hRr t
  exact ⟨fun t ht=>actual_join_axis_rank F.zeroLower _ h0.1.2 h0.1.1 hv0.1 ht (hl t),
    fun t ht=>actual_join_axis_rank F.zeroUpper _ h0.2.2 h0.2.1 hv0.2 ht (hr t),
    fun t ht=>actual_join_axis_rank F.oneLower _ h1.1.2 h1.1.1 hv1.1 ht (hl t),
    fun t ht=>actual_join_axis_rank F.oneUpper _ h1.2.2 h1.2.1 hv1.2 ht (hr t)⟩

/-- All FOUR actual local axes are regular from the original corner
immersions themselves. This uses no global extension regularity. -/
theorem four_actual_join_axes_regular_local (A : TubeArcData O T Q S a b)
    {γL γR : ℝ→CellBoundary 3} (F : FourCornerJoins O T Q S a b A γL γR) :
    allFourJoinAxesRegular O T Q S a b A F := by
  have h0 := corner_coordinate_data O T Q S a b F.C₀ A.arcs.left_smooth A.arcs.right_smooth
    A.left_zero (A.right_zero.trans A.meet₀.symm)
  have hsL : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t=>A.arcs.leftExtension (1-t)) :=
    A.arcs.left_smooth.comp (contMDiff_const.sub contMDiff_id)
  have hsR : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t=>A.arcs.rightExtension (1-t)) :=
    A.arcs.right_smooth.comp (contMDiff_const.sub contMDiff_id)
  have h1 := corner_coordinate_data O T Q S a b F.C₁ hsL hsR
    (by simpa only [sub_zero] using A.left_one)
    (by simpa only [sub_zero] using A.right_one.trans A.meet₁.symm)
  have hv0 := corner_normal_velocities_at_zero O T Q S a b F.C₀ A.arcs.left_smooth A.arcs.right_smooth
    A.left_sheet A.right_sheet
  have hv1 := corner_normal_velocities_at_zero O T Q S a b F.C₁ hsL hsR
    (fun t=>A.left_sheet (1-t)) (fun t=>A.right_sheet (1-t))
  have hz {t : ℝ} (ht : t∈Ioo (-F.width) F.width) : |t|<F.C₀.radius := by
    rw [abs_lt]; constructor <;> linarith [ht.1,ht.2,F.width_zero,F.C₀.width_le_radius,F.C₀.radius_pos]
  have ho {t : ℝ} (ht : 1-t∈Ioo (-F.width) F.width) : |1-t|<F.C₁.radius := by
    rw [abs_lt]; constructor <;> linarith [ht.1,ht.2,F.width_one,F.C₁.width_le_radius,F.C₁.radius_pos]
  have heL : (fun t=>normalSlice O T a (γL t))=A.arcs.leftExtension := funext F.left_arc
  have heR : (fun t=>normalSlice Q S b (γR t))=A.arcs.rightExtension := funext F.right_arc
  have hr0 {t : ℝ} (ht : t∈Ioo (-F.width) F.width) := corner_curves_regular_local O T Q S a b F.C₀ (hz ht)
  have hr1 {t : ℝ} (ht : 1-t∈Ioo (-F.width) F.width) :
      Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t) ∧
      Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t) := by
    have H := corner_curves_regular_local O T Q S a b F.C₁ (ho ht)
    constructor
    · have Hr := RawIntervalCorner.curve_reverse_regular_at
        (fun q=>A.arcs.leftExtension (1-q)) hsL t H.1
      have he : (fun x=>A.arcs.leftExtension (1-(1-x)))=A.arcs.leftExtension := by
        funext x; congr 1; ring
      change Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun x=>A.arcs.leftExtension (1-(1-x))) t) at Hr
      rwa [he] at Hr
    · have Hr := RawIntervalCorner.curve_reverse_regular_at
        (fun q=>A.arcs.rightExtension (1-q)) hsR t H.2
      have he : (fun x=>A.arcs.rightExtension (1-(1-x)))=A.arcs.rightExtension := by
        funext x; congr 1; ring
      change Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun x=>A.arcs.rightExtension (1-(1-x))) t) at Hr
      rwa [he] at Hr
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    apply actual_join_axis_rank F.zeroLower _ h0.1.2 h0.1.1 hv0.1 ht
    rw [heL]; exact RawIntervalCorner.velocity_ne_zero_at _ t (hr0 ht).1
  · intro t ht
    apply actual_join_axis_rank F.zeroUpper _ h0.2.2 h0.2.1 hv0.2 ht
    rw [heR]; exact RawIntervalCorner.velocity_ne_zero_at _ t (hr0 ht).2
  · intro t ht
    apply actual_join_axis_rank F.oneLower _ h1.1.2 h1.1.1 hv1.1 ht
    rw [heL]; exact RawIntervalCorner.velocity_ne_zero_at _ t (hr1 ht).1
  · intro t ht
    apply actual_join_axis_rank F.oneUpper _ h1.2.2 h1.2.1 hv1.2 ht
    rw [heR]; exact RawIntervalCorner.velocity_ne_zero_at _ t (hr1 ht).2

/-- Exact raw retained original-network consumer. Both construction of the
four actual blends AND their actual edge rank are internal proofs. This
still makes no whole-neighbourhood/glued-collar assertion. -/
theorem retained_network_four_actual_regular_joins
    {Idx Jdx : Type} {f g : C(CleanSphereArcs.SphereTwo,X)}
    {e : Idx⊕Idx→X} {d : Jdx⊕Jdx→X}
    (L : LiftedSheetNetwork (J:=𝓡∂ 4) Idx f e)
    (R : LiftedSheetNetwork (J:=𝓡∂ 4) Jdx g d)
    (hf : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f)
    (hg : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g)
    (hfactual : ∀ u : CleanSphereArcs.SphereTwo,f u=normalSlice O T a (cellBoundary3Sphere.symm u))
    (hgactual : ∀ u : CleanSphereArcs.SphereTwo,g u=normalSlice Q S b (cellBoundary3Sphere.symm u))
    (i : Idx) (j : Jdx) (A : TubeArcData O T Q S a b)
    (hL : A.arcs.leftExtension=L.network.extension i)
    (hR : A.arcs.rightExtension=R.network.extension j) :
    ∃ F : FourCornerJoins O T Q S a b A
      (cellBoundary3Sphere.symm ∘ L.source i) (cellBoundary3Sphere.symm ∘ R.source j),
      allFourJoinAxesRegular O T Q S a b A F := by
  obtain ⟨F⟩ := retained_network_four_actual_joins O T Q S a b L R hf hg hfactual hgactual i j A hL hR
  refine ⟨F,four_actual_join_axes_regular O T Q S a b A F ?_ ?_⟩
  · rw [hL]; exact L.network.regular i
  · rw [hR]; exact R.network.regular j

end Poincare4D.ActualMatchedWhitneyCollar
