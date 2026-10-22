import MatchedEdges

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality PrescribedLocalCornerPatch
open ActualTransverseSphereCornerChart SmoothSignedWhitneyBoundaries
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

private theorem join_axis_mem_regular {p : X} (C : ActualCornerChart O T Q S a b p)
    {r' : ℝ} {last : Bool} {η : ℝ} {O' : Opens X}
    {T' : NormalSphereProduct r' ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O'}
    {a' : NormalBall r'} {γ : ℝ→CellBoundary 3} {u v : E2}
    {P : IntervalBridgeRibbon O' T' a' γ u v} {hw : η≤P.width}
    {K : Plane→X} {params : Plane→Plane} {f : ℝ→E2} {ν : E2}
    (J : ActualTubeJoin last η O' T' a' γ P hw K params f ν) (d : X)
    {t : ℝ} (ht : cornerTime last t∈Ioo (-η) η)
    (hr : Injective (mfderiv planeModel (𝓡∂ 4) (joinExtension J d) (0,t)))
    (hC : joinExtension J d (0,t)∈C.chart.source) :
    (0,t)∈regularJoinOpen J d := by
  obtain ⟨V,hVo,hxV,hVU,hVr⟩ := regular_neighborhood_in_actual_chart O T Q S a b C
    (joinExtension J d) (joinOpen J).isOpen (join_extension_smooth J d) (join_axis_in J ht) hC hr
  change (0,t)∈interior ((joinOpen J:Set Plane)∩{z | Injective (mfderiv planeModel (𝓡∂ 4) (joinExtension J d) z)})
  exact mem_interior.mpr ⟨V,fun z hz=>⟨hVU hz,hVr z hz⟩,hVo,hxV⟩

/-- The actual rank equations now give genuine OPEN regular neighborhoods
of all FOUR local edge intervals, using the SAME original corner charts. -/
theorem four_join_axes_in_regular_domains (A : TubeArcData O T Q S a b)
    {γL γR : ℝ→CellBoundary 3} (F : FourCornerJoins O T Q S a b A γL γR)
    (hreg : allFourJoinAxesRegular O T Q S a b A F) :
    (∀ t,t∈Ioo (-F.width) F.width → (0,t)∈regularJoinOpen F.zeroLower (A.arcs.leftExtension 0)) ∧
    (∀ t,t∈Ioo (-F.width) F.width → (0,t)∈regularJoinOpen F.zeroUpper (A.arcs.leftExtension 0)) ∧
    (∀ t,1-t∈Ioo (-F.width) F.width → (0,t)∈regularJoinOpen F.oneLower (A.arcs.leftExtension 0)) ∧
    (∀ t,1-t∈Ioo (-F.width) F.width → (0,t)∈regularJoinOpen F.oneUpper (A.arcs.leftExtension 0)) := by
  have hz {t : ℝ} (ht : t∈Ioo (-F.width) F.width) : t∈Ioo (-2*F.C₀.radius) (2*F.C₀.radius) := by
    constructor <;> linarith [ht.1,ht.2,F.width_zero,F.C₀.width_le_radius,F.C₀.radius_pos]
  have ho {t : ℝ} (ht : 1-t∈Ioo (-F.width) F.width) : 1-t∈Ioo (-2*F.C₁.radius) (2*F.C₁.radius) := by
    constructor <;> linarith [ht.1,ht.2,F.width_one,F.C₁.width_le_radius,F.C₁.radius_pos]
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    apply join_axis_mem_regular O T Q S a b F.C₀.chart F.zeroLower _ ht (hreg.1 t ht)
    rw [join_extension_edge F.zeroLower _ ht,F.left_arc]
    exact (F.C₀.patch.curves_source t (hz ht)).1
  · intro t ht
    apply join_axis_mem_regular O T Q S a b F.C₀.chart F.zeroUpper _ ht (hreg.2.1 t ht)
    rw [join_extension_edge F.zeroUpper _ ht,F.right_arc]
    exact (F.C₀.patch.curves_source t (hz ht)).2
  · intro t ht
    apply join_axis_mem_regular O T Q S a b F.C₁.chart F.oneLower _ ht (hreg.2.2.1 t ht)
    rw [join_extension_edge F.oneLower _ ht,F.left_arc]
    have H := (F.C₁.patch.curves_source (1-t) (ho ht)).1
    change A.arcs.leftExtension (1-(1-t))∈F.C₁.chart.chart.source at H
    rwa [show (1:ℝ)-(1-t)=t by ring] at H
  · intro t ht
    apply join_axis_mem_regular O T Q S a b F.C₁.chart F.oneUpper _ ht (hreg.2.2.2 t ht)
    rw [join_extension_edge F.oneUpper _ ht,F.right_arc]
    have H := (F.C₁.patch.curves_source (1-t) (ho ht)).2
    change A.arcs.rightExtension (1-(1-t))∈F.C₁.chart.chart.source at H
    rwa [show (1:ℝ)-(1-t)=t by ring] at H

/-- Uniform source strip about a closed trim wider than each coefficient
transition. This provides open overlap room in both actual plateaus. -/
def FourRegularStrips (A : TubeArcData O T Q S a b)
    {γL γR : ℝ→CellBoundary 3} (F : FourCornerJoins O T Q S a b A γL γR) : Prop :=
  ∃ δ : ℝ,0<δ ∧ δ≤F.width/128 ∧
    ∀ σ t,|σ|<δ → t∈Icc (F.width/32) (3*F.width/4) →
      (σ,t)∈regularJoinOpen F.zeroLower (A.arcs.leftExtension 0) ∧
      (σ,t)∈regularJoinOpen F.zeroUpper (A.arcs.leftExtension 0) ∧
      (σ,1-t)∈regularJoinOpen F.oneLower (A.arcs.leftExtension 0) ∧
      (σ,1-t)∈regularJoinOpen F.oneUpper (A.arcs.leftExtension 0)

theorem four_actual_uniform_regular_strips (A : TubeArcData O T Q S a b)
    {γL γR : ℝ→CellBoundary 3} (F : FourCornerJoins O T Q S a b A γL γR)
    (hreg : allFourJoinAxesRegular O T Q S a b A F) : FourRegularStrips O T Q S a b A F := by
  obtain ⟨h0L,h0U,h1L,h1U⟩ := four_join_axes_in_regular_domains O T Q S a b A F hreg
  have hzero {t : ℝ} (ht : t∈Icc (F.width/32) (3*F.width/4)) : t∈Ioo (-F.width) F.width := by
    constructor <;> linarith [ht.1,ht.2,F.width_pos]
  have hone {t : ℝ} (ht : t∈Icc (1-3*F.width/4) (1-F.width/32)) : 1-t∈Ioo (-F.width) F.width := by
    constructor <;> linarith [ht.1,ht.2,F.width_pos]
  obtain ⟨d0L,hd0L,H0L⟩ := compact_axis_strip _ (regularJoinOpen F.zeroLower _).isOpen
    (F.width/32) (3*F.width/4) (fun t ht=>h0L t (hzero ht))
  obtain ⟨d0U,hd0U,H0U⟩ := compact_axis_strip _ (regularJoinOpen F.zeroUpper _).isOpen
    (F.width/32) (3*F.width/4) (fun t ht=>h0U t (hzero ht))
  obtain ⟨d1L,hd1L,H1L⟩ := compact_axis_strip _ (regularJoinOpen F.oneLower _).isOpen
    (1-3*F.width/4) (1-F.width/32) (fun t ht=>h1L t (hone ht))
  obtain ⟨d1U,hd1U,H1U⟩ := compact_axis_strip _ (regularJoinOpen F.oneUpper _).isOpen
    (1-3*F.width/4) (1-F.width/32) (fun t ht=>h1U t (hone ht))
  let δ := min (F.width/128) (min d0L (min d0U (min d1L d1U)))
  have hδ : 0<δ := lt_min (div_pos F.width_pos (by norm_num)) (lt_min hd0L (lt_min hd0U (lt_min hd1L hd1U)))
  have hd0L' : δ≤d0L := (min_le_right _ _).trans (min_le_left _ _)
  have hd0U' : δ≤d0U := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd1L' : δ≤d1L := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hd1U' : δ≤d1U := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨δ,hδ,min_le_left _ _,?_⟩
  intro σ t hσ ht
  have hrev : 1-t∈Icc (1-3*F.width/4) (1-F.width/32) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  exact ⟨H0L σ t (hσ.trans_le hd0L') ht,H0U σ t (hσ.trans_le hd0U') ht,
    H1L σ (1-t) (hσ.trans_le hd1L') hrev,H1U σ (1-t) (hσ.trans_le hd1U') hrev⟩

/-- Actual original-network consumer with all four constructed blends,
proved edge rank AND ONE positive regular strip width for all four joins. -/
theorem retained_network_uniform_regular_joins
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
      allFourJoinAxesRegular O T Q S a b A F ∧ FourRegularStrips O T Q S a b A F := by
  obtain ⟨F,hreg⟩ := retained_network_four_actual_regular_joins O T Q S a b L R hf hg hfactual hgactual i j A hL hR
  exact ⟨F,hreg,four_actual_uniform_regular_strips O T Q S a b A F hreg⟩

end Poincare4D.ActualMatchedWhitneyCollar
