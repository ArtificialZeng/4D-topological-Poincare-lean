import ActualJoins

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality PrescribedLocalCornerPatch
open SmoothSignedWhitneyBoundaries
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The four actual constructed joins, with ONE real positive source width,
the SAME old corner maps, SAME original tube ribbons and SAME old arcs.
No rank on the new blended maps is included until it is proved. -/
structure FourCornerJoins (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3) where
  C₀ : CornerPiece O T Q S a b (normalSlice O T a A.u₀)
    A.arcs.leftExtension A.arcs.rightExtension cornerSourceZero
  C₁ : CornerPiece O T Q S a b (normalSlice O T a A.u₁)
    (fun t=>A.arcs.leftExtension (1-t)) (fun t=>A.arcs.rightExtension (1-t)) cornerSourceOne
  P : IntervalBridgeRibbon O T a γL (cornerLowerNormal O T Q S a b C₀) (cornerLowerNormal O T Q S a b C₁)
  V : IntervalBridgeRibbon Q S b γR (cornerUpperNormal O T Q S a b C₀) (cornerUpperNormal O T Q S a b C₁)
  left_arc : ∀ t,normalSlice O T a (γL t)=A.arcs.leftExtension t
  right_arc : ∀ t,normalSlice Q S b (γR t)=A.arcs.rightExtension t
  width : ℝ
  width_pos : 0<width
  width_small : width≤1/12
  width_zero : width≤C₀.width/4
  width_one : width≤C₁.width/4
  width_left : width≤P.width
  width_right : width≤V.width
  zeroLower : ActualTubeJoin false width O T a γL P width_left C₀.map (lowerJoinParameters false)
    (fun σ=>(C₀.chart.chart (A.arcs.rightExtension σ)).1) (cornerLowerNormal O T Q S a b C₀)
  zeroUpper : ActualTubeJoin false width Q S b γR V width_right C₀.map (upperJoinParameters false)
    (fun σ=>(C₀.chart.chart (A.arcs.leftExtension σ)).2) (cornerUpperNormal O T Q S a b C₀)
  oneLower : ActualTubeJoin true width O T a γL P width_left C₁.map (lowerJoinParameters true)
    (fun σ=>(C₁.chart.chart (A.arcs.rightExtension (1-σ))).1) (cornerLowerNormal O T Q S a b C₁)
  oneUpper : ActualTubeJoin true width Q S b γR V width_right C₁.map (upperJoinParameters true)
    (fun σ=>(C₁.chart.chart (A.arcs.leftExtension (1-σ))).2) (cornerUpperNormal O T Q S a b C₁)

/-- Raw original retained-network consumer: this ACTUALLY applies the full
interpolation to all FOUR actual joins. No joined map, overlap, normal
bridge or desired collar is supplied. -/
theorem retained_network_four_actual_joins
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
    Nonempty (FourCornerJoins O T Q S a b A
      (cellBoundary3Sphere.symm ∘ L.source i) (cellBoundary3Sphere.symm ∘ R.source j)) := by
  obtain ⟨C₀,C₁,P₀,V₀,hPe,hVe⟩ := retained_network_actual_corner_ribbons O T Q S a b L R hf hg hfactual hgactual i j A hL hR
  let P := IntervalBridgeRibbon.ofGlobal P₀
  let V := IntervalBridgeRibbon.ofGlobal V₀
  let η := min (C₀.width/4) (min (C₁.width/4) (min P.width (min V.width (1/12))))
  have hη : 0<η := lt_min (div_pos C₀.width_pos (by norm_num))
    (lt_min (div_pos C₁.width_pos (by norm_num)) (lt_min P.width_pos (lt_min V.width_pos (by norm_num))))
  have h0 : η≤C₀.width/4 := min_le_left _ _
  have h1 : η≤C₁.width/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hP : η≤P.width := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hV : η≤V.width := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hs : η≤1/12 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hleft (t : ℝ) : normalSlice O T a (cellBoundary3Sphere.symm (L.source i t))=A.arcs.leftExtension t :=
    (P.edge t).symm.trans (hPe t)
  have hright (t : ℝ) : normalSlice Q S b (cellBoundary3Sphere.symm (R.source j t))=A.arcs.rightExtension t :=
    (V.edge t).symm.trans (hVe t)
  obtain ⟨⟨J0L⟩,⟨J0U⟩⟩ := actual_two_joins_at_corner O T Q S a b C₀ false hη h0 hs P V hP hV
    rfl rfl (fun t=>(hleft t).symm) (fun t=>(hright t).symm)
  have hrev (t : ℝ) : 1-cornerTime true t=t := by dsimp [cornerTime]; ring
  obtain ⟨⟨J1L⟩,⟨J1U⟩⟩ := actual_two_joins_at_corner O T Q S a b C₁ true hη h1 hs P V hP hV
    rfl rfl (fun t=>by rw [hrev]; exact (hleft t).symm)
      (fun t=>by rw [hrev]; exact (hright t).symm)
  exact ⟨⟨C₀,C₁,P,V,hleft,hright,η,hη,hs,h0,h1,hP,hV,J0L,J0U,J1L,J1U⟩⟩

end Poincare4D.ActualMatchedWhitneyCollar
