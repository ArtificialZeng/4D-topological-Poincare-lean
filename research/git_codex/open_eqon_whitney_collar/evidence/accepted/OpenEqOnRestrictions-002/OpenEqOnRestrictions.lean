import OpenEqOnWhole

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.OpenEqOnWhitneyCollar
open ActualMatchedWhitneyCollar
open SmoothSignedWhitneyBoundaries
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality ActualMorseSphereNormalFraming
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] in
/-- Transport a retained edge identity to the SAME whole map through its source homeomorphism. -/
theorem eqOn_ribbon_transport {e : Plane≃ₜPlane} {D U : Set Plane} (hsub : U⊆D)
    {H f g : Plane→X} (hH : EqOn H (f ∘ e.symm) (e '' D)) (he : EqOn f g U) :
    EqOn H (g ∘ e.symm) (e '' U) := by
  rintro w ⟨z,hz,rfl⟩
  have hp := hH ⟨z,hsub hz,rfl⟩
  simp only [Function.comp_apply,e.symm_apply_apply] at hp ⊢
  exact hp.trans (he hz)

theorem ribbon_edge_images_isOpen (e : Plane≃ₜPlane) (δ η : ℝ) :
    IsOpen (e '' edgeZeroOpen δ η) ∧ IsOpen (e '' edgeMiddleOpen δ η) ∧ IsOpen (e '' edgeOneOpen δ η) :=
  ⟨e.isOpenMap _ (edgeZeroOpen_isOpen δ η),e.isOpenMap _ (edgeMiddleOpen_isOpen δ η),
    e.isOpenMap _ (edgeOneOpen_isOpen δ η)⟩

theorem ribbon_edge_images_cover (e : Plane≃ₜPlane) {δ η : ℝ} (hη : 0<η) :
    e '' (edgeRibbonDomain δ η : Set Plane) =
      (e '' edgeZeroOpen δ η∪e '' edgeMiddleOpen δ η)∪e '' edgeOneOpen δ η := by
  rw [edgeOpen_cover hη,image_union,image_union]

variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

theorem OpenWholeCollar.lower_zero (W : OpenWholeCollar O T Q S a b E) :
    EqOn W.collar.map ((joinExtension E.edges.F.zeroLower (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm)
      (lowerRibbonSource '' edgeZeroOpen E.edges.width E.edges.F.width) :=
  eqOn_ribbon_transport (fun _ hz=>hz.1) W.lower E.lower_open.zero

theorem OpenWholeCollar.mfderiv_lower_zero (W : OpenWholeCollar O T Q S a b E)
    {z : Plane} (hz : z∈lowerRibbonSource '' edgeZeroOpen E.edges.width E.edges.F.width) :
    mfderiv planeModel (𝓡∂ 4) W.collar.map z=
      mfderiv planeModel (𝓡∂ 4) ((joinExtension E.edges.F.zeroLower (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) z :=
  mfderiv_eq_of_open_eqOn (lowerRibbonSource.isOpenMap _ (edgeZeroOpen_isOpen _ _)) W.lower_zero hz

theorem OpenWholeCollar.lower_middle (W : OpenWholeCollar O T Q S a b E) :
    EqOn W.collar.map ((extendOpen (normalRibbonStrip E.edges.F.P.width) (fun z=>(E.edges.F.P.map z).val) (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm)
      (lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width) :=
  eqOn_ribbon_transport (fun _ hz=>hz.1) W.lower E.lower_open.middle

theorem OpenWholeCollar.mfderiv_lower_middle (W : OpenWholeCollar O T Q S a b E)
    {z : Plane} (hz : z∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width) :
    mfderiv planeModel (𝓡∂ 4) W.collar.map z=
      mfderiv planeModel (𝓡∂ 4) ((extendOpen (normalRibbonStrip E.edges.F.P.width) (fun z=>(E.edges.F.P.map z).val) (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) z :=
  mfderiv_eq_of_open_eqOn (lowerRibbonSource.isOpenMap _ (edgeMiddleOpen_isOpen _ _)) W.lower_middle hz

theorem OpenWholeCollar.lower_one (W : OpenWholeCollar O T Q S a b E) :
    EqOn W.collar.map ((joinExtension E.edges.F.oneLower (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm)
      (lowerRibbonSource '' edgeOneOpen E.edges.width E.edges.F.width) :=
  eqOn_ribbon_transport (fun _ hz=>hz.1) W.lower E.lower_open.one

theorem OpenWholeCollar.mfderiv_lower_one (W : OpenWholeCollar O T Q S a b E)
    {z : Plane} (hz : z∈lowerRibbonSource '' edgeOneOpen E.edges.width E.edges.F.width) :
    mfderiv planeModel (𝓡∂ 4) W.collar.map z=
      mfderiv planeModel (𝓡∂ 4) ((joinExtension E.edges.F.oneLower (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) z :=
  mfderiv_eq_of_open_eqOn (lowerRibbonSource.isOpenMap _ (edgeOneOpen_isOpen _ _)) W.lower_one hz

theorem OpenWholeCollar.upper_zero (W : OpenWholeCollar O T Q S a b E) :
    EqOn W.collar.map ((joinExtension E.edges.F.zeroUpper (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm)
      (upperRibbonSource '' edgeZeroOpen E.edges.width E.edges.F.width) :=
  eqOn_ribbon_transport (fun _ hz=>hz.1) W.upper E.upper_open.zero

theorem OpenWholeCollar.mfderiv_upper_zero (W : OpenWholeCollar O T Q S a b E)
    {z : Plane} (hz : z∈upperRibbonSource '' edgeZeroOpen E.edges.width E.edges.F.width) :
    mfderiv planeModel (𝓡∂ 4) W.collar.map z=
      mfderiv planeModel (𝓡∂ 4) ((joinExtension E.edges.F.zeroUpper (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) z :=
  mfderiv_eq_of_open_eqOn (upperRibbonSource.isOpenMap _ (edgeZeroOpen_isOpen _ _)) W.upper_zero hz

theorem OpenWholeCollar.upper_middle (W : OpenWholeCollar O T Q S a b E) :
    EqOn W.collar.map ((extendOpen (normalRibbonStrip E.edges.F.V.width) (fun z=>(E.edges.F.V.map z).val) (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm)
      (upperRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width) :=
  eqOn_ribbon_transport (fun _ hz=>hz.1) W.upper E.upper_open.middle

theorem OpenWholeCollar.mfderiv_upper_middle (W : OpenWholeCollar O T Q S a b E)
    {z : Plane} (hz : z∈upperRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width) :
    mfderiv planeModel (𝓡∂ 4) W.collar.map z=
      mfderiv planeModel (𝓡∂ 4) ((extendOpen (normalRibbonStrip E.edges.F.V.width) (fun z=>(E.edges.F.V.map z).val) (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) z :=
  mfderiv_eq_of_open_eqOn (upperRibbonSource.isOpenMap _ (edgeMiddleOpen_isOpen _ _)) W.upper_middle hz

theorem OpenWholeCollar.upper_one (W : OpenWholeCollar O T Q S a b E) :
    EqOn W.collar.map ((joinExtension E.edges.F.oneUpper (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm)
      (upperRibbonSource '' edgeOneOpen E.edges.width E.edges.F.width) :=
  eqOn_ribbon_transport (fun _ hz=>hz.1) W.upper E.upper_open.one

theorem OpenWholeCollar.mfderiv_upper_one (W : OpenWholeCollar O T Q S a b E)
    {z : Plane} (hz : z∈upperRibbonSource '' edgeOneOpen E.edges.width E.edges.F.width) :
    mfderiv planeModel (𝓡∂ 4) W.collar.map z=
      mfderiv planeModel (𝓡∂ 4) ((joinExtension E.edges.F.oneUpper (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) z :=
  mfderiv_eq_of_open_eqOn (upperRibbonSource.isOpenMap _ (edgeOneOpen_isOpen _ _)) W.upper_one hz

end Poincare4D.OpenEqOnWhitneyCollar
