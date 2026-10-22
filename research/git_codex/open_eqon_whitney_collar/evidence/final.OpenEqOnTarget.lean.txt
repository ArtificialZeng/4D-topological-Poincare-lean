import WholeMatchedCollar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.OpenEqOnWhitneyCollar
open ActualMatchedWhitneyCollar
open SmoothSignedWhitneyBoundaries
abbrev Plane := WholeWhitneyCollar.Plane
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality ActualMorseSphereNormalFraming
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

/-- Exact three open subsets of the original complete-edge domain. -/
def edgeZeroOpen (δ η : ℝ) : Set Plane := (edgeRibbonDomain δ η : Set Plane)∩{z | z.2<3*η/4}
def edgeMiddleOpen (δ η : ℝ) : Set Plane := (edgeRibbonDomain δ η : Set Plane)∩{z | z.2∈Ioo (η/2) (1-η/2)}
def edgeOneOpen (δ η : ℝ) : Set Plane := (edgeRibbonDomain δ η : Set Plane)∩{z | 1-3*η/4<z.2}

/-- Open identities of this same selected edge, with its actual three inputs. -/
structure EdgeOpenIdentities {r η δ : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ→CellBoundary 3}
    {K₀ K₁ : Plane→X} {params₀ params₁ : Plane→Plane}
    (E : CompleteEdgeRibbon η δ O T a γ K₀ K₁ params₀ params₁)
    (H₀ HM H₁ : Plane→X) : Prop where
  zero : EqOn E.map H₀ (edgeZeroOpen δ η)
  middle : EqOn E.map HM (edgeMiddleOpen δ η)
  one : EqOn E.map H₁ (edgeOneOpen δ η)

set_option linter.unusedVariables false in
/-- CP1: exactly the old raw inputs; equality witnesses are outputs. -/
def openEdgeTarget : Prop :=
  ∀ {r : ℝ} {η δ : ℝ} (hη : 0<η) (hsmall : η≤1/12)
    (hδ : 0<δ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (a : NormalBall r) (γ : ℝ→CellBoundary 3) {u v : E2}
    (P : IntervalBridgeRibbon O T a γ u v) (hw : η≤P.width) (hδP : δ≤P.width)
    {K₀ K₁ : Plane→X} {params₀ params₁ : Plane→Plane} {f₀ f₁ : ℝ→E2} {ν₀ ν₁ : E2}
    (J₀ : ActualTubeJoin false η O T a γ P hw K₀ params₀ f₀ ν₀)
    (J₁ : ActualTubeJoin true η O T a γ P hw K₁ params₁ f₁ ν₁)
    (d : X)
    (hstrip : ∀ σ t,|σ|<δ → t∈Icc (η/32) (3*η/4) →
      (σ,t)∈regularJoinOpen J₀ d ∧ (σ,1-t)∈regularJoinOpen J₁ d),
    ∃ E : CompleteEdgeRibbon η δ O T a γ K₀ K₁ params₀ params₁,
      EdgeOpenIdentities E (joinExtension J₀ d)
        (extendOpen (normalRibbonStrip P.width) (fun z=>(P.map z).val) d) (joinExtension J₁ d)

variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The old selected four joins and two edges, now retaining both open pastes. -/
structure OpenTwoMatchedEdges (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3) where
  edges : TwoMatchedEdges O T Q S a b A γL γR
  lower_open : EdgeOpenIdentities edges.lower
    (joinExtension edges.F.zeroLower (A.arcs.leftExtension 0))
    (extendOpen (normalRibbonStrip edges.F.P.width) (fun z=>(edges.F.P.map z).val) (A.arcs.leftExtension 0))
    (joinExtension edges.F.oneLower (A.arcs.leftExtension 0))
  upper_open : EdgeOpenIdentities edges.upper
    (joinExtension edges.F.zeroUpper (A.arcs.leftExtension 0))
    (extendOpen (normalRibbonStrip edges.F.V.width) (fun z=>(edges.F.V.map z).val) (A.arcs.leftExtension 0))
    (joinExtension edges.F.oneUpper (A.arcs.leftExtension 0))

/-- The SAME collar map and SAME selected edge/corner maps on their open patches. -/
structure OpenWholeCollar {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) where
  collar : WholeCollar O T Q S a b A
  neighborhood_eq : collar.neighborhood=wholePatch E.edges.width E.edges.F.width
  zero : EqOn collar.map (E.edges.F.C₀.map ∘ sourceCornerHomeoZero.symm) (zeroPatch E.edges.F.width)
  one : EqOn collar.map (E.edges.F.C₁.map ∘ sourceCornerHomeoOne.symm) (onePatch E.edges.F.width)
  lower : EqOn collar.map (E.edges.lower.map ∘ lowerRibbonSource.symm) (lowerPatch E.edges.width E.edges.F.width)
  upper : EqOn collar.map (E.edges.upper.map ∘ upperRibbonSource.symm) (upperPatch E.edges.width E.edges.F.width)

/-- CP2: original raw retained networks and A, with no successful edge/collar/rank input. -/
def openWholeCollarTarget : Prop :=
  ∀ {Idx Jdx : Type} {f g : C(CleanSphereArcs.SphereTwo,X)}
    {e : Idx⊕Idx→X} {d : Jdx⊕Jdx→X}
    (L : LiftedSheetNetwork (J:=𝓡∂ 4) Idx f e)
    (R : LiftedSheetNetwork (J:=𝓡∂ 4) Jdx g d),
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f → ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g →
    (∀ u : CleanSphereArcs.SphereTwo,f u=normalSlice O T a (cellBoundary3Sphere.symm u)) →
    (∀ u : CleanSphereArcs.SphereTwo,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    ∀ (i : Idx) (j : Jdx) (A : TubeArcData O T Q S a b),
      A.arcs.leftExtension=L.network.extension i →
      A.arcs.rightExtension=R.network.extension j →
      ∃ E : OpenTwoMatchedEdges O T Q S a b A
        (cellBoundary3Sphere.symm ∘ L.source i) (cellBoundary3Sphere.symm ∘ R.source j),
        Nonempty (OpenWholeCollar O T Q S a b E)

end Poincare4D.OpenEqOnWhitneyCollar
