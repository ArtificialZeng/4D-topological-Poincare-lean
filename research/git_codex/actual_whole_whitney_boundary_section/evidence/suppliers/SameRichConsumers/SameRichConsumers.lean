import SameRichGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.SameRichCollarGenericDisk
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge ActualImmersionSelfPairs
open ActualFiniteTripleExclusion OriginalRawGenericWhitneyFilling
open NormalTubeParallelTransversality ActualWhitneyCircle ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set Plane}

/-- Four whole-map plus six open-edge native comparisons for this SAME beta.
Each conjunct contains values and native derivatives/ranges in both models. -/
def TenSameBetaIdentities (B : ProtectedGenericDisk W.collar F N) : Prop :=
  SameBetaOn B (E.edges.F.C₀.map ∘ sourceCornerHomeoZero.symm) (zeroPatch E.edges.F.width) ∧
  SameBetaOn B (E.edges.F.C₁.map ∘ sourceCornerHomeoOne.symm) (onePatch E.edges.F.width) ∧
  SameBetaOn B (E.edges.lower.map ∘ lowerRibbonSource.symm) (lowerPatch E.edges.width E.edges.F.width) ∧
  SameBetaOn B (E.edges.upper.map ∘ upperRibbonSource.symm) (upperPatch E.edges.width E.edges.F.width) ∧
  SameBetaOn B ((joinExtension E.edges.F.zeroLower (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) (lowerRibbonSource '' edgeZeroOpen E.edges.width E.edges.F.width) ∧
  SameBetaOn B ((extendOpen (normalRibbonStrip E.edges.F.P.width) (fun z=>(E.edges.F.P.map z).val) (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) (lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width) ∧
  SameBetaOn B ((joinExtension E.edges.F.oneLower (A.arcs.leftExtension 0)) ∘ lowerRibbonSource.symm) (lowerRibbonSource '' edgeOneOpen E.edges.width E.edges.F.width) ∧
  SameBetaOn B ((joinExtension E.edges.F.zeroUpper (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) (upperRibbonSource '' edgeZeroOpen E.edges.width E.edges.F.width) ∧
  SameBetaOn B ((extendOpen (normalRibbonStrip E.edges.F.V.width) (fun z=>(E.edges.F.V.map z).val) (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) (upperRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width) ∧
  SameBetaOn B ((joinExtension E.edges.F.oneUpper (A.arcs.leftExtension 0)) ∘ upperRibbonSource.symm) (upperRibbonSource '' edgeOneOpen E.edges.width E.edges.F.width)

theorem same_beta_ten_identities (B : ProtectedGenericDisk W.collar F N) :
    TenSameBetaIdentities B :=
  ⟨same_beta_zero B,
   same_beta_one B,
   same_beta_lower B,
   same_beta_upper B,
   same_beta_lower_zero B,
   same_beta_lower_middle B,
   same_beta_lower_one B,
   same_beta_upper_zero B,
   same_beta_upper_middle B,
   same_beta_upper_one B⟩

/-- Exact frozen raw proposition: no inserted filling, immersion, genericity,
protected injection, framing or successful collar is a new premise. -/
theorem exact_original_raw_target : sameRichCollarGenericDiskTarget :=
  sameRichCollarGenericDiskTarget_holds

/-- Expanded ORIGINAL-input consumer, additionally delivering the final beta's
native sheet-line/normal geometry and all ten native open comparisons. -/
theorem expanded_original_same_beta_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (D : C(ClosedDisk,X)),
    (∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) →
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      RichBoundaryGeometry W ∧ ∃ e : Lens ≃ₜ ClosedDisk,
      BoundaryComparison e ∧ ∃ F : C(Lens,X),
      (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
      (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) ∧
      ∃ N : Set Plane, IsOpen N ∧ frontier lens⊆N ∧ N⊆W.collar.neighborhood ∧
      (∀ z : Lens, z.val∈N → F z=W.collar.map z.val) ∧
      ∃ B : ProtectedGenericDisk W.collar F N,
      FinalBoundaryGeometry B ∧ TenSameBetaIdentities B := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,⟨B⟩⟩ :=
    exact_original_raw_target X r s O T Q S a b A D hD
  exact ⟨γL,γR,E,W,hG,e,he,F,hFL,hFR,N,hNo,hNf,hNC,hagree,B,
    same_beta_boundary_geometry B hG,same_beta_ten_identities B⟩

/-- The finite isolated packet belongs to beta itself, with both actual pair
centers in the original source interior, rather than merely target interior. -/
theorem actual_interior_packet_consumer (B : ProtectedGenericDisk W.collar F N) :
    ∃ P : IsolatedDoublePointPacket B.beta (planeCoordinates⁻¹'lens),
      ∀ i : P.representatives,
        i.val.val.1∈interior (planeCoordinates⁻¹'lens) ∧
        i.val.val.2∈interior (planeCoordinates⁻¹'lens) :=
  ⟨B.points,B.centers_interior⟩

/-- All three original-source preimages of one image include an equal pair. -/
theorem no_three_preimages_consumer (B : ProtectedGenericDisk W.collar F N) :
    ∀ x∈planeCoordinates⁻¹'lens, ∀ y∈planeCoordinates⁻¹'lens,
      ∀ z∈planeCoordinates⁻¹'lens, B.beta x=B.beta y → B.beta x=B.beta z →
      x=y ∨ x=z ∨ y=z :=
  no_three_preimages_of_empty_selfTriples B.beta _ B.no_triples

end Poincare4D.SameRichCollarGenericDisk
