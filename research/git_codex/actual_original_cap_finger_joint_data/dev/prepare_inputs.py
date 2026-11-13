from pathlib import Path
r=Path(__file__).resolve().parent.parent
head=(r/'dev/header.txt').read_text().replace('import InitialStateAssemblyTarget','import OriginalJointDataTarget\nimport ProtectedMidpointTarget')
extra='''open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

/-- Exact external preparation needed by the retained D producer, on one sphere/cap. -/
structure PairPreparation
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g : ℂ → X) (R : ℝ) (z₀ : ℂ) where
  ι : Type
  S : CellBoundary 3 → X
  s₀ : CellBoundary 3
  E : ι ≃ expandedSphereHits S g R
  i : ι
  j : ι
  oX : DifferentialGeometry.ManifoldOrientation JFour X 4
  μ : ℤ
  mark : S s₀ = g z₀
  radius_pos : 0 < R
  sphere_smooth : ContMDiff SphereModel JFour ∞ S
  cap_smooth : ContMDiff IPlane JFour ∞ g
  sphere_rank : ∀ z, Injective (mfderiv SphereModel JFour S z)
  sphere_interior : ∀ z, JFour.IsInteriorPoint (S z)
  cap_rank : ∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)
  cap_interior : ∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)
  sphere_finite : (spherePairs S).Finite
  cap_finite : (doublePointImages g (closedBall (0 : ℂ) R)).Finite
  matched : matchedCircleWithBothThickeningsForPairProperty S g R E i j
  sign : μ = 1 ∨ μ = -1
  sign_i : ∀ v w, positiveFrame (E i).val.1 v w →
    orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2 (E i).property v w = -μ
  sign_j : ∀ v w, positiveFrame (E j).val.1 v w →
    orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2 (E j).property v w = μ

/-- R1 preparation on the SAME original witness; no D, C, exit or R2 is assumed. -/
structure OriginalPairInputs (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) where
  F : ℂ → ieSet T (T.children 1 w).1
  g : ℂ → ieSet T (T.children 1 w).1
  witness : OriginalImmersionWitness T hT w F g
  preparation :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    PairPreparation (ieSet T (T.children 1 w).1) g
      ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))
      (originalDiskGluing T w (originalHit T w) : ℂ)

/-- DESIGN-OPEN R1: compatible original signed pair preparation. -/
def originalPairPreparationTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    Nonempty (OriginalPairInputs T hT w)

/-- D and C together with retained SAME-D midpoint membership. -/
structure SelectedCorrection
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {g : ℂ → X} {R : ℝ} {z₀ : ℂ} (P : PairPreparation X g R z₀) where
  D : ProtectedOriginalSignedBoundaryData P.S g R P.E P.i P.j
  C : CorrectedOriginalWhitneyData D
  exit : initialExitPacket D

/-- Supplied by the enhanced D producer followed by correction on that SAME D. -/
def selectedCorrectionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g : ℂ → X) (R : ℝ) (z₀ : ℂ) (P : PairPreparation X g R z₀),
    Nonempty (SelectedCorrection P)
'''
(r/'source/JointPreparationTarget.lean').write_text(head+extra+'\nend Poincare4D.ActualOriginalCapFingerJointData\n')
