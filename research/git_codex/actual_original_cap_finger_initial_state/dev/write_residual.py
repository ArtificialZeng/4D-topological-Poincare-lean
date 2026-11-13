from pathlib import Path
r=Path(__file__).resolve().parent.parent
header=(r/'dev/header.txt').read_text()
body='''
/-- DESIGN-OPEN: the continuous sphere and original mark on the fixed tuple. -/
def initialMarkPacket {X : Type} [TopologicalSpace X]
    (S : CellBoundary 3 → X) (s₀ : CellBoundary 3) (g : ℂ → X) (z₀ : ℂ) : Prop :=
  Continuous S ∧ S s₀ = g z₀

/-- DESIGN-OPEN: complete historical mixed/sphere position for the SAME d and g. -/
def initialMixedPacket
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g d : ℂ → X) (R : ℝ) (S : CellBoundary 3 → X) : Prop :=
  let K := closedBall (0 : ℂ) R
  let M₀ := {a : ℂ × ℂ | a.1 ∈ interior complexLens ∧ a.2 ∈ K ∧ d a.1 = g a.2}
  M₀.Finite ∧
  (∀ z ∈ interior complexLens, ∀ x ∈ K, d z = g x →
    x ∈ ball (0 : ℂ) R ∧
    (∀ x' ∈ K, g x' = g x → x' = x) ∧
    (∀ z' ∈ complexLens, d z' = d z → z' = z)) ∧
  (∀ z ∈ interior complexLens, ∀ x ∈ K, ∀ h : g x = d z,
    IsCompl (mfderiv IPlane JFour d z).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g x)).range)) ∧
  {z : ℂ | z ∈ interior complexLens ∧ d z ∈ range S}.Finite ∧
  Disjoint (d '' interior complexLens) (range S ∩ (g '' K))

/-- DESIGN-OPEN: source membership at the SAME D and fixed midpoint. -/
def initialExitPacket
    {X ι : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {E : ι ≃ expandedSphereHits S g R} {i j : ι}
    (D : ProtectedOriginalSignedBoundaryData S g R E i j) : Prop :=
  D.Δ (1/2) ∈ ball (0 : ℂ) R
'''
(r/'source/InitialResidualTarget.lean').write_text('import InitialEmptyTarget\n\n'+header+body+'\nend Poincare4D.ActualOriginalCapFingerInitialState\n')
old=(r.parent/'actual_original_accumulated_cap_finger_step/source/OriginalAccumulatedCapFingerIterationTarget.lean').read_text()
opens=old[old.index('open FiniteBranching'):old.index('/--')]
raw=old[old.index('def originalAccumulatedCapFingerIterationTarget'):old.index('\nend Poincare4D.ActualOriginalAccumulatedCapFingerStep')]
raw=raw.replace('originalAccumulatedCapFingerIterationTarget','initialStateAssemblyTarget').replace('  originalAccumulatedCapFingerStepTarget →\n','')
raw=raw.replace('(C : CorrectedOriginalWhitneyData D) (β₀ : ℂ → ieSet T v) (t₀ : ℝ),','(C : CorrectedOriginalWhitneyData D),')
a=raw.index('    Continuous S →')
b=raw.index('    ∃ states',a)
raw=raw[:a]+'''    let s := emptyInitialState g d
    let n := ({q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ d q.1 = g q.2}).ncard
    initialMarkPacket S s₀ g z₀ →
    initialMixedPacket (ieSet T v) g d R S →
    initialExitPacket D →
'''+raw[b:]
raw=raw.replace('g β₀ d R','g d d R').replace('upper t₀','upper (1/2)').replace('D.Δ t₀','D.Δ (1/2)').replace('β₀ q.1','d q.1')
(r/'source/InitialStateAssemblyTarget.lean').write_text('import InitialResidualTarget\nimport OriginalAccumulatedCapFingerIterationTarget\n\n'+header+opens+'''\n/-- Conditional original application, with exactly the three named residual packet hypotheses.
The entire original joint tuple remains fixed input data. -/\n'''+raw+'\nend Poincare4D.ActualOriginalCapFingerInitialState\n')
