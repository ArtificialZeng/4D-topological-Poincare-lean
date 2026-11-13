from pathlib import Path
r=Path(__file__).resolve().parent.parent
head=(r/'dev/header.txt').read_text()
head=head.replace('import InitialStateAssemblyTarget','import JointPreparationTarget\nimport ProtectedMidpointCore\nimport NativeWhitneyTwistCorrectPrescribedMain')
core='''
open ActualNativeWhitneyTwistCorrectPrescribed (nativeWhitneyTwistCorrectPrescribedTarget_holds)

theorem selectedCorrectionTarget_holds : selectedCorrectionTarget := by
  intro X _ _ _ _ g R z₀ P
  obtain ⟨D,hExit⟩ := protectedMidpointTarget_holds X P.ι P.oX P.S g R P.E P.i P.j P.μ
    P.radius_pos P.sphere_smooth P.cap_smooth P.sphere_rank P.sphere_interior
    P.cap_rank P.cap_interior P.sphere_finite P.cap_finite P.matched P.sign P.sign_i P.sign_j
  obtain ⟨C⟩ := nativeWhitneyTwistCorrectPrescribedTarget_holds X P.ι P.S g R P.E P.i P.j D
  exact ⟨⟨D,C,hExit⟩⟩

/-- ONE fixed correction selected from the proved same-D producer. -/
def selectedCorrection
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g : ℂ → X) (R : ℝ) (z₀ : ℂ) (P : PairPreparation X g R z₀) : SelectedCorrection P :=
  Classical.choice (selectedCorrectionTarget_holds X g R z₀ P)

/-- ONE fixed original tuple from the explicit R1 preparation hypothesis. -/
def originalSelectedInputs (hPrep : originalPairPreparationTarget)
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) :
    OriginalPairInputs T hT w := Classical.choice (hPrep T hT w)
'''
(r/'dev/probe/JointCorrectionCore.lean').write_text(head+core+'\nend Poincare4D.ActualOriginalCapFingerJointData\n')
head=(r/'dev/header.txt').read_text().replace('import InitialStateAssemblyTarget','import JointCorrectionCore')
res='''
/-- DESIGN-OPEN R2, literally on the SAME selected original tuple, D and C.
No arbitrary new generic lens or replacement C is permitted. -/
def originalSelectedMixedPacket (hPrep : originalPairPreparationTarget) : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    let A := originalSelectedInputs hPrep T hT w
    let Z := selectedCorrection (ieSet T v) A.g R z₀ A.preparation
    initialMixedPacket (ieSet T v) A.g (lowerTwistActualDisk Z.D.β Z.C.Ψ Z.C.δ Z.C.m) R A.preparation.S
'''
(r/'source/JointMixedTarget.lean').write_text(head+res+'\nend Poincare4D.ActualOriginalCapFingerJointData\n')
head=(r/'dev/header.txt').read_text().replace('import InitialStateAssemblyTarget','import JointMixedTarget')
joint='''
/-- Conditional on the two frozen residuals; R3 has been supplied internally. -/
theorem originalJointDataTarget_holds (hPrep : originalPairPreparationTarget)
    (hMixed : originalSelectedMixedPacket hPrep) : originalJointDataTarget := by
  intro T hT w v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R z₀
  let A := originalSelectedInputs hPrep T hT w
  let P := A.preparation
  let Z := selectedCorrection (ieSet T v) A.g R z₀ P
  refine ⟨A.F,A.g,A.witness,P.ι,P.S,P.s₀,P.E,P.i,P.j,Z.D,Z.C,
    ⟨P.sphere_smooth.continuous,P.mark⟩,?_,Z.exit⟩
  exact hMixed T hT w
'''
(r/'dev/probe/JointDataCore.lean').write_text(head+joint+'\nend Poincare4D.ActualOriginalCapFingerJointData\n')
head=(r/'dev/header.txt').read_text().replace('import InitialStateAssemblyTarget','import JointDataCore\nimport InitialStateAssembly')
iteration='''
/-- Requested name; the two residual hypotheses remain explicit, so this is conditional. -/
theorem originalCapFingerIteration_unconditional (hPrep : originalPairPreparationTarget)
    (hMixed : originalSelectedMixedPacket hPrep) : originalCapFingerIterationTarget := by
  intro T hT w v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R K Qt z₀
  obtain ⟨F,g,hFg,ι,S,s₀,E,i,j,D,C,hMark,hPosition,hExit⟩ :=
    originalJointDataTarget_holds hPrep hMixed T hT w
  refine ⟨F,g,hFg,ι,S,s₀,E,i,j,D,C,hMark,hPosition,hExit,?_⟩
  exact initialStateAssemblyTarget_holds T hT w F g hFg ι S s₀ E i j D C
    hMark hPosition hExit
'''
(r/'dev/probe/JointDataIteration.lean').write_text(head+iteration+'\nend Poincare4D.ActualOriginalCapFingerJointData\n')
