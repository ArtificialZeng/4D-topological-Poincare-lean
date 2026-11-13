from pathlib import Path
import json,hashlib,subprocess
r=Path(__file__).resolve().parent.parent;b=r.parent
mods=[('actual_original_immersion_cap_pair','OriginalImmersionCapPairMain'),('actual_original_expanded_sphere_ledger_application','OriginalExpandedLedgerMain'),('actual_expanded_sphere_residual_ledger','ExpandedSphereResidualMain'),('actual_native_whitney_signed_boundary_protected_room','NativeWhitneySignedBoundaryProtectedRoomCore'),('actual_native_whitney_lower_twist_protected_room','NativeWhitneyLowerTwistProtectedRoomCore'),('actual_native_whitney_twist_correct_prescribed','NativeWhitneyTwistCorrectPrescribedMain'),('actual_supported_translation','SupportedTranslationMain'),('actual_finite_chart_avoiding_isotopy','FiniteChartAvoidanceMain'),('actual_original_cap_finger_initial_state','InitialStateAssembly')]
pins=[]
for scope,mod in mods:
 p=b/scope/'source'/(mod+'.lean');rel=p.relative_to(r.parents[2])
 commit=subprocess.check_output(['git','log','-1','--format=%H','--',str(p)],cwd=r.parents[2],text=True).strip()
 q=Path('/Users/zeng/Lean4D-worktrees/integration')/rel
 pins.append(dict(module=mod,source=str(p),commit=commit,sha256=hashlib.sha256(p.read_bytes()).hexdigest(),integration_same=q.exists() and q.read_bytes()==p.read_bytes()))
(r/'dev/supplier_pins.json').write_text(json.dumps(pins,indent=2)+'\n')
old=(b/'actual_original_cap_finger_initial_state/source/InitialStateAssemblyTarget.lean').read_text()
head=old[:old.index('/-- Conditional original application')]
head=head.replace('import InitialResidualTarget\nimport OriginalAccumulatedCapFingerIterationTarget','import InitialStateAssemblyTarget').replace('namespace Poincare4D.ActualOriginalCapFingerInitialState','namespace Poincare4D.ActualOriginalCapFingerJointData\nopen ActualOriginalCapFingerInitialState')
(r/'dev/header.txt').write_text(head)
raw='''/-- Exact existence of one compatible original tuple, with R1–R3 on the SAME outputs. -/
def originalJointDataTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    ∃ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g ∧
    ∃ (ι : Type) (S : CellBoundary 3 → ieSet T v) (s₀ : CellBoundary 3)
      (E : ι ≃ expandedSphereHits S g R) (i j : ι)
      (D : ProtectedOriginalSignedBoundaryData S g R E i j)
      (C : CorrectedOriginalWhitneyData D),
      initialMarkPacket S s₀ g z₀ ∧
      initialMixedPacket (ieSet T v) g (lowerTwistActualDisk D.β C.Ψ C.δ C.m) R S ∧
      initialExitPacket D
'''
# The iteration output is copied literally from the accepted assembly, at the same tuple.
concl=old[old.index('    ∃ states'):old.index('\nend Poincare4D.')]
prefix=raw[raw.index('  ∀ (T'):raw.index('      initialMarkPacket')]
prefix=prefix.replace('    let z₀ :=','    let K := closedBall (0 : ℂ) R\n    let Qt := (ieMarkedChart T v hT (T.children 1 w).2).toPartialEquiv \'\' unitTorus\n    let z₀ :=')
iteration='''\n/-- Full original trajectory; its supplier below will retain explicitly named residual hypotheses. -/
def originalCapFingerIterationTarget : Prop :=
'''+prefix+'''    let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
    let s := emptyInitialState g d
    let n := ({q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ d q.1 = g q.2}).ncard
    initialMarkPacket S s₀ g z₀ ∧ initialMixedPacket (ieSet T v) g d R S ∧ initialExitPacket D ∧
'''+concl
(r/'source/OriginalJointDataTarget.lean').write_text(head+raw+iteration+'\nend Poincare4D.ActualOriginalCapFingerJointData\n')
