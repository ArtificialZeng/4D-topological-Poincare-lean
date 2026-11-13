from pathlib import Path
r=Path(__file__).resolve().parent.parent;b=r.parent
p=b/'actual_native_whitney_signed_boundary_protected_room/source/NativeWhitneySignedBoundaryProtectedRoomTarget.lean'
s=p.read_text();pre=s[:s.index('/-- One retained')]
pre=pre.replace('namespace Poincare4D.ActualNativeWhitneySignedBoundaryProtectedRoom','namespace Poincare4D.ActualOriginalCapFingerJointData\nopen ActualNativeWhitneySignedBoundaryProtectedRoom\nopen ActualOriginalCapFingerInitialState (initialExitPacket)')
raw=s[s.index('def nativeWhitneySignedBoundaryProtectedRoomTarget'):s.index('\nend Poincare4D.')]
raw=raw.replace('nativeWhitneySignedBoundaryProtectedRoomTarget','protectedMidpointTarget').replace('Nonempty (ProtectedOriginalSignedBoundaryData S g R E i j)','∃ D : ProtectedOriginalSignedBoundaryData S g R E i j, initialExitPacket D')
(r/'source/ProtectedMidpointTarget.lean').write_text('import NativeWhitneySignedBoundaryProtectedRoomTarget\nimport InitialResidualTarget\n'+pre[pre.index('noncomputable section'):]+raw+'\nend Poincare4D.ActualOriginalCapFingerJointData\n')
s=(b/'actual_native_whitney_signed_boundary_protected_room/source/NativeWhitneySignedBoundaryProtectedRoomCore.lean').read_text()
s=s.replace('import NativeWhitneySignedBoundaryProtectedRoomLiteral','import ProtectedMidpointTarget')
s=s.replace('namespace Poincare4D.ActualNativeWhitneySignedBoundaryProtectedRoom','namespace Poincare4D.ActualOriginalCapFingerJointData\nopen ActualNativeWhitneySignedBoundaryProtectedRoom\nopen ActualOriginalCapFingerInitialState (initialExitPacket)')
s=s.replace('nativeWhitneySignedBoundaryProtectedRoomTarget_holds','protectedMidpointTarget_holds').replace('    nativeWhitneySignedBoundaryProtectedRoomTarget := by','    protectedMidpointTarget := by')
s=s.replace('  exact ⟨{\n    toOriginalSignedBoundaryFromPairData','  refine ⟨{\n    toOriginalSignedBoundaryFromPairData')
s=s.replace('    extensionIff := hExt }⟩','    extensionIff := hExt }, ?_⟩\n  exact hΔinside (1/2) ⟨by norm_num, by norm_num⟩')
s=s.replace('end Poincare4D.ActualNativeWhitneySignedBoundaryProtectedRoom','end Poincare4D.ActualOriginalCapFingerJointData')
s='-- Adapted from NativeWhitneySignedBoundaryProtectedRoomCore, c30465dff423ffed34bea8743dcce8410e316bc7.\n-- The original same-witness construction is retained; its discarded hΔinside is exported.\n'+s
(r/'dev/probe/ProtectedMidpointCore.lean').write_text(s)
