from pathlib import Path
root=Path(__file__).resolve().parent.parent
parent=Path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_pair_exterior_open/source/PairExteriorOpen.lean').read_text()
ns='namespace Poincare4D.ActualPairExteriorOpenProof'
start=parent.index('noncomputable section')
stop=parent.index('set_option maxHeartbeats 8000000 in',parent.index(ns))
prefix=parent[start:stop].replace(ns,'namespace Poincare4D.ActualPairExteriorReplacementProof')
prefix=prefix.replace('open Poincare4D.ActualPairBoxChartProof (pairBoxChartTarget_holds)','open Poincare4D.ActualPairExteriorOpenProof (pairExteriorOpenTarget_holds)')
a=parent.index('  intro P _ _ _ _ U')
b=parent.index('  -- the lower block PRODUCED',a)
proof=parent[a:b].replace('pairBoxChartTarget_holds A₀','pairExteriorOpenTarget_holds A₀')
proof=proof.replace("  -- ONE call of my proved BOX-CHART theorem: the SAME telescope, the sibling LB-2 conjunct, the universal chart",'  -- ONE call of the proved X1 consumer, retaining all original witnesses.')
proof=proof.replace('  -- the GIVEN-`Ψ` branch: the SAME `M`, `Mres`, `Φψ`, `G` (here `Gc`), and the universal BOX chart `hbox`','  -- Keep the original given-isotopy branch and its exact placed maps.')
proof+='''  obtain ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hZlow, hext, hcptZ, hendsZ,
    hlevZ, hfront, hI2, hI3, hI23, hcpt, ΨZ, hZl, hZ2, hZ3, hJ, hX1⟩ := hbox hone hgap
  refine ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hZlow, hext, hcptZ, hendsZ,
    hlevZ, hfront, hI2, hI3, hI23, hcpt, ΨZ, hZl, hZ2, hZ3, hJ, fun hsingle3 => ?_⟩
  obtain ⟨hEZ,hcov,hopen⟩ := hX1 hsingle3
  refine ⟨hEZ,hcov,hopen,?_⟩
  apply ActualPairExteriorReplacement.extend_placedCP3 _ ΨZ Ψlow _ ?_ hcpt ?_ hopen hJ
  · intro x hx
    rcases hx with (⟨z,rfl⟩ | ⟨q,rfl⟩) | ⟨q,rfl⟩
    · exact (Φψ _).property
    · exact (Φψ _).property
    · exact (Φψ _).property
  · rintro x ⟨z,rfl⟩
    exact Or.inl (Or.inl ⟨z,rfl⟩)
'''
text='import PairReplacementCore\nimport PairReplacementTarget\nimport PairReplacementRawType\nimport PairExteriorOpen\n'+prefix+'''/-- Actual X2 on the original sublevel, consuming one original X1 call. -/
theorem pairReplacementTarget_holds :
    ActualPairExteriorReplacementNext.pairReplacementTarget := by
'''+proof+'''
theorem pairReplacement_raw : ActualPairExteriorReplacementNext.pairReplacementRawTarget :=
  pairReplacementTarget_holds
#print axioms pairReplacementTarget_holds
end Poincare4D.ActualPairExteriorReplacementProof
'''
(root/'source/PairReplacementMain.lean').write_text(text)
print('Actual original main generated, one X1 producer call, no new success hypothesis')
