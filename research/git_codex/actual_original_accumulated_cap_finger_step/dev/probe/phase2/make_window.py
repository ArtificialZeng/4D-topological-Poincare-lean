from pathlib import Path
r=Path(__file__).resolve().parents[3]
s=(r/'source/OriginalAccumulatedCapFingerStepTarget.lean').read_text();head=s[s.index('noncomputable section'):s.index('/-- Data only')]
outer=s.split('def originalAccumulatedCapFingerStepTarget : Prop :=\n',1)[1].split("    ∃ s' :",1)[0]
conclusion='''    ∃ win : CapFingerWindow (ieSet T v),
      capFingerWindowRead (ieSet T v) (CellBoundary 3) complexLens axis startAxis exitAxis
        (fun β O => capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F)
          g β₀ d R S Qt { s with β := β, O := O })
        g R S Qt s.β s.f s.O s.Pacc p y (planeCoordinates.symm (upper t₀)) (D.Δ t₀) win
'''
q1=(r.parent/'actual_original_accumulated_sphere_qt_matched_window/source/OriginalAccumulatedSphereQtMatchedWindowCore.lean').read_text()
names='hyBall'+q1.rsplit('  exact ⟨hyBall',1)[1].split('⟩',1)[0]
proof='''theorem cap_finger_original_window : capFingerOriginalWindowTarget := by
  classical
  intro T hT w v jt
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R K z₀ Qt F g hFg ι S s₀ E i j D C β₀ t₀ d hS hMark hHistory
    hTime hExitBall hExitUnique s hState p y hSelected
  obtain ⟨hFrontOld,hSelfOld,hMixedOld,hOldData,hOldCompl,hFeetOld,hNoTriple⟩ := hHistory
  obtain ⟨hFf,hO,hOC,hSupport,hOff,hSmooth,hRank,hInt,hCollision,hValues,hGermCap,
    hGermSphere,hGermFront,hPC,hPB,hOffCap,hRm,hRmFinite,hLedger,hWSource,hSQt,
    hAPFin,hAIFin,hAPEq,hAIEq,hAPDisj,hAIDisj,hContain,hTriples,hTrans⟩ := hState
  obtain ⟨NAMES⟩ :=
    ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowTarget_holds
      T hT w F g s.f hFg hFf ι S s₀ E i j D C β₀ s.β s.O s.Pacc s.Removed p y t₀
      hSupport hOff hSmooth hRank hCollision hFrontOld hSelfOld hMixedOld hOldData hOldCompl
      hFeetOld hNoTriple hValues hGermCap hPC hOffCap hRm hRmFinite hLedger hSelected
      hWSource hTime hExitBall hExitUnique hS hMark hSQt hO hOC hInt hGermFront hGermSphere
  obtain ⟨hγ0,hγ1,hγInj,hγSmooth,hγDeriv,hγInt,hγHeight,hγPos,hΓSmooth,hΓRank,
    hΓEmbed,hγFibre,hγStart,hγExit,hγCap,hγCapImage,hγAvoid⟩ := hArc
  obtain ⟨hArc₂,hInt₂,hTrace₂,hHistValue,hHistGerm,hFront₂,hZFix,hZImage,hWRead,
    hFrontW,hSource₂,hImage₂,hCollision₂,hLedger₂,hHit₂,hStart₂,hExit₂,hCap₂,hCapImage₂,
    hStartFibre₂,hExitFibre₂,hArcFibre₂,hArcGerm₂,hCompl₂⟩ := hTransport
  obtain ⟨c,σ,V,dLens,hc,hσSmooth,hV,hVσ,hAxisV,hσγ,hσEdge,hSide,hDSource,hDTarget,hDForward,hDInverse,
    Ψ,hΨ₀,hΨy,hΨInv,hΨTarget,hΨEq,hΨCapEq,hf₁Smooth,hf₁Read,hf₁Center,hf₁Germ,hf₁Jet,hf₁Edge,hf₁Trans,
    L,M,δM,hδM,hMT,hMStrip,hMAxis,hMThick,hMBox,hMStart,hMExit,
    a,b,Ewin,hES,hET,hEW,hEQ,hEF,hEI,hATarget,hBTarget,haCenter,hbCenter,
    haBall,hbBall,habCap,haFront,hAF,hAI,hBF,hBI,hOnly,hEAxis,hCover,haStart,hbExit,hEStrip,hLensE⟩ := hMatch
  have hNextState : capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F)
      g β₀ d R S Qt { s with β := B 1, O := s.O ∪ U } := by
    exact ⟨hFf,hO₂,hO₂C,hO₂I,hO₂Off,hB₁Smooth,hB₁Rank,hInt₂,hCollision₂,
      hHistValue 1,(fun z hz => hHistGerm 1 z (Or.inl hz)),
      (fun z hz => hHistGerm 1 z (Or.inr hz)),hFront₂,hPC,hPB,hOffCap,
      hRm,hRmFinite,hLedger₂,hSource₂,hSQt,hAPFin,hAIFin,hAPEq,hAIEq,hAPDisj,hAIDisj,
      hContain,hTriples,hTrans⟩
  refine ⟨⟨γ,U,H,B,A₂,Ewin,a,b⟩,?_⟩
  dsimp only [capFingerWindowRead]
  refine ⟨hNextState,hγ0,hγ1,hγInj,hγSmooth,hγInt,hUOpen,hUC,hUI,hB0,hBS hSmooth,hH0,
    hBOn,hBOutside,?_,?_,hA₂Safe,hET.trans hMT,hA₂Axis,hATarget,hBTarget,
    haCenter,hbCenter,haBall,hbBall,habCap,haFront,hEAxis,hCover,haStart,hbExit,?_,hOnly,hHit₂⟩
  · intro t z q hq
    apply hBFibre t z q
    rcases hq with (hq | hq) | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr (Or.inl hq))
    · exact Or.inr hq
  · intro t z hz
    apply hBGerm t z
    rcases hz with (hz | hz) | hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inr (Or.inl hz))
    · exact Or.inr hz
  · intro z hz hzE
    obtain ⟨_,u,_,huRe,_,huSource,huRead⟩ := hLensE z hz hzE
    exact ⟨u,huSource,huRe,huRead⟩
'''.replace('NAMES',names)
out='import CapFingerTypes\nimport OriginalAccumulatedCapFingerStepTarget\nimport OriginalAccumulatedSphereQtMatchedWindowCore\n\n'+head+'def capFingerOriginalWindowTarget : Prop :=\n'+outer+conclusion+'\n'+proof+'\nend Poincare4D.ActualOriginalAccumulatedCapFingerStep\n'
(r/'dev/probe/CapFingerWindow.lean').write_text(out)
