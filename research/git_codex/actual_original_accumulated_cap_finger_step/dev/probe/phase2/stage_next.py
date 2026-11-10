from pathlib import Path
import sys,re
r=Path(__file__).resolve().parents[3];which=sys.argv[1]
raw=(r/'source/OriginalAccumulatedCapFingerStepTarget.lean').read_text();head=raw[raw.index('noncomputable section'):raw.index('/-- Data only')]
end='\nend Poincare4D.ActualOriginalAccumulatedCapFingerStep\n'
intro='''  intro T hT w v jt
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R K z₀ Qt F g hFg ι S s₀ E i j D C β₀ t₀ d hS hMark hHistory
    hTime hExitBall hExitUnique s hState p y hSelected
'''
args='T hT w F g hFg ι S s₀ E i j D C β₀ t₀ hS hMark hHistory hTime hExitBall hExitUnique s hState p y hSelected'
if which=='Core':
 s='import CapFingerWindow\nimport CapFingerFinish\n\n'+head+'''theorem originalAccumulatedCapFingerStepTarget_holds : originalAccumulatedCapFingerStepTarget := by
  classical
'''+intro+'  obtain ⟨win,hWin⟩ := cap_finger_original_window '+args+'\n  exact cap_finger_original_finish '+args+' win hWin\n'+end
 name='CapFingerCore'
elif which=='Main':
 s='''import CapFingerCore
import OriginalAccumulatedCapFingerStepLiteral

namespace Poincare4D.ActualOriginalAccumulatedCapFingerStep

theorem exact_raw_original_accumulated_cap_finger_step : originalAccumulatedCapFingerStepFullLiteralTarget :=
  originalAccumulatedCapFingerStep_full_literal_iff.mp originalAccumulatedCapFingerStepTarget_holds
'''+end
 name='CapFingerMain'
elif which=='Walk':
 s=(r.parent/'lead_review_cap_finger_step/dev/probe/ReviewInduction.lean').read_text().replace('Poincare4D.CapStepReview','Poincare4D.ActualOriginalAccumulatedCapFingerStep.FiniteIteration')
 s='-- Adapted with attribution from the independent reviewer ReviewInduction.lean (phase-1 review).\n'+s
 name='CapFingerFiniteWalk'
elif which=='Iteration':
 s='''import OriginalAccumulatedCapFingerIterationTarget
import CapFingerFiniteWalk

'''+head+'''theorem originalAccumulatedCapFingerIterationTarget_holds : originalAccumulatedCapFingerIterationTarget := by
  classical
  intro hStep T hT w v jt
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R K z₀ Qt F g hFg ι S s₀ E i j D C β₀ t₀ d hS hMark hHistory
    hTime hExitBall hExitUnique s n hs hn
  let V := capFingerStateRead (ieSet T v) (OriginalImmersionWitness T hT w F) g β₀ d R S Qt
  let M := fun c : CapFingerState (ieSet T v) =>
    {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ c.β q.1 = c.f q.2}
  let M₀ := {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧ β₀ q.1 = g q.2}
  let Edge := fun (a b : CapFingerState (ieSet T v)) (q : ℂ × ℂ) =>
    capFingerStepRead (ieSet T v) g R S Qt a b q.1 q.2
      (planeCoordinates.symm (upper t₀)) (D.Δ t₀)
  have ledger : ∀ c, V c → c.Removed ⊆ M₀ ∧ M c = M₀ \\ c.Removed := by
    intro c hc
    obtain ⟨sFw,sO,sOC,sSupport,sOff,sSmooth,sRank,sInt,sColl,sValues,sGCap,sGSphere,
      sGFront,sPC,sPB,sFG,sRm,sRmFin,sLedger,sRoom,sSQt,sAPFin,sAIFin,sPairEq,sImgEq,
      sPD,sID,sContain,sTriples,sTrans⟩ := hc
    exact ⟨sRm,sLedger⟩
  have fin : ∀ c, V c → (M c).Finite := by
    intro c hc
    rw [(ledger c hc).2]
    exact hHistory.2.2.1.subset sdiff_subset
  have step : ∀ c, V c → ∀ q ∈ M c, ∃ c', V c' ∧ Edge c c' q ∧
      (M c').ncard + 1 = (M c).ncard := by
    intro c hc q hq
    exact hStep T hT w F g hFg ι S s₀ E i j D C β₀ t₀
      hS hMark hHistory hTime hExitBall hExitUnique c hc q.1 q.2 hq
  obtain ⟨states,hzero,hvalid,hedges,hempty,hremoved⟩ :=
    FiniteIteration.finite_walk V M (fun c => c.Removed) M₀ Edge fin ledger step n s hs hn
  refine ⟨states,hzero,hvalid,?_,hempty,hremoved⟩
  intro k hk
  obtain ⟨q,hq,he,hcount⟩ := hedges k hk
  exact ⟨q.1,q.2,hq,he,hcount⟩
'''+end
 name='CapFingerIteration'
else:raise ValueError(which)
# Keep each destructuring shallow to avoid the recorded RCases substitution blowup.
pat=re.compile(r'(?m)^( +)obtain ⟨([^⟨⟩]+)⟩ :=')
for idx,m in reversed(list(enumerate(list(pat.finditer(s))))):
 ind=m.group(1);ns=[n.strip() for n in m.group(2).replace('\n','').split(',')]
 if len(ns)<=6:continue
 rest=s[m.end():];nxt=re.search(r'\n'+re.escape(ind)+r'\S',rest);endpos=m.end()+nxt.start()+1 if nxt else len(s)
 rhs=s[m.end():endpos].strip();tail=f'hParts{idx}';new=ind+f'have {tail} := '+rhs+'\n';pos=0;ng=0
 while len(ns)-pos>5:
  nt=f'hParts{idx}_{ng}';new+=ind+'obtain ⟨'+','.join(ns[pos:pos+5]+[nt])+'⟩ := '+tail+'\n';pos+=5;ng+=1;tail=nt
 rem=ns[pos:];new+=ind+('obtain ⟨'+','.join(rem)+'⟩ := '+tail if len(rem)>1 else 'have '+rem[0]+' := '+tail)+'\n';s=s[:m.start()]+new+s[endpos:]
(r/'dev/probe'/(name+'.lean')).write_text(s)
print(name)
