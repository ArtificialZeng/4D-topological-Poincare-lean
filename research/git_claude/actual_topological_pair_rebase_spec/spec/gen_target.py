"""Generate the T1 specification files from the FROZEN closed-gluing target (ff4e0a9bc scope).
Every edit is an exact, asserted, single-occurrence replacement, so the telescope up to the meeting is literally the
frozen original one and the diff (spec/TARGET_DELTA.diff) shows every change."""
import os, re
SRC = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_original_two_handle_closed_gluing/source/OriginalTwoHandleClosedGluingTarget.lean'
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
s = open(SRC).read()
def rep(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new)
LEVEL = 'c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2'
FL = 'FullLevel U g (' + LEVEL + ')'
BELT = ('normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2)) (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)\n'
        '            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩')
# --- header: import the frozen closed-gluing target, new namespace, drop the two defs already frozen there ---
rep('import OriginalTwoHandleOverlap\n', 'import OriginalTwoHandleClosedGluingTarget\n')
a = s.index('namespace Poincare4D.ActualTwoHandleClosedGluingNext')
b = s.index('def originalTwoHandleClosedGluingTarget : Prop :=')
s = s[:a] + '''namespace Poincare4D.ActualTopologicalPairRebaseNext
open Poincare4D.ActualReferenceRelativeAdjunction
open Poincare4D.ActualSameFlowFiveDPullback
open Poincare4D.ActualSameFlowLowerAdjunctionSpec
open Poincare4D.ActualLowerAdjunctionNext
open Poincare4D.ActualTwoHandleClosedGluingNext (closedWholeCellFaceConclusion)

/-- **T1, UNPROVED specification.** The 2/3 pair after a TOPOLOGICAL Whitney move of the 3-handle attaching sphere.

The original telescope through the transverse meeting `(y₀, m₀)` is kept VERBATIM, including the 2-handle data
`C₂`, `H₂`, `Θ₂`, which are chosen before `ψ` and hence the same for every `ψ`.

The premise N5 on the ORIGINAL smooth tube `Ts` is REPLACED by a supplied compactly supported homeomorphism `ψ` of
the level. `ψ` fixes the physical ends and a neighbourhood of the kept meeting point, and the geometric singleton
holds for the MOVED sphere `ψ ∘ Ts(0,·)` against the ORIGINAL belt sphere. This is the form produced by DET (node D)
plus a topological Whitney move.

The outputs re-base the 3-handle side on `ψ`: the incoming face is `Hc 1 ∘ ψ` of the original face, `Hc` is a family
of HOMEOMORPHISMS, and `Q`, the whole-cell incidence and the compact closed gluing with the SAME `Dtwo` are for that
moved face.

Not included, by design:
- the open footprint `Nb`, the 5D bicollar `pb` and the lower adjunction footprint;
- any realization of `ψ` by an isotopy in `W`;
- the cancellation itself.

No open-overlap equality, product or cancellation is an input. -/
''' + s[b:]
rep('def originalTwoHandleClosedGluingTarget : Prop :=', 'def topologicalPairRebaseTarget : Prop :=')
# --- the premise: N5 on the ORIGINAL Ts  ->  a supplied level homeomorphism psi and the singleton for psi ∘ Ts ---
rep('''          -- N5, the EXPLICIT premise: the global zero-section singleton (Whitney/DET, owned elsewhere)
          (∀ y m : CellBoundary 3, ''' + BELT + ''' y =
            (Ts (⟨0, h0⟩, m)).val → y = y₀ ∧ m = m₀) →
''', '''          -- the end map of a TOPOLOGICAL Whitney move of the 3-handle attaching sphere in the level (supplied by D)
          ∀ ψ : ''' + FL + ''' ≃ₜ ''' + FL + ''',
            -- compact support
            (∃ K : Set (''' + FL + '''), IsCompact K ∧ ∀ x, x ∉ K → ψ x = x) →
            -- the physical ends are fixed
            (∀ x : ''' + FL + ''',
              (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → ψ x = x) →
            -- a neighbourhood of the kept meeting point is fixed
            (∃ O : Set (''' + FL + '''), IsOpen O ∧ (Ts (⟨0, h0⟩, m₀)).val ∈ O ∧ ∀ x ∈ O, ψ x = x) →
            -- the geometric singleton for the MOVED sphere against the ORIGINAL belt sphere (replaces N5 on Ts)
            (∀ y m : CellBoundary 3, ''' + BELT + ''' y =
              ψ (Ts (⟨0, h0⟩, m)).val → y = y₀ ∧ m = m₀) →
''')
# --- the band B₃ is retained as an exported witness (for the later band realization of psi in W), unreferenced here ---
rep('      (B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃)',
    '      -- retained for the later band realization of ψ in W; not referenced by T1\n      (_B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃)')
# --- the straightening family is a family of HOMEOMORPHISMS (it must move the topological tube) ---
rep('(Hc : ℝ → (CappedCylinder (U:Set P) ≃ₘ⟮nativeModel, nativeModel⟯ CappedCylinder (U:Set P)))',
    '(Hc : ℝ → (CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P)))')
rep('            -- the SAME-`W` isotopy: from the identity, `g` preserved, both ends fixed\n            Hc 0 = Diffeomorph.refl nativeModel _ ∞ ∧',
    '            -- the SAME-`W` straightening family (homeomorphisms): from the identity, `g` preserved, both ends fixed\n            Hc 0 = Homeomorph.refl _ ∧')
# --- the incoming face is the MOVED original face: psi at the level, then Hc 1 ---
rep('''                      ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w:E2),hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
                  a₃ (m,w) = Hc 1 (H₂ (L.symm ⟨_,h⟩)).val) ∧''',
'''                      ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w:E2),hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet)
                  (hlev : g (H₂ (L.symm ⟨_,h⟩)).val = ''' + LEVEL + '''),
                  a₃ (m,w) = Hc 1 ((ψ ⟨(H₂ (L.symm ⟨_,h⟩)).val, hlev⟩).val)) ∧''')
rep('''              -- The original attaching square, for EVERY original closed source parameter.''',
    '''              -- The attaching square of the MOVED face, for EVERY original closed source parameter.''')
rep('''                        C₃.scales.cut.lowerSet),
                    a₃ (m,w) = Hc 1 (H₂ (L.symm ⟨_,h⟩)).val) ∧''',
'''                        C₃.scales.cut.lowerSet)
                    (hlev : g (H₂ (L.symm ⟨_,h⟩)).val = ''' + LEVEL + '''),
                    a₃ (m,w) = Hc 1 ((ψ ⟨(H₂ (L.symm ⟨_,h⟩)).val, hlev⟩).val)) ∧''')
# --- drop the open footprint, 5D bicollar and lower adjunction footprint (not re-based by T1) ---
rep('''                (∃ Nb : Poincare4D.ActualRelativeFaceFootprint.LevelFaceNeighborhood g
                    (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) a₂ a₃ Q,
                  (∃ pb : SameFlowFootprintPullback B₃
                    (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) Nb,
                    (∃ _S : SameLowerAdjunctionFootprint C₂ C₃ H₂ L p₃ Θ₃ Fh
                      (Hc 1).toHomeomorph Ec₃ negative pb,
                      ActualTwoFaceParameter''', '''                      ActualTwoFaceParameter''')
rep('''                          Dtwo.actualCellEquiv a₂ a₃ Q))))) ∧''', '''                          Dtwo.actualCellEquiv a₂ a₃ Q)) ∧''')
# --- the final incidence, against the MOVED face ---
rep('''            -- EVERY standard attaching point of the ORIGINAL index-three handle, against EVERY closed ORIGINAL
            -- `Θ₂` point `(κ₂ N, Kb⁻¹ y)`: the original incidence IS the fixed reference-face incidence''',
    '''            -- EVERY MOVED attaching point of the index-three handle, against EVERY closed ORIGINAL
            -- `Θ₂` point `(κ₂ N, Kb⁻¹ y)`: the moved incidence IS the fixed reference-face incidence''')
rep('''(Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
                ∀ (Nn : ClosedCell 2) (y : CellBoundary 3),''',
'''(Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet)
                (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = ''' + LEVEL + '''),
                ∀ (Nn : ClosedCell 2) (y : CellBoundary 3),''')
rep('''                  ((Hc 1 (H₂ (L.symm ⟨_, h⟩)).val =''', '''                  ((Hc 1 ((ψ ⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩).val) =''')
rep('end Poincare4D.ActualTwoHandleClosedGluingNext', 'end Poincare4D.ActualTopologicalPairRebaseNext')
rep('#print axioms Poincare4D.ActualTwoHandleClosedGluingNext.originalTwoHandleClosedGluingTarget',
    '#print axioms Poincare4D.ActualTopologicalPairRebaseNext.topologicalPairRebaseTarget')
assert 'Diffeomorph.refl' not in s and 'Nb' not in s.split('def topologicalPairRebaseTarget')[1]
open(os.path.join(out, 'TopologicalPairRebaseTarget.lean'), 'w').write(s)
# --- the literal raw consumer and two calibration lemmas ---
t = s.split('\n')
i0 = t.index('noncomputable section'); i1 = next(i for i, l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
d = t.index('def topologicalPairRebaseTarget : Prop :='); e = t.index('end Poincare4D.ActualTopologicalPairRebaseNext')
body = t[d+1:e]
while body[-1].strip() == '': body.pop()
raw = ['import TopologicalPairRebaseTarget', ''] + t[i0:i1+1] + ['', '',
 'namespace Poincare4D.ActualTopologicalPairRebaseNext',
 'open Poincare4D.ActualReferenceRelativeAdjunction',
 'open Poincare4D.ActualSameFlowFiveDPullback',
 'open Poincare4D.ActualSameFlowLowerAdjunctionSpec',
 'open Poincare4D.ActualLowerAdjunctionNext',
 'open Poincare4D.ActualTwoHandleClosedGluingNext (closedWholeCellFaceConclusion)',
 '',
 '/-- The identity satisfies the three support conditions on `ψ` (they are not contradictory). -/',
 'theorem refl_admissible {X : Type} [TopologicalSpace X] (x₀ : X) (E : Set X) :',
 '    (∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → Homeomorph.refl X x = x) ∧',
 '    (∀ x, x ∈ E → Homeomorph.refl X x = x) ∧',
 '    (∃ O : Set X, IsOpen O ∧ x₀ ∈ O ∧ ∀ x ∈ O, Homeomorph.refl X x = x) :=',
 '  ⟨⟨∅, isCompact_empty, fun _ _ => rfl⟩, fun _ _ => rfl, ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl⟩⟩',
 '',
 '/-- At `ψ = refl` the moved singleton is LITERALLY the original N5 premise. -/',
 'theorem singleton_refl_iff {X Y : Type} [TopologicalSpace X] (b : Y → X) (e : Y → X) (y₀ m₀ : Y) :',
 '    (∀ y m, b y = Homeomorph.refl X (e m) → y = y₀ ∧ m = m₀) ↔ (∀ y m, b y = e m → y = y₀ ∧ m = m₀) :=',
 '  Iff.rfl',
 '',
 '/-- Literal complete specification, conditional on a future producer. This is NOT a proof of T1. -/',
 'theorem exactRaw (h : topologicalPairRebaseTarget) :'] + body + [' := h', '',
 'end Poincare4D.ActualTopologicalPairRebaseNext', '',
 '#print axioms Poincare4D.ActualTopologicalPairRebaseNext.exactRaw',
 '#print axioms Poincare4D.ActualTopologicalPairRebaseNext.refl_admissible',
 '#print axioms Poincare4D.ActualTopologicalPairRebaseNext.singleton_refl_iff', '']
open(os.path.join(out, 'TopologicalPairRebaseRaw.lean'), 'w').write('\n'.join(raw))
print('ok')
