"""Generate the FROZEN Target/Raw of CL-ACTUAL-MOVED-WHOLE-THREE-HANDLE from the frozen T1 target
(spec 64d7909b5, sha256 213d941d…). Every edit is an exact, asserted, single-occurrence replacement, so T1's telescope
and conclusion are literally kept and only the NEW 3-handle content is added (see spec/TARGET_DELTA.diff)."""
import hashlib, os
SRC = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_topological_pair_rebase_spec/source/TopologicalPairRebaseTarget.lean'
SHA = '213d941d5eb8fab8fe41e12ebcacbdd626779280420495d056adae09e971e5bc'
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
raw_bytes = open(SRC, 'rb').read()
assert hashlib.sha256(raw_bytes).hexdigest() == SHA, 'T1 target drift'
s = raw_bytes.decode()

def rep(old, new):
    global s
    assert s.count(old) == 1, (old, s.count(old))
    s = s.replace(old, new)

LEVEL = 'c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2'
FL = 'FullLevel U g (' + LEVEL + ')'
K3 = '(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)'
W = 'CappedCylinder (U:Set P)'
ATT = '(⇑L.symm ∘ C₃.scales.cut.attaching)'
HM = '(H₂.trans (Mres.trans H₂.symm))'
ATTPSI = '(' + HM + ' ∘ ' + ATT + ')'
SUB = 'DifferentialGeometry.Topology.Morse.SublevelSpace g (c₃ + C₃.scales.b/4)'
CELL = 'adjunctionCell C₃.scales.cut.inclusion ' + ATT
LOW = 'adjunctionLower (i := C₃.scales.cut.inclusion) ' + ATT
CELLψ = 'adjunctionCell C₃.scales.cut.inclusion ' + ATTPSI
LOWψ = 'adjunctionLower (i := C₃.scales.cut.inclusion) ' + ATTPSI
FACE = ('(Θ₃.symm ((Fh (m, ' + K3 + ' • (w : E2))).1, ⟨' + K3 + ' • (w : E2), hw⟩))')

# --- header: import the frozen T1 target and the composition statement (collarDrop, Φ, C₃.homeo) ---
rep('import OriginalTwoHandleClosedGluingTarget\n', 'import TopologicalPairRebaseTarget\nimport CompositionTarget\n')
a = s.index('namespace Poincare4D.ActualTopologicalPairRebaseNext')
b = s.index('def topologicalPairRebaseTarget : Prop :=')
s = s[:a] + '''namespace Poincare4D.ActualMovedWholeThreeHandleNext
open Poincare4D.ActualReferenceRelativeAdjunction
open Poincare4D.ActualSameFlowFiveDPullback
open Poincare4D.ActualSameFlowLowerAdjunctionSpec
open Poincare4D.ActualLowerAdjunctionNext
open Poincare4D.ActualTwoHandleClosedGluingNext (closedWholeCellFaceConclusion)
open Poincare4D.ActualTwoCriticalComposition Poincare4D.ActualFreeFaceLevelIsotopy

/-- **The WHOLE ORIGINAL index-three handle** `cellSpace F c₃ (.inl p₃)`, with its ENTIRE incoming face, marked by the
SAME T1 data: the ORIGINAL `Θ₃`, the attaching reparametrization `Fh`, its whole handle extension `Ehκ`, the measured
sign `negative` and the cap map `Ec₃`. Every law is literal:
- `source_formula` fixes `sourceEquiv` completely: the canonical index transport, then `Ehκ⁻¹`, then the measured
  reflection of the closed normal disk. It is no fresh favourable parametrization.
- the radial core coordinate and the closed normal disk keep their norms, so the centre, the attaching sphere, the
  core and the belt side are literal.
- `incoming_parameter`: EVERY original T1 face parameter `(m, w)` is read as `(m, ±w)`.
- the whole incoming face is exactly the attaching region, in the source and in the model `H3 ∩ (slab Base ∪ H2)`.
- the ACTUAL literal cell `q ↦ allCellMap ⟨.inl p₃, q⟩` of the original `W` is homeomorphic to `H3` by the SAME chart.
  This is the RAW chart cell of the cut, inside the literal union `lowerSet ∪ cells`. The given-isotopy realization
  of the target uses instead the `Φ`-realized cell `C₃.homeo (cellCopy ·)` of the whole upper sublevel. Both carry the
  SAME model value `φ3 (Ec₃ (sourceEquiv q))`.
No relative extension, cancellation or product is asserted by this package. -/
structure OriginalThreeHandleData
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ}
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c₃ η₃ : ℝ}
    (C₃ : CommonCrossing F c₃ η₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      ''' + K3 + '''))
    (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2))
    (Ehκ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) (negative : Bool)
    (Ec₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2) where
  sourceEquiv : cellSpace F c₃ (.inl p₃) ≃ₜ StandardHandle 3 2
  source_formula : ∀ q,
    ∃ q₀ : StandardHandle 3 2,
      (q₀.1 : EuclideanSpace ℝ (Fin 3)) = negTransport3 hk3 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) ∧
      (q₀.2 : E2) = posTransport3 hk3 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val))) ∧
      sourceEquiv q = ((Ehκ.symm q₀).1, signedClosedParameter negative (Ehκ.symm q₀).2)
  core_norm : ∀ q,
    ‖((sourceEquiv q).1 : EuclideanSpace ℝ (Fin 3))‖ = ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val)))‖
  normal_norm : ∀ q,
    ‖((sourceEquiv q).2 : E2)‖ = ‖(q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))‖
  incoming_parameter : ∀ (m : CellBoundary 3) (w : ClosedCell 2)
      (hw : ''' + K3 + ''' • (w : E2) ∈ Metric.closedBall (0 : E2) ''' + K3 + '''),
    sourceEquiv ''' + FACE + '''.val =
      (cellBoundaryInclusion 3 m, signedClosedParameter negative w)
  incoming_iff : ∀ q,
    onFace F c₃ (.inl p₃) q ↔ sourceEquiv q ∈ attachingRegion 3 2
  whole_model_iff : ∀ q,
    onFace F c₃ (.inl p₃) q ↔
      (ReferencePair.φ3 (Ec₃ (sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base ∪ StandardPair.H2
  whole_model_image :
    (fun q : cellSpace F c₃ (.inl p₃) => (ReferencePair.φ3 (Ec₃ (sourceEquiv q)) : StandardPair.Pt)) ''
      {q | onFace F c₃ (.inl p₃) q} = StandardPair.H3 ∩ (slab StandardPair.Base ∪ StandardPair.H2)
  actualCellEquiv :
    (range (fun q : cellSpace F c₃ (.inl p₃) => C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩) :
      Set (CappedCylinder (U:Set P))) ≃ₜ StandardPair.H3
  every_original_cell_point : ∀ q,
    (actualCellEquiv ⟨C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩, ⟨q, rfl⟩⟩).val =
      (ReferencePair.φ3 (Ec₃ (sourceEquiv q)) : StandardPair.Pt)

/-- **UNPROVED specification (CL-ACTUAL-MOVED-WHOLE-THREE-HANDLE).** The FROZEN T1 target (`64d7909b5`), literally,
extended by the WHOLE original index-three handle and its attaching square.

1. **Retained telescope laws**, exported from the SAME composition and not new premises:
   - the original `Θ₃` forward and inverse laws;
   - the collar placement `ε₃` and the `H₂ ∘ L⁻¹` transport through `B₃`;
   - the iterated adjunction `Φ` onto the SAME upper sublevel, through `L` and `C₃.homeo`.
2. **Inside T1's conclusion**, for EVERY admissible `ψ`:
   - `OriginalThreeHandleData` on the SAME `Θ₃`, `Fh`, `Ehκ`, sign and `Ec₃`.
   - The WHOLE attaching square: the whole-cell chart `φ3 ∘ Ec₃ ∘ sourceEquiv` equals T1's face chart `Q` at EVERY
     moved original attaching point.
   - The actual adjunction/base square. The original face point of T1 is the `B₃` collar transport of the literal
     attaching point. `Φ` sends every incoming point of the glued cell to `C₃.homeo` of the `C₃` lower copy of that
     SAME literal attaching point.
   - **The actual moved-`W` realization, ONLY from a GIVEN level isotopy `Ψ` of `ψ`** (joint forward/inverse
     continuity; a uniform compact carrier off the physical ends). This is the later Whitney output; it is NEVER
     inferred from `ψ`. From it:
     - an ambient `M` of the SAME `W` that equals `Hc 1 ∘ ψ` on the level (T1's `Hc` extends only its comparison
       isotopy `A`);
     - `M` is LOCAL: the identity off ONE compact set lying strictly inside the `B₃` collar band
       `s - ε₃ < g < c₃ - δ`;
     - the changed lower identification `H₂⁻¹ ∘ M ∘ H₂`, and the adjunction `Φψ` of the ORIGINAL cells along it onto
       the SAME upper sublevel;
     - the CLOSED union in the actual `W`, onto `H2 ∪ H3`, of the WHOLE original 2-cell and 3-cell AS PLACED BY `Φψ`.
       The 3-cell keeps its `Φ` position. The 2-cell sits at `Φ ∘ lower ∘ (H₂⁻¹ ∘ M⁻¹ ∘ H₂)`: it is displaced by `M⁻¹`
       only on the compact carrier of `M`, and it is NOT the literal original 2-handle subset.

NOT claimed: existence of `Ψ`, any Whitney move, the lower regular-neighbourhood block, the `cp3` transfer,
cancellation, the product, or the original theorem. -/
''' + s[b:]
rep('def topologicalPairRebaseTarget : Prop :=', 'def movedWholeThreeHandleTarget : Prop :=')
# --- the band flow B₃ is now referenced ---
rep('      -- retained for the later band realization of ψ in W; not referenced by T1\n      (_B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃)',
    '      -- the SAME band flow `B₃`: the collar transport and the given-isotopy realization below use it\n      (B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃)')
# --- the retained telescope laws, before the level charted space ---
rep('''      (hs : (''' + LEVEL + ''') ∈ Icc lo₃ hi₃),
      letI := bandLevelChartedSpace''', '''      (hs : (''' + LEVEL + ''') ∈ Icc lo₃ hi₃) (ε₃ : ℝ)
      (Φ : AdjunctionSpace C₃.scales.cut.inclusion ''' + ATT + ''' ≃ₜ ''' + SUB + '''),
      -- RETAINED (exported, never assumed): the ORIGINAL incoming parameter `Θ₃`, forward and inverse
      (∀ q : incomingFace F c₃ p₃,
        ((Θ₃ q).1 : EuclideanSpace ℝ (Fin 3)) =
            negTransport3 hk3 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) ∧
          ((Θ₃ q).2 : EuclideanSpace ℝ (Fin (5-3))) =
            ''' + K3 + ''' •
              posTransport3 hk3 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))) ∧
      (∀ w, ((Θ₃.symm w).val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) =
            (negTransport3 hk3).symm (w.1 : EuclideanSpace ℝ (Fin 3)) ∧
          ((Θ₃.symm w).val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val))) =
            ''' + K3 + '''⁻¹ •
              (posTransport3 hk3).symm (w.2 : EuclideanSpace ℝ (Fin (5-3)))) ∧
      -- RETAINED: the SAME collar placement, and the explicit `H₂ ∘ L⁻¹` collar transport through `B₃`
      0 < ε₃ ∧ lo₃ < ''' + LEVEL + ''' - ε₃ ∧ c₃ - C₃.scales.cut.δ < hi₃ ∧
      (∀ y, (H₂ (L.symm y)).val = B₃.dynamics.flow y.val (g y.val -
        collarDrop (''' + LEVEL + ''') ε₃ (c₃ - C₃.scales.cut.δ) (g y.val))) ∧
      -- RETAINED: the iterated adjunction `Φ` onto the SAME upper sublevel, through `L` and `C₃.homeo`
      (∀ b : C₃.scales.cut.cells, Φ (''' + CELL + ''' b) = C₃.homeo (C₃.scales.cut.cellCopy b)) ∧
      (∀ z : C₂.scales.cut.adjunction, Φ (''' + LOW + ''' z) = C₃.homeo (C₃.scales.cut.lowerCopy (L z))) ∧
      (letI := bandLevelChartedSpace''')
# --- the NEW 3-handle block, inside the SAME `Dtwo` existential (so `Dtwo`, `a₂`, `a₃`, `Q`, `Hc`, `ψ` are in scope) ---
NEW3 = '''                          Dtwo.actualCellEquiv a₂ a₃ Q ∧
                        -- NEW: the WHOLE ORIGINAL index-three handle, marked by the SAME `Θ₃`, `Fh`, `Ehκ`, sign, `Ec₃`
                        ∃ Dthree : OriginalThreeHandleData C₃ p₃ hk3 Θ₃ Fh Ehκ negative Ec₃,
                          -- the WHOLE attaching square: the whole-cell chart IS the face chart `Q` at EVERY moved
                          -- original attaching point
                          (∀ (m : CellBoundary 3) (w : ClosedCell 2)
                              (hw : ''' + K3 + ''' • (w : E2) ∈ Metric.closedBall (0 : E2) ''' + K3 + '''),
                            (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv ''' + FACE + '''.val)) : StandardPair.Pt) =
                              (Q ⟨a₃ (m,w), Or.inr ⟨(m,w), rfl⟩⟩).val) ∧
                          -- the actual adjunction/base square through the SAME `C₃`, `L`, `H₂`, `B₃`, `Φ`
                          (∀ (q : cellSpace F c₃ (.inl p₃)) (hq : onFace F c₃ (.inl p₃) q),
                            (C₃.scales.cut.attaching ⟨⟨.inl p₃, q⟩, hq⟩).val = C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩ ∧
                            (H₂ (L.symm (C₃.scales.cut.attaching ⟨⟨.inl p₃, q⟩, hq⟩))).val =
                              B₃.dynamics.flow (C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩)
                                (g (C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩) -
                                  collarDrop (''' + LEVEL + ''') ε₃ (c₃ - C₃.scales.cut.δ)
                                    (g (C₃.scales.cut.allCellMap ⟨.inl p₃, q⟩))) ∧
                            Φ (''' + CELL + ''' ⟨.inl p₃, q⟩) =
                              C₃.homeo (C₃.scales.cut.lowerCopy (C₃.scales.cut.attaching ⟨⟨.inl p₃, q⟩, hq⟩))) ∧
                          -- the ACTUAL moved-`W` realization, ONLY from a GIVEN level isotopy `Ψ` of `ψ`
                          -- (the later Whitney output; never inferred from `ψ`)
                          ∀ Ψ : ℝ → (''' + FL + ''' ≃ₜ ''' + FL + '''),
                            Ψ 0 = Homeomorph.refl _ → Ψ 1 = ψ →
                            Continuous (fun z : ℝ × ''' + FL + ''' => Ψ z.1 z.2) →
                            Continuous (fun z : ℝ × ''' + FL + ''' => (Ψ z.1).symm z.2) →
                            (∃ K : Set (''' + FL + '''), IsCompact K ∧
                              (∀ x ∈ K, x.val ∉ range (bottom (U:Set P)) ∧ x.val ∉ range (top (U:Set P))) ∧
                              ∀ (t : ℝ) (x : ''' + FL + '''), x ∉ K → Ψ t x = x) →
                            ∃ (M : ''' + W + ''' ≃ₜ ''' + W + ''')
                              (Mres : ({x | g x ≤ ''' + LEVEL + '''} : Set (''' + W + ''')) ≃ₜ
                                ({x | g x ≤ ''' + LEVEL + '''} : Set (''' + W + '''))),
                              (∀ y : ''' + W + ''', g (M y) = g y) ∧
                              (∀ y : ''' + W + ''', (y ∈ range (bottom (U:Set P)) ∨ y ∈ range (top (U:Set P))) → M y = y) ∧
                              (∀ z, (Mres z).val = M z.val) ∧
                              -- `M` realizes `Hc 1 ∘ ψ` on the level (not `Hc 1` alone, not `ψ` alone)
                              (∀ x : ''' + FL + ''', M x.val = Hc 1 (ψ x).val) ∧
                              -- `M` is LOCAL: the identity off ONE compact set strictly inside the `B₃` collar band
                              (∃ Z : Set (''' + W + '''), IsCompact Z ∧ (∀ y, y ∉ Z → M y = y ∧ M.symm y = y) ∧
                                ∀ y ∈ Z, ''' + LEVEL + ''' - ε₃ < g y ∧ g y < c₃ - C₃.scales.cut.δ) ∧
                              ∃ Φψ : AdjunctionSpace C₃.scales.cut.inclusion ''' + ATTPSI + ''' ≃ₜ ''' + SUB + ''',
                                -- the changed lower identification: cells kept, lower points through `H₂⁻¹ ∘ M ∘ H₂`
                                (∀ b : C₃.scales.cut.cells, Φψ (''' + CELLψ + ''' b) = Φ (''' + CELL + ''' b)) ∧
                                (∀ z : C₂.scales.cut.adjunction,
                                  Φψ (''' + LOWψ + ''' z) = Φ (''' + LOW + ''' (''' + HM + '''.symm z))) ∧
                                -- the ORIGINAL three-cell is attached along T1's MOVED face
                                (∀ (m : CellBoundary 3) (w : ClosedCell 2)
                                    (hw : ''' + K3 + ''' • (w : E2) ∈ Metric.closedBall (0 : E2) ''' + K3 + '''),
                                  (H₂ (''' + ATTPSI + ''' ⟨⟨.inl p₃, ''' + FACE + '''.val⟩,
                                    ''' + FACE + '''.property⟩)).val = a₃ (m,w)) ∧
                                -- the CLOSED union in the actual `W` of the WHOLE original 2-cell and 3-cell AS PLACED BY
                                -- `Φψ`: the 3-cell keeps its `Φ` position; the 2-cell is displaced by `M⁻¹` on `M`'s carrier
                                ∃ G : (range (fun q : cellSpace F c₂ (.inl p₂) =>
                                      (Φψ (''' + LOWψ + ''' (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val) ∪
                                    range (fun q : cellSpace F c₃ (.inl p₃) =>
                                      (Φψ (''' + CELLψ + ''' ⟨.inl p₃, q⟩)).val) : Set (''' + W + ''')) ≃ₜ
                                    (StandardPair.H2 ∪ StandardPair.H3 : Set StandardPair.Pt),
                                  (∀ q : cellSpace F c₂ (.inl p₂),
                                    (G ⟨(Φψ (''' + LOWψ + ''' (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val,
                                      Or.inl ⟨q, rfl⟩⟩).val =
                                      (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q)) : StandardPair.Pt)) ∧
                                  (∀ q : cellSpace F c₃ (.inl p₃),
                                    (G ⟨(Φψ (''' + CELLψ + ''' ⟨.inl p₃, q⟩)).val, Or.inr ⟨q, rfl⟩⟩).val =
                                      (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt)))) ∧'''
rep('''                          Dtwo.actualCellEquiv a₂ a₃ Q)) ∧''', NEW3)
# --- close the parenthesis opened before `letI` ---
rep('''                      (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 m, signedClosedParameter negative w)) :
                        StandardPair.Pt)))
''', '''                      (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 m, signedClosedParameter negative w)) :
                        StandardPair.Pt))))
''')
rep('end Poincare4D.ActualTopologicalPairRebaseNext', 'end Poincare4D.ActualMovedWholeThreeHandleNext')
rep('#print axioms Poincare4D.ActualTopologicalPairRebaseNext.topologicalPairRebaseTarget',
    '#print axioms Poincare4D.ActualMovedWholeThreeHandleNext.movedWholeThreeHandleTarget')
open(os.path.join(out, 'MovedWholeThreeHandleTarget.lean'), 'w').write(s)

# --- the literal raw consumer and one calibration lemma ---
t = s.split('\n')
i0 = t.index('noncomputable section')
i1 = next(i for i, l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
d = t.index('def movedWholeThreeHandleTarget : Prop :=')
e = t.index('end Poincare4D.ActualMovedWholeThreeHandleNext')
body = t[d + 1:e]
while body[-1].strip() == '':
    body.pop()
raw = ['import MovedWholeThreeHandleTarget', ''] + t[i0:i1 + 1] + ['', '',
  'namespace Poincare4D.ActualMovedWholeThreeHandleNext',
  'open Poincare4D.ActualReferenceRelativeAdjunction',
  'open Poincare4D.ActualSameFlowFiveDPullback',
  'open Poincare4D.ActualSameFlowLowerAdjunctionSpec',
  'open Poincare4D.ActualLowerAdjunctionNext',
  'open Poincare4D.ActualTwoHandleClosedGluingNext (closedWholeCellFaceConclusion)',
  'open Poincare4D.ActualTwoCriticalComposition Poincare4D.ActualFreeFaceLevelIsotopy',
  '',
  '/-- The constant isotopy satisfies every hypothesis on a given isotopy of `ψ = refl` (carrier `∅`), so the',
  'given-isotopy branch is not vacuous. -/',
  'theorem const_isotopy_admissible {X : Type} [TopologicalSpace X] (E : Set X) :',
  '    (fun _ : ℝ => Homeomorph.refl X) 0 = Homeomorph.refl X ∧ (fun _ : ℝ => Homeomorph.refl X) 1 = Homeomorph.refl X ∧',
  '    Continuous (fun z : ℝ × X => (fun _ : ℝ => Homeomorph.refl X) z.1 z.2) ∧',
  '    Continuous (fun z : ℝ × X => ((fun _ : ℝ => Homeomorph.refl X) z.1).symm z.2) ∧',
  '    (∃ K : Set X, IsCompact K ∧ (∀ x ∈ K, x ∈ E) ∧',
  '      ∀ (t : ℝ) (x : X), x ∉ K → (fun _ : ℝ => Homeomorph.refl X) t x = x) :=',
  '  ⟨rfl, rfl, continuous_snd, continuous_snd, ⟨∅, isCompact_empty, fun _ h => h.elim, fun _ _ _ => rfl⟩⟩',
  '',
  '/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/',
  'theorem exactRaw (h : movedWholeThreeHandleTarget) :'] + body + [' := h', '',
  'end Poincare4D.ActualMovedWholeThreeHandleNext', '',
  '#print axioms Poincare4D.ActualMovedWholeThreeHandleNext.exactRaw',
  '#print axioms Poincare4D.ActualMovedWholeThreeHandleNext.const_isotopy_admissible', '']
open(os.path.join(out, 'MovedWholeThreeHandleRaw.lean'), 'w').write('\n'.join(raw))
print('ok')

# --- the full delta against the frozen T1 target ---
import difflib
delta = difflib.unified_diff(raw_bytes.decode().splitlines(keepends=True), s.splitlines(keepends=True),
                             fromfile='actual_topological_pair_rebase_spec/source/TopologicalPairRebaseTarget.lean',
                             tofile='actual_moved_whole_three_handle/source/MovedWholeThreeHandleTarget.lean')
open(os.path.join(here, 'TARGET_DELTA.diff'), 'w').write(''.join(delta))
print('delta written')
