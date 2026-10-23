"""Generate the FROZEN Target/Raw of CL-ACTUAL-CLOSED-PORT-TRANSITIONS (integration 5b933549d).

`portTransition sign k b x = localChange (sign k) b x + (FiniteKinkPorts.center (k,b), 0)` is the contract's T,
with the canonical involutive signed switch `PlumbingOrientationTransitions.localChange`.

The Bool side convention was checked against the original definitions before freezing:
- `GlobalSelfPlumbing.localPorts negative (b,p) = if b then rightOuter else leftOuter`;
- `realization_rightOuter = signedSwap` and `closedRealization_outerSolidTorus = id` (both rfl);
- `localChange b = if b then signedSwap else id`;
- `FiniteKinkPorts.center (k,b) = 4k + (if b then -1 else 1)`;
- `FiniteGeneratorCorridor.center_formula`: `blockCenter k + GlobalSelfPlumbing.center b = FiniteKinkPorts.center (k,b)`.

At `t = 1/2` the local leg ends at `rightParameter` and the outside leg starts at `gamma 1 u = -1 + ...`, which is
side `true`. At `t = 0` the local leg starts at `leftParameter` and the outside leg ends (`t = 1`) at
`gamma 0 u = 1 + ...`, which is side `false`. The contract's `true` at `t = 1/2` is therefore correct. The frozen
clauses state the side is FORCED (an `↔ b = true` / `↔ b = false`), so no coordinate equality across charts is
assumed."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualClosedPortTransitionsNext
open Set Metric Topology
open scoped ContDiff
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open KinkyPlumbing (Ambient)
open ActualPeriodicBoundarySmoothPieces (Piece)
open ActualCorrectedSeamSmoothPiecesNext (piece physicalMap outsideF)
'''
DEFS = '''/-- The contract's global affine change `T(sign,k,b)` from local `closedRealization` coordinates to outside
physical coordinates: the existing involutive signed switch, then the finite port centre. -/
def portTransition {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Bool) (x : Ambient) : Ambient :=
  PlumbingOrientationTransitions.localChange (sign k) b x + (FiniteKinkPorts.center (k, b), 0)

/-- Its inverse candidate: subtract the centre, then the same involutive switch. -/
def portTransitionInv {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Bool) (y : Ambient) : Ambient :=
  PlumbingOrientationTransitions.localChange (sign k) b (y - (FiniteKinkPorts.center (k, b), 0))

/-- The literal physical pair of an actual finite outside point. -/
def portPair {n : ℕ} (r : FiniteKinkPorts.Outside n) : Ambient := ((r.1 : Plane), (r.2 : Plane))
'''
BODY = '''  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    -- (0) every T(sign,k,b) is a global smooth affine change with smooth two-sided inverse, constant derivative
    --     the canonical switch (det 1) and injective derivative; no transition-success input
    (∀ b : Bool,
      ContDiff ℝ ∞ (portTransition sign k b) ∧ ContDiff ℝ ∞ (portTransitionInv sign k b) ∧
      Function.LeftInverse (portTransitionInv sign k b) (portTransition sign k b) ∧
      Function.RightInverse (portTransitionInv sign k b) (portTransition sign k b) ∧
      (∀ x, fderiv ℝ (portTransition sign k b) x =
        (PlumbingOrientationTransitions.localChange (sign k) b : Ambient →L[ℝ] Ambient)) ∧
      (PlumbingOrientationTransitions.localChange (sign k) b).toLinearMap.det = 1 ∧
      (∀ x, Function.Injective (fderiv ℝ (portTransition sign k b) x))) ∧
    -- (1a) the exact law on EVERY original finite port parameter: both sides, full closed normal disk
    (∀ (b : Bool) (p : GlobalSelfPlumbing.Torus),
      FiniteKinkPlumbing.localInclusion sign k (GlobalSelfPlumbing.localPorts (sign k) (b, p)) =
        FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outsidePort ⟨(k, b), p⟩) ∧
      portPair (FiniteKinkPorts.outsidePort ⟨(k, b), p⟩) =
        portTransition sign k b (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius)
          (GlobalSelfPlumbing.localPorts (sign k) (b, p)))) ∧
    -- (1b) EVERY actual local = outside equality (no strict normal restriction) obeys the law for some side b,
    --      and the outside base point lies on that side's port circle
    (∀ (q : GlobalSelfPlumbing.LocalPatch (sign k)) (r : FiniteKinkPorts.Outside n),
      FiniteKinkPlumbing.localInclusion sign k q = FiniteKinkPlumbing.outsideInclusion sign r →
      ∃ b : Bool,
        portPair r = portTransition sign k b
          (KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q) ∧
        dist (r.1 : Plane) (FiniteKinkPorts.center (k, b)) = portRadius) ∧
    -- (2a) t = 1/2, whole closed normal disk: some local piece contains (1/2,w); for EVERY such piece the
    --      frozen local physicalMap and frozen outsideF are related by T exactly for side `true`
    (∀ w ∈ closedBall (0:ℂ) normalRadius, ∃ j : Piece, ((1/2 : ℝ), w) ∈ piece sign k (.inl j)) ∧
    (∀ (j : Piece) (w : ℂ), ((1/2 : ℝ), w) ∈ piece sign k (.inl j) → ∀ b : Bool,
      (portTransition sign k b (physicalMap sign k (.inl j) ((1/2 : ℝ), w)) = outsideF sign k ((1/2 : ℝ), w) ↔
        b = true)) ∧
    -- (2b) t = 0/1: local physicalMap at (0,w) against outsideF at (1,w), exactly for side `false`
    (∀ w ∈ closedBall (0:ℂ) normalRadius, ∃ j : Piece, ((0 : ℝ), w) ∈ piece sign k (.inl j)) ∧
    (∀ (j : Piece) (w : ℂ), ((0 : ℝ), w) ∈ piece sign k (.inl j) → ∀ b : Bool,
      (portTransition sign k b (physicalMap sign k (.inl j) ((0 : ℝ), w)) = outsideF sign k ((1 : ℝ), w) ↔
        b = false))'''
target = ('import CorrectedSeamSmoothPiecesTarget\nimport Poincare4D.PlumbingOrientationTransitions\n\n' + HDR + '\n' + DEFS +
          '''
/-- **UNPROVED specification (CL-ACTUAL-CLOSED-PORT-TRANSITIONS).** For EVERY finite `sign` and `k`:
- the contract's affine `T(sign,k,b)` is smooth, with a smooth inverse, derivative the canonical switch (det 1) and
  injective derivative;
- the exact port law holds on every original port parameter, on both sides;
- EVERY actual `localInclusion = outsideInclusion` equality obeys it, with its side;
- the frozen 19-piece `physicalMap`/`outsideF` of `ad9765a2d` satisfy it at `t = 1/2` (side `true`, forced) and at
  `t = 0/1` (side `false`, forced), on the whole closed normal disk.

This is closed-port compatibility only. NOT claimed: full Stage PS, generator-disk general position, K4, DET, the
theorem. -/
def closedPortTransitionsTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualClosedPortTransitionsNext

#print axioms Poincare4D.ActualClosedPortTransitionsNext.closedPortTransitionsTarget
''')
open(os.path.join(out, 'ClosedPortTransitionsTarget.lean'), 'w').write(target)
raw = ('import ClosedPortTransitionsTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : closedPortTransitionsTarget) :
''' + BODY + ''' := h

end Poincare4D.ActualClosedPortTransitionsNext

#print axioms Poincare4D.ActualClosedPortTransitionsNext.exactRaw
''')
open(os.path.join(out, 'ClosedPortTransitionsRaw.lean'), 'w').write(raw)
print('ok')
