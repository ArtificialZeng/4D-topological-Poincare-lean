"""Generate the FROZEN Target/Raw of CL-ACTUAL-MULTIPORT-ANNULAR-COVER (integration 9be6c8075). The literal subsets
of the actual original `PositiveBoundary sign` are defined exactly as in the contract, through the actual
`widePositiveChart` and `originalPositiveTube`. All five clauses are stated together. Inputs are only `sign` and
admissible scalar radii."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportAnnularNext
open Set Metric Topology DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open ActualStageSpineRelativeCollapse (TubeCoordinates widePositiveChart originalOpenCoordinates)
'''
DEFS = '''variable {n : ℕ} (sign : Fin n → Bool) (W R : Fin n → ℝ)
  (hscope : ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k)

/-- `inner k`: the original positive tube's OPEN normal interior. -/
def inner (k : Fin n) : Set (ActualReembeddingContract.PositiveBoundary sign) :=
  ActualAttachingCoreNDR.originalPositiveTube sign k ''
    {p | ‖(p.2 : Plane)‖ < ExplicitFiniteGeneratorTubes.radius sign k}

/-- `wideOpen k`: the expanded chart's open normal disk of radius `R k`. -/
def wideOpen (k : Fin n) : Set (ActualReembeddingContract.PositiveBoundary sign) :=
  widePositiveChart sign k (W k) (hscope k) '' {p : TubeCoordinates (W k) | ‖(p.2 : Plane)‖ < R k}

/-- `annulus k`: the closed annulus `r_k ≤ ‖·‖ ≤ R k` of the expanded chart. -/
def annulus (k : Fin n) : Set (ActualReembeddingContract.PositiveBoundary sign) :=
  widePositiveChart sign k (W k) (hscope k) ''
    {p : TubeCoordinates (W k) | ExplicitFiniteGeneratorTubes.radius sign k ≤ ‖(p.2 : Plane)‖ ∧ ‖(p.2 : Plane)‖ ≤ R k}

/-- `rim k`: the outer circle bundle `‖·‖ = R k`. -/
def rim (k : Fin n) : Set (ActualReembeddingContract.PositiveBoundary sign) :=
  widePositiveChart sign k (W k) (hscope k) '' {p : TubeCoordinates (W k) | ‖(p.2 : Plane)‖ = R k}

def exterior : Set (ActualReembeddingContract.PositiveBoundary sign) := (⋃ k, wideOpen sign W R hscope k)ᶜ

def cut : Set (ActualReembeddingContract.PositiveBoundary sign) := (⋃ k, inner sign k)ᶜ

end

'''
BODY = '''  ∀ (n : ℕ) (sign : Fin n → Bool) (W R : Fin n → ℝ)
    (_hr : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) (_hRW : ∀ k, R k < W k)
    (hscope : ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k),
    -- 1. topology
    (∀ k, IsOpen (inner sign k) ∧ IsOpen (wideOpen sign W R hscope k) ∧
      IsCompact (annulus sign W R hscope k) ∧ IsClosed (annulus sign W R hscope k)) ∧
    IsClosed (cut sign) ∧ IsClosed (exterior sign W R hscope) ∧
    -- 2. exact closed cover of the cut positive boundary
    cut sign = exterior sign W R hscope ∪ ⋃ k, annulus sign W R hscope k ∧
    -- 3. exact intersections
    (∀ k, annulus sign W R hscope k ∩ exterior sign W R hscope = rim sign W R hscope k) ∧
    (∀ k j, k ≠ j → Disjoint (annulus sign W R hscope k) (annulus sign W R hscope j)) ∧
    -- 4. the literal annulus parameterization
    (∀ k, (∀ (θ : sphere (0 : Plane) 1) (u : unitInterval),
        ‖(ExplicitFiniteGeneratorTubes.radius sign k + (R k - ExplicitFiniteGeneratorTubes.radius sign k) * (u : ℝ)) •
          (θ : Plane)‖ < W k) ∧
      ∃ Ψ : (loopCircle × (sphere (0 : Plane) 1 × unitInterval)) ≃ₜ annulus sign W R hscope k,
        ∀ (z : loopCircle) (θ : sphere (0 : Plane) 1) (u : unitInterval)
          (h : (ExplicitFiniteGeneratorTubes.radius sign k +
              (R k - ExplicitFiniteGeneratorTubes.radius sign k) * (u : ℝ)) • (θ : Plane) ∈ ball (0 : Plane) (W k)),
          ((Ψ (z,(θ,u)) : ActualReembeddingContract.PositiveBoundary sign)) =
            widePositiveChart sign k (W k) (hscope k)
              (z,⟨(ExplicitFiniteGeneratorTubes.radius sign k +
                (R k - ExplicitFiniteGeneratorTubes.radius sign k) * (u : ℝ)) • (θ : Plane),h⟩))'''
BODY5 = '''  ∀ (n : ℕ) (sign : Fin n → Bool),
    ∃ W R : Fin n → ℝ,
      (∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k) ∧ (∀ k, R k < W k) ∧
      ∀ k, univ ×ˢ closedBall (0 : Plane) (W k) ⊆ originalOpenCoordinates sign k'''
DOC = '''/-- **UNPROVED specification (CL-ACTUAL-MULTIPORT-ANNULAR-COVER), clauses 1–4.** For every original `sign` and
admissible scalar radii, the literal subsets of the actual `PositiveBoundary sign` satisfy:
1. openness of `inner`/`wideOpen`; `annulus` compact and closed; `cut`/`exterior` closed;
2. the exact closed cover `cut = exterior ∪ ⋃ annulus`;
3. `annulus ∩ exterior = rim`, and distinct annuli are disjoint;
4. an actual homeomorphism `loopCircle × (sphere 1 × I) ≃ₜ annulus k` whose EVERY forward value is the literal
   `widePositiveChart (z, (r_k + (R_k − r_k)u) • θ)`. The ball membership of that point is a stated conclusion
   (first conjunct), so the formula clause is not vacuous.

No chart, embedding, disjointness or homeomorphism input. -/
def multiportAnnularCoverTarget : Prop :=
'''
DOC5 = '''/-- **UNPROVED specification, clause 5.** Admissible scalar radii exist for every original `sign`. -/
def admissibleRadiiTarget : Prop :=
'''
DOCA = '''/-- **The whole frozen target**: clauses 1–4 and clause 5. -/
def annularCoverTarget : Prop := multiportAnnularCoverTarget ∧ admissibleRadiiTarget
'''
tgt = ('import ActualAttachingTubeChart\nimport AttachingCoreNDRTarget\n\n'
       '/-! CL-ACTUAL-MULTIPORT-ANNULAR-COVER: the FROZEN target (generated by `spec/gen_target.py`). -/\n\n'
       + HDR + '\nsection\n' + DEFS + DOC + BODY + '\n\n' + DOC5 + BODY5 + '\n\n' + DOCA +
       '\nend Poincare4D.ActualMultiportAnnularNext\n\n'
       '#print axioms Poincare4D.ActualMultiportAnnularNext.annularCoverTarget\n')
open(os.path.join(out, 'MultiportAnnularTarget.lean'), 'w').write(tgt)
raw = ('import MultiportAnnularTarget\n\n' + HDR + '\n'
       '/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/\n'
       'theorem exactRaw (h : annularCoverTarget) :\n  (' + BODY.strip().replace('\n', '\n   ') + ') ∧\n  (' +
       BODY5.strip().replace('\n', '\n   ') + ') := h\n\n'
       'end Poincare4D.ActualMultiportAnnularNext\n\n'
       '#print axioms Poincare4D.ActualMultiportAnnularNext.exactRaw\n')
open(os.path.join(out, 'MultiportAnnularRaw.lean'), 'w').write(raw)
print('ok')
