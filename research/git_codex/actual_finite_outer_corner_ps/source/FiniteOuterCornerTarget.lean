import CorrectedSeamImmersionMain
import Poincare4D.FiniteKinkBoundaryOutside

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteOuterCornerPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner
open scoped ContDiff
abbrev E := (ℝ × ℝ) × (ℝ × ℝ)
abbrev H := HalfPlane × (ℝ × ℝ)
def raw (p : H) : E := (p.1.val,p.2)
def deficits (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 + max p.1 0, p.2 + max (-p.1) 0)
def domain : Set H := {p | (deficits p.1.val).1 < 1 ∧
  (deficits p.1.val).2 < normalRadius/2 ∧
  p.2.1 ∈ Ioo (-Real.pi) Real.pi ∧ p.2.2 ∈ Ioo (-Real.pi) Real.pi}
def physical (n : ℕ) (c d : ℝ) (p : E) : ℂ × ℂ :=
  ((FiniteKinkPorts.outerRadius n - (deficits p.1).1) • (Circle.exp (c+p.2.1) : ℂ),
   (normalRadius - (deficits p.1).2) • (Circle.exp (d+p.2.2) : ℂ))
def affineDeficits (b : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if b then (p.2+p.1,p.2) else (p.2,p.2-p.1)
def extension (n : ℕ) (c d : ℝ) (b : Bool) (p : E) : ℂ × ℂ :=
  ((FiniteKinkPorts.outerRadius n - (affineDeficits b p.1).1) • (Circle.exp (c+p.2.1) : ℂ),
   (normalRadius - (affineDeficits b p.1).2) • (Circle.exp (d+p.2.2) : ℂ))
def onPiece (b : Bool) (p : E) : Prop := if b then 0 ≤ p.1.1 else p.1.1 ≤ 0

def finiteOuterCornerTarget : Prop :=
  IsOpen domain ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (c d : ℝ),
    ∃ F : domain → FiniteKinkPlumbing.Space sign,
      IsOpenEmbedding F ∧
      (∀ p, ∃ q : FiniteKinkPorts.Outside n,
        F p = FiniteKinkPlumbing.outsideInclusion sign q ∧
        ((q.1 : ℂ),(q.2 : ℂ)) = physical n c d (raw p.val)) ∧
      (∀ p, F p ∈ FiniteKinkBoundary.boundarySet sign ↔ p.val.1.val.2 = 0) ∧
      (∀ (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n))
         (w : sphere (0 : ℂ) normalRadius),
        (z : ℂ) = FiniteKinkPorts.outerRadius n • (Circle.exp c : ℂ) →
        (w : ℂ) = normalRadius • (Circle.exp d : ℂ) →
        ∃ p, raw p.val = ((0,0),(0,0)) ∧
          F p = FiniteKinkPlumbing.outsideInclusion sign
            (FiniteKinkPorts.outerMark (z,⟨w.val,mem_closedBall_zero_iff.mpr
              (mem_sphere_zero_iff_norm.mp w.property).le⟩)))) ∧
  (∀ (n : ℕ) (c d : ℝ) (b : Bool),
    ContDiff ℝ ∞ (extension n c d b) ∧
    ∀ p : domain, onPiece b (raw p.val) →
      extension n c d b (raw p.val) = physical n c d (raw p.val) ∧
      Function.Injective (fderiv ℝ (extension n c d b) (raw p.val)))
end Poincare4D.ActualFiniteOuterCornerPS
