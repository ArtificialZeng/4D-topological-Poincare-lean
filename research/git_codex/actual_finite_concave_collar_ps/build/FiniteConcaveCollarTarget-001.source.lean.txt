import FiniteOuterCornerMain
import Poincare4D.LocalPlumbingInwardCollar

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteConcaveCollarPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates
open scoped ContDiff
abbrev E := (ℝ × ℝ) × (ℝ × ℝ)
abbrev H := HalfPlane × (ℝ × ℝ)
def raw (p : H) : E := (p.1.val,p.2)
def domain : Set H := {p | p.1.val.2 < 1 ∧
  p.1.val.1 ∈ Ioo (-normalRadius) normalRadius ∧
  p.2.1 ∈ Ioo (-Real.pi) Real.pi ∧ p.2.2 ∈ Ioo (-Real.pi) Real.pi}
def parameters (c d : ℝ) (p : domain) : LocalPlumbingInwardCollar.Source normalRadius :=
  (⟨p.val.1.val.2,p.val.1.property,p.property.1⟩,
   ⟨p.val.1.val.1,p.property.2.1.1.le,p.property.2.1.2.le⟩,
   phaseWindow c ⟨p.val.2.1,p.property.2.2.1⟩,
   phaseWindow d ⟨p.val.2.2,p.property.2.2.2⟩)
def physical (c d : ℝ) (p : E) : ℂ × ℂ :=
  (LocalPlumbingInwardCollar.firstRadius normalRadius p.1.2 p.1.1 • (Circle.exp (c+p.2.1) : ℂ),
   LocalPlumbingInwardCollar.secondRadius normalRadius p.1.2 p.1.1 • (Circle.exp (d+p.2.2) : ℂ))
def radii (b : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if b then ((1-p.2)*normalRadius+(1+p.2)*p.1,(1-p.2)*normalRadius)
  else ((1-p.2)*normalRadius,(1-p.2)*normalRadius-(1+p.2)*p.1)
def extension (c d : ℝ) (b : Bool) (p : E) : ℂ × ℂ :=
  ((radii b p.1).1 • (Circle.exp (c+p.2.1) : ℂ),
   (radii b p.1).2 • (Circle.exp (d+p.2.2) : ℂ))
def onPiece (b : Bool) (p : E) : Prop := if b then 0 ≤ p.1.1 else p.1.1 ≤ 0

def finiteConcaveCollarTarget : Prop :=
  IsOpen domain ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (c d : ℝ),
    ∃ F : domain → FiniteKinkPlumbing.Space sign,
      IsOpenEmbedding F ∧
      (∀ p, F p = FiniteKinkPlumbing.localInclusion sign k
        (LocalPlumbingInwardCollar.localCollar (sign k) (parameters c d p))) ∧
      (∀ p, KinkyPlumbing.closedRealization (sign k)
        (by norm_num : normalRadius ≤ portRadius)
        (LocalPlumbingInwardCollar.localCollar (sign k) (parameters c d p)) = physical c d (raw p.val)) ∧
      (∀ p, F p ∈ FiniteKinkBoundary.boundarySet sign ↔ p.val.1.val.2 = 0) ∧
      (∀ p, F p = FiniteKinkPlumbing.localInclusion sign k
        (GlobalPlumbingRetraction.localHomotopy (sign k)
          (LocalPlumbingInwardCollar.timeToInterval (parameters c d p).1,
           LocalPlumbingInwardCollar.localCollar (sign k)
             (LocalPlumbingInwardCollar.initialSource (parameters c d p)))))) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (q : LocalPatch (sign k)),
    ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).1‖ = normalRadius →
    ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).2‖ = normalRadius →
    ∃ (c d : ℝ) (p : domain), raw p.val = ((0,0),(0,0)) ∧
      LocalPlumbingInwardCollar.localCollar (sign k) (parameters c d p) = q) ∧
  (∀ (c d : ℝ) (b : Bool), ContDiff ℝ ∞ (extension c d b) ∧
    ∀ p : domain, onPiece b (raw p.val) →
      extension c d b (raw p.val) = physical c d (raw p.val) ∧
      Function.Injective (fderiv ℝ (extension c d b) (raw p.val)))

end Poincare4D.ActualFiniteConcaveCollarPS
