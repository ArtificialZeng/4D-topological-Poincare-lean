import FiniteOuterCornerMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteOutsideSheetPS
open Set Metric Topology GlobalSelfPlumbing PlumbingCorner BoundaryPhaseCoordinates
open scoped ContDiff
abbrev E := ℝ × (ℝ × (ℝ × ℝ))
abbrev H := Ici (0:ℝ) × (ℝ × (ℝ × ℝ))
def raw (p : H) : E := (p.1.val,p.2)
def baseOpen (n : ℕ) : Set ℂ := {z | ‖z‖ < FiniteKinkPorts.outerRadius n ∧
  ∀ a : FiniteKinkPorts.Label n, portRadius < dist z (FiniteKinkPorts.center a)}
def cartesianSet (n : ℕ) (b : Bool) : Set ℂ := if b then ball 0 normalRadius else baseOpen n
def width (b : Bool) : ℝ := if b then 1 else normalRadius/2
def radius (n : ℕ) (b : Bool) : ℝ := if b then FiniteKinkPorts.outerRadius n else normalRadius
def domain (n : ℕ) (b : Bool) : Set H := {p | p.1.val < width b ∧
  p.2.1 ∈ Ioo (-Real.pi) Real.pi ∧ Complex.equivRealProdCLM.symm p.2.2 ∈ cartesianSet n b}
def physical (n : ℕ) (b : Bool) (c : ℝ) (p : E) : ℂ × ℂ :=
  let z := (radius n b-p.1) • (Circle.exp (c+p.2.1) : ℂ)
  let w := Complex.equivRealProdCLM.symm p.2.2
  if b then (z,w) else (w,z)
def onSheet {n : ℕ} (b : Bool) (q : FiniteKinkPorts.Outside n) : Prop :=
  if b then ‖(q.1:ℂ)‖ = FiniteKinkPorts.outerRadius n ∧ ‖(q.2:ℂ)‖ < normalRadius
  else (q.1:ℂ) ∈ baseOpen n ∧ ‖(q.2:ℂ)‖ = normalRadius

def outsideSheetTarget : Prop :=
  (∀ (n : ℕ) (b : Bool), IsOpen (domain n b)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (b : Bool) (c : ℝ),
    ∃ F : domain n b → FiniteKinkPlumbing.Space sign,
      IsOpenEmbedding F ∧
      (∀ p, ∃ q : FiniteKinkPorts.Outside n,
        F p = FiniteKinkPlumbing.outsideInclusion sign q ∧
        ((q.1:ℂ),(q.2:ℂ)) = physical n b c (raw p.val)) ∧
      (∀ p, F p ∈ FiniteKinkBoundary.boundarySet sign ↔ p.val.1.val = 0)) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (b : Bool) (q : FiniteKinkPorts.Outside n),
    onSheet b q → ∃ (c : ℝ) (p : domain n b)
      (F : domain n b → FiniteKinkPlumbing.Space sign),
      IsOpenEmbedding F ∧
      (∀ u, ∃ r : FiniteKinkPorts.Outside n,
        F u = FiniteKinkPlumbing.outsideInclusion sign r ∧
        ((r.1:ℂ),(r.2:ℂ)) = physical n b c (raw u.val)) ∧
      F p = FiniteKinkPlumbing.outsideInclusion sign q ∧
      p.val.1.val = 0 ∧ p.val.2.1 = 0) ∧
  (∀ (n : ℕ) (b : Bool) (c : ℝ), ContDiff ℝ ∞ (physical n b c) ∧
    ∀ p : domain n b, Function.Injective (fderiv ℝ (physical n b c) (raw p.val)))
end Poincare4D.ActualFiniteOutsideSheetPS
