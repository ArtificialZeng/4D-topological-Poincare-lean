import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIntersectionSign

/-- Real local source coordinates, in their standard ordered basis. -/
abbrev R2 := Fin 2 → ℝ
/-- Real ambient coordinates, in their standard ordered basis. -/
abbrev R4 := Fin 4 → ℝ
abbrev SheetMatrix := Matrix (Fin 4) (Fin 2) ℝ
abbrev AmbientMatrix := Matrix (Fin 4) (Fin 4) ℝ
abbrev SourceMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- Columns 0,1 are the first sheet; columns 2,3 are the second. -/
def jointMatrix (A B : SheetMatrix) : AmbientMatrix :=
  Matrix.of fun i => ![A i 0, A i 1, B i 0, B i 1]

/-- Oriented local intersection coefficient in the chosen coordinates.
At nontransverse derivatives this is zero, rather than an arbitrary sign. -/
def localSign (A B : SheetMatrix) : ℤ :=
  ((SignType.sign (jointMatrix A B).det : SignType) : ℤ)

/-- Literal first/second pair of Fin4 coordinates. -/
def splitLeft : R4 →L[ℝ] R2 :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castAdd 2 j)
def splitRight : R4 →L[ℝ] R2 :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd 2 j)

def sheetDifference (f g : R2 → R4) (z : R4) : R4 := f (splitLeft z) - g (splitRight z)
def differenceDerivative (A B : R2 →L[ℝ] R4) : R4 →L[ℝ] R4 :=
  A.comp splitLeft - B.comp splitRight

def sheetDerivativeMatrix (A : R2 →L[ℝ] R4) : SheetMatrix :=
  Matrix.of fun i j => A (Pi.single j 1) i

def derivativeMatrix (D : R4 →L[ℝ] R4) : AmbientMatrix :=
  D.toLinearMap.toMatrix'

/-- Complete local algebra contract. Positivity explicitly records orientation. -/
def localSignAlgebraTarget : Prop :=
  (∀ A B : SheetMatrix, (jointMatrix A B).det ≠ 0 →
    localSign A B = 1 ∨ localSign A B = -1) ∧
  (∀ (A B : SheetMatrix) (C : AmbientMatrix), 0 < C.det →
    localSign (C * A) (C * B) = localSign A B) ∧
  (∀ (A B : SheetMatrix) (P Q : SourceMatrix), 0 < P.det → 0 < Q.det →
    localSign (A * P) (B * Q) = localSign A B) ∧
  (∀ (A B : SheetMatrix) (P Q : SourceMatrix), P.det < 0 → 0 < Q.det →
    localSign (A * P) (B * Q) = -localSign A B) ∧
  (∀ (A B : SheetMatrix) (P Q : SourceMatrix), 0 < P.det → Q.det < 0 →
    localSign (A * P) (B * Q) = -localSign A B) ∧
  (∀ A B : SheetMatrix, localSign B A = localSign A B) ∧
  (∀ A B : SheetMatrix, (jointMatrix A (-B)).det = (jointMatrix A B).det)

/-- Genuine ordinary derivative, its exact matrix and its computed transverse sign. -/
def localSheetDifferenceTarget : Prop :=
  ∀ (f g : R2 → R4) (A B : R2 →L[ℝ] R4) (u v : R2),
    HasFDerivAt f A u → HasFDerivAt g B v →
    HasFDerivAt (sheetDifference f g) (differenceDerivative A B) (Fin.append u v) ∧
    derivativeMatrix (fderiv ℝ (sheetDifference f g) (Fin.append u v)) =
      jointMatrix (sheetDerivativeMatrix A) (-sheetDerivativeMatrix B) ∧
    ((differenceDerivative A B).IsInvertible →
      (jointMatrix (sheetDerivativeMatrix A) (sheetDerivativeMatrix B)).det ≠ 0 ∧
      ((SignType.sign (derivativeMatrix
        (fderiv ℝ (sheetDifference f g) (Fin.append u v))).det : SignType) : ℤ) =
        localSign (sheetDerivativeMatrix A) (sheetDerivativeMatrix B) ∧
      (localSign (sheetDerivativeMatrix A) (sheetDerivativeMatrix B) = 1 ∨
        localSign (sheetDerivativeMatrix A) (sheetDerivativeMatrix B) = -1))

end Poincare4D.ActualIntersectionSign
