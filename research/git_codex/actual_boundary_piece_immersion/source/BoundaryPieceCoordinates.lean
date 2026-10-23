import BoundaryPieceImmersionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBoundaryPieceImmersion
open Set Topology ActualPeriodicBoundarySmoothPieces
open scoped ContDiff

abbrev e := BoundaryPeriodicLocal.epsilon
abbrev c := BoundaryPeriodicLocal.phaseConstant

def W (j : Fin 3) (s : ℝ) : ℝ :=
  if j = 0 then 0 else if j = 1 then
    (BoundaryPeriodicLocal.gap/2-s)/BoundaryPeriodicLocal.gap else 1

def base (negative : Bool) (i : Fin 3) (p : Coordinates) : Coordinates :=
  (sigmaBranch negative i p,thetaBranch negative i p,p.2.2)

def baseInverse (negative : Bool) (i : Fin 3) (p : Coordinates) : Coordinates :=
  if negative then
    if i = 0 then (Real.pi/2-p.1,2*p.2.1-Real.pi,p.2.2)
    else if i = 1 then (p.2.1-2*p.1,2*p.1,p.2.2)
    else (3*Real.pi/2-p.1,2*p.2.1-3*Real.pi,p.2.2)
  else (-p.1,2*p.2.1-Real.pi,p.2.2)

def angles (negative : Bool) (j : Fin 3) (p : Coordinates) : Coordinates :=
  (p.1,p.2.1+e negative*W j p.1*p.2.2,
    -e negative*p.2.1+c negative+(1-W j p.1)*p.2.2)

def recoveredNormal (negative : Bool) (p : Coordinates) : ℝ :=
  e negative*p.2.1+p.2.2-c negative

def anglesInverse (negative : Bool) (j : Fin 3) (p : Coordinates) : Coordinates :=
  (p.1,p.2.1-e negative*W j p.1*recoveredNormal negative p,recoveredNormal negative p)

def coordinateMap (negative : Bool) (i j : Fin 3) (p : Coordinates) : Coordinates :=
  (sigmaBranch negative i p,firstAngle negative i j p,secondAngle negative i j p)

def coordinateInverse (negative : Bool) (i j : Fin 3) : Coordinates → Coordinates :=
  baseInverse negative i ∘ anglesInverse negative j

theorem base_leftInverse (negative : Bool) (i : Fin 3) :
    Function.LeftInverse (baseInverse negative i) (base negative i) := by
  intro p
  cases negative <;> fin_cases i <;>
    simp [baseInverse,base,sigmaBranch,thetaBranch] <;>
    ext <;> dsimp <;> ring

theorem angles_leftInverse (negative : Bool) (j : Fin 3) :
    Function.LeftInverse (anglesInverse negative j) (angles negative j) := by
  intro p
  cases negative <;> simp [anglesInverse,angles,recoveredNormal,e,c,
    BoundaryPeriodicLocal.epsilon,BoundaryPeriodicLocal.phaseConstant] <;>
    ext <;> dsimp <;> ring

theorem coordinateMap_eq (negative : Bool) (i j : Fin 3) :
    coordinateMap negative i j = angles negative j ∘ base negative i := by
  funext p
  rfl

theorem coordinate_leftInverse (negative : Bool) (i j : Fin 3) :
    Function.LeftInverse (coordinateInverse negative i j) (coordinateMap negative i j) := by
  intro p
  rw [coordinateMap_eq]
  change baseInverse negative i (anglesInverse negative j (angles negative j (base negative i p))) = p
  rw [angles_leftInverse,base_leftInverse]

theorem coordinateMap_contDiff (negative : Bool) (i j : Fin 3) :
    ContDiff ℝ ∞ (coordinateMap negative i j) :=
  (contDiff_sigmaBranch negative i).prodMk
    ((contDiff_firstAngle negative i j).prodMk (contDiff_secondAngle negative i j))

theorem baseInverse_contDiff (negative : Bool) (i : Fin 3) :
    ContDiff ℝ ∞ (baseInverse negative i) := by
  change ContDiff ℝ ∞ (fun p => baseInverse negative i p)
  cases negative <;> fin_cases i <;> simp [baseInverse] <;> fun_prop

theorem anglesInverse_contDiff (negative : Bool) (j : Fin 3) :
    ContDiff ℝ ∞ (anglesInverse negative j) := by
  change ContDiff ℝ ∞ (fun p => anglesInverse negative j p)
  fin_cases j <;> simp [anglesInverse,recoveredNormal,W] <;> fun_prop

theorem coordinateInverse_contDiff (negative : Bool) (i j : Fin 3) :
    ContDiff ℝ ∞ (coordinateInverse negative i j) :=
  (baseInverse_contDiff negative i).comp (anglesInverse_contDiff negative j)

theorem coordinate_derivative_injective (negative : Bool) (i j : Fin 3) (p : Coordinates) :
    Function.Injective (fderiv ℝ (coordinateMap negative i j) p) := by
  have hf := (coordinateMap_contDiff negative i j).differentiable (by norm_num) p
  have hg := (coordinateInverse_contDiff negative i j).differentiable (by norm_num)
    (coordinateMap negative i j p)
  have hcomp : coordinateInverse negative i j ∘ coordinateMap negative i j = id :=
    funext (coordinate_leftInverse negative i j)
  have he := fderiv_comp p hg hf
  rw [hcomp,fderiv_id] at he
  apply Function.LeftInverse.injective (g := fderiv ℝ (coordinateInverse negative i j)
    (coordinateMap negative i j p))
  intro v
  exact congrArg (fun L : Coordinates →L[ℝ] Coordinates => L v) he.symm

end Poincare4D.ActualBoundaryPieceImmersion
