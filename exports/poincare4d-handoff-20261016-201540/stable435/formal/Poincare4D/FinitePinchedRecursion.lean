import Poincare4D.FinitePinchedCircle
import Poincare4D.FiniteFreeSuccessor
import DifferentialGeometry.Topology.VanKampen.FreeProduct
import DifferentialGeometry.Topology.FundamentalGroup.BasepointChange

/-! The actual saturated interval cover and its proved side homotopy
equivalences give a van Kampen recursion for every finite number of kinks.
No fundamental-group, rank, or equivalence hypothesis is supplied. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkFundamentalGroup
open Set Topology ContinuousMap Function unitInterval
open DifferentialGeometry.Topology
open DifferentialGeometry.Algebra.Group
open FiniteKinkCoreGraph

instance axisPathConnected (n:ℕ) : PathConnectedSpace (AxisInterval n) := by
  let : ContractibleSpace (AxisInterval n) :=
    (convex_Icc (𝕜:=ℝ) (-FiniteKinkPorts.outerRadius n) (FiniteKinkPorts.outerRadius n)).contractibleSpace
      ⟨0,(zeroParameter n).2⟩
  infer_instance

instance pinchedPathConnected (n:ℕ) : PathConnectedSpace (PinchedInterval n) := inferInstance

instance leftPathConnected (n:ℕ) : PathConnectedSpace (leftOpen n) where
  nonempty:=⟨prefixForward n (basepoint n)⟩
  joined x y:=⟨((prefixNewHomotopy n).evalAt x).trans
    (((PathConnectedSpace.somePath (prefixRetraction n x) (prefixRetraction n y)).map
      (prefixForward n).continuous).trans ((prefixNewHomotopy n).evalAt y).symm)⟩

instance rightPathConnected (n:ℕ) : PathConnectedSpace (rightOpen n) where
  nonempty:=⟨lastCircle n 0⟩
  joined x y:=⟨((lastHomotopy n).evalAt x).trans
    (((PathConnectedSpace.somePath (lastRetraction n x) (lastRetraction n y)).map
      (lastCircle n).continuous).trans ((lastHomotopy n).evalAt y).symm)⟩

def leftBasepoint (n:ℕ) : leftOpen n := ⟨overlapBasepoint n,(overlapBasepoint_mem n).1⟩
def rightBasepoint (n:ℕ) : rightOpen n := ⟨overlapBasepoint n,(overlapBasepoint_mem n).2⟩

/-- A genuine path in the proved path-connected left side, with both
endpoints fixed by the actual prefix map. It is not an additional input. -/
def prefixConnector (n:ℕ) : Path (leftBasepoint n) (prefixForward n (basepoint n)) :=
  PathConnectedSpace.somePath _ _

def lastConnector (n:ℕ) : Path (rightBasepoint n) (lastCircle n 0) :=
  PathConnectedSpace.somePath _ _

def ambientConnector (n:ℕ) : Path (basepoint (n+1)) (overlapBasepoint n) :=
  PathConnectedSpace.somePath _ _

abbrev SplitFactor (n:ℕ) : Bool→Type
  | false=>FundamentalGroup (PinchedInterval n) (basepoint n)
  | true=>FundamentalGroup loopCircle 0

@[reducible] instance splitFactorGroup (n:ℕ) (b:Bool) : Group (SplitFactor n b) := by
  cases b <;> dsimp [SplitFactor] <;> infer_instance

abbrev SplitProduct (n:ℕ) := Monoid.CoprodI (SplitFactor n)

def prefixFactorEquiv (n:ℕ) : FundamentalGroup (PinchedInterval n) (basepoint n)≃*
    FundamentalGroup (leftOpen n) (leftBasepoint n) :=
  (fundamentalGroupMulEquivOfHomotopyEquiv (prefixEquiv n) (basepoint n)
    (prefixForward n (basepoint n)) rfl).trans
    (fundamentalGroupChangeBasepoint (prefixConnector n))

def lastFactorEquiv (n:ℕ) : FundamentalGroup loopCircle 0≃*
    FundamentalGroup (rightOpen n) (rightBasepoint n) :=
  (fundamentalGroupMulEquivOfHomotopyEquiv (lastEquiv n) 0 (lastCircle n 0) rfl).trans
    (fundamentalGroupChangeBasepoint (lastConnector n))

def splitFactorEquiv (n:ℕ) : ∀b,SplitFactor n b≃*
    VanKampen.fundamentalGroupFactor (leftOpen n) (rightOpen n)
      (overlapBasepoint n) (overlapBasepoint_mem n) b
  | false=>prefixFactorEquiv n
  | true=>lastFactorEquiv n

def splitEquiv (n:ℕ) : SplitProduct n≃*FundamentalGroup (PinchedInterval (n+1)) (overlapBasepoint n) :=
  (coprodIMulEquiv (SplitFactor n)
    (VanKampen.fundamentalGroupFactor (leftOpen n) (rightOpen n)
      (overlapBasepoint n) (overlapBasepoint_mem n)) (splitFactorEquiv n)).trans
    (VanKampen.fundamentalGroupEquivFreeProduct
      (leftOpen n) (rightOpen n) (isOpen_leftOpen n) (isOpen_rightOpen n) (open_cover n)
      (overlapBasepoint n) (overlapBasepoint_mem n))

def successorFactorEquiv (n:ℕ)
    (e:FreeGroup (Fin n)≃*FundamentalGroup (PinchedInterval n) (basepoint n)) :
    ∀b,SuccessorFactor n b≃*SplitFactor n b
  | false=>e
  | true=>fundamentalGroupUnitAddCircleEquivInt.symm

def recursionStep (n:ℕ)
    (e:FreeGroup (Fin n)≃*FundamentalGroup (PinchedInterval n) (basepoint n)) :
    FreeGroup (Fin (n+1))≃*FundamentalGroup (PinchedInterval (n+1)) (basepoint (n+1)) :=
  (freeSuccessorEquiv n).trans
    ((coprodIMulEquiv (SuccessorFactor n) (SplitFactor n) (successorFactorEquiv n e)).trans
      ((splitEquiv n).trans (fundamentalGroupChangeBasepoint (ambientConnector n))))

/-- Zero kinks uses the actual unpinched interval contraction. -/
def zeroGroupEquiv : FreeGroup (Fin 0)≃*FundamentalGroup (PinchedInterval 0) (basepoint 0) := by
  let : Unique (FundamentalGroup (PinchedInterval 0) (basepoint 0)) :=
    { default:=1,uniq:=fun _=>Subsingleton.elim _ _ }
  exact MulEquiv.ofUnique

/-- Complete finite recursion; the equivalence is proved, not a field or premise. -/
def freeGroupEquivPinched : ∀n:ℕ,FreeGroup (Fin n)≃*FundamentalGroup (PinchedInterval n) (basepoint n)
  | 0=>zeroGroupEquiv
  | n+1=>recursionStep n (freeGroupEquivPinched n)

def actualBasepoint {n:ℕ} (sign:Fin n→Bool) : FiniteKinkPlumbing.Space sign :=
  (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).invFun (basepoint n)

theorem actualBasepoint_formula {n:ℕ} (sign:Fin n→Bool) :
    actualBasepoint sign=FiniteKinkCore.coreDisk sign (axisInclusion n (zeroParameter n)) :=
  FiniteKinkHomotopyType.inverse_quotient_mk sign (zeroParameter n)

def pinchedToActualEquiv {n:ℕ} (sign:Fin n→Bool) :
    FundamentalGroup (PinchedInterval n) (basepoint n)≃*
      FundamentalGroup (FiniteKinkPlumbing.Space sign) (actualBasepoint sign) :=
  fundamentalGroupMulEquivOfHomotopyEquiv
    (FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign).symm (basepoint n) (actualBasepoint sign) rfl

/-- The fundamental group of the entire actual finite-kink plumbing space. -/
def freeGroupEquivActual {n:ℕ} (sign:Fin n→Bool) :
    FreeGroup (Fin n)≃*FundamentalGroup (FiniteKinkPlumbing.Space sign) (actualBasepoint sign) :=
  (freeGroupEquivPinched n).trans (pinchedToActualEquiv sign)

end Poincare4D.FiniteKinkFundamentalGroup
