import Poincare4D.FiniteKinkHomotopyType
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! An actual saturated two-open cover of the (n+1)-pair interval quotient.
The cut lies between the last two kink centers; for n=0 its left side is
an ordinary interval. The overlap is an actual open interval. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkFundamentalGroup
open Set Topology ContinuousMap Function
open FiniteKinkCoreGraph

def quotientMap (n:ℕ) : C(AxisInterval n,PinchedInterval n) :=
  ⟨Quotient.mk (intervalSetoid n),continuous_quotient_mk'⟩

theorem isQuotientMap_quotientMap (n:ℕ) : IsQuotientMap (quotientMap n) :=
  isQuotientMap_quotient_mk'

def cut (n:ℕ) : ℝ := 4*(n:ℝ)-2

def bridgeClamp (n:ℕ) (s:ℝ) : ℝ := max (cut n-1/2) (min (cut n+1/2) s)

theorem continuous_bridgeClamp (n:ℕ) : Continuous (bridgeClamp n) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem bridgeClamp_of_mem (n:ℕ) {s:ℝ} (hs:s∈Icc (cut n-1/2) (cut n+1/2)) :
    bridgeClamp n s=s := by
  simp only [bridgeClamp,min_eq_right hs.2,max_eq_right hs.1]

theorem center_castSucc (n:ℕ) (k:Fin n) (b:Bool) :
    (centerParameter (k.castSucc,b):ℝ)=4*(k:ℝ)+(if b then -1 else 1) := rfl

theorem center_last (n:ℕ) (b:Bool) :
    (centerParameter (Fin.last n,b):ℝ)=4*(n:ℝ)+(if b then -1 else 1) := rfl

theorem bridgeClamp_center (n:ℕ) (k:Fin (n+1)) (b:Bool) :
    bridgeClamp n (centerParameter (k,b):ℝ)=
      if k=Fin.last n then cut n+1/2 else cut n-1/2 := by
  by_cases hk:k=Fin.last n
  · subst k
    rw [ite_eq_left rfl,center_last]
    cases b <;> dsimp [bridgeClamp,cut] <;> rw [min_eq_left (by linarith)] <;>
      rw [max_eq_right (by linarith)]
  · rw [ite_eq_right hk]
    have hv:k.val<n := by have := k.2; have := Fin.val_ne_iff.mpr hk; simp only [Fin.val_last] at this; omega
    have hv':(k:ℝ)≤(n:ℝ)-1 := by
      have h:(k:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show k.val+1≤n by omega)
      linarith
    rw [centerParameter_value]
    cases b <;> dsimp [FiniteKinkPorts.centerReal,bridgeClamp,cut] <;>
      rw [min_eq_right (by linarith),max_eq_left (by linarith)]

def bridgeCoordinate (n:ℕ) : C(PinchedInterval (n+1),ℝ) :=
  ⟨Quotient.lift (fun s:AxisInterval (n+1)=>bridgeClamp n s)
    (by
      intro s t h
      rcases h with rfl|⟨k,b,rfl,rfl⟩
      · rfl
      · rw [bridgeClamp_center,bridgeClamp_center]),
   ((continuous_bridgeClamp n).comp continuous_subtype_val).quotient_lift _⟩

def leftOpen (n:ℕ) : Set (PinchedInterval (n+1)) := {q|bridgeCoordinate n q<cut n+1/4}
def rightOpen (n:ℕ) : Set (PinchedInterval (n+1)) := {q|cut n-1/4<bridgeCoordinate n q}

theorem isOpen_leftOpen (n:ℕ) : IsOpen (leftOpen n) :=
  isOpen_lt (bridgeCoordinate n).continuous continuous_const

theorem isOpen_rightOpen (n:ℕ) : IsOpen (rightOpen n) :=
  isOpen_lt continuous_const (bridgeCoordinate n).continuous

theorem quotientMap_mem_left (n:ℕ) (s:AxisInterval (n+1)) :
    quotientMap (n+1) s∈leftOpen n ↔ (s:ℝ)<cut n+1/4 := by
  change bridgeClamp n s<cut n+1/4 ↔ _
  rw [bridgeClamp,max_lt_iff,min_lt_iff]
  constructor
  · rintro ⟨_,h|h⟩
    · linarith
    · exact h
  · intro h; exact ⟨by linarith,Or.inr h⟩

theorem quotientMap_mem_right (n:ℕ) (s:AxisInterval (n+1)) :
    quotientMap (n+1) s∈rightOpen n ↔ cut n-1/4<(s:ℝ) := by
  change cut n-1/4<bridgeClamp n s ↔ _
  rw [bridgeClamp,lt_max_iff,lt_min_iff]
  constructor
  · rintro (h|⟨_,h⟩)
    · linarith
    · exact h
  · intro h; exact Or.inr ⟨by linarith,h⟩

theorem open_cover (n:ℕ) : leftOpen n∪rightOpen n=univ := by
  ext q
  simp only [mem_union,mem_univ,iff_true]
  change bridgeCoordinate n q<cut n+1/4 ∨ cut n-1/4<bridgeCoordinate n q
  rcases lt_or_ge (bridgeCoordinate n q) (cut n+1/4) with h|h
  · exact Or.inl h
  · exact Or.inr (by linarith)

abbrev BridgeInterval (n:ℕ) := Ioo (cut n-1/4) (cut n+1/4)
abbrev Overlap (n:ℕ) := leftOpen n∩rightOpen n

def bridgePoint (n:ℕ) (s:BridgeInterval n) : AxisInterval (n+1) :=
  ⟨s,by
    have h₁:=s.2.1
    have h₂:=s.2.2
    change 4*(n:ℝ)-2-1/4<(s:ℝ) at h₁
    change (s:ℝ)<4*(n:ℝ)-2+1/4 at h₂
    change -(4*(((n+1:ℕ):ℝ)+1))≤(s:ℝ) ∧ (s:ℝ)≤4*(((n+1:ℕ):ℝ)+1)
    push_cast
    constructor <;> linarith [show (0:ℝ)≤n by positivity]⟩

theorem bridgeCoordinate_bridgePoint (n:ℕ) (s:BridgeInterval n) :
    bridgeCoordinate n (quotientMap (n+1) (bridgePoint n s))=(s:ℝ) := by
  change bridgeClamp n (s:ℝ)=(s:ℝ)
  apply bridgeClamp_of_mem
  constructor <;> linarith [s.2.1,s.2.2]

def overlapHomeomorph (n:ℕ) : BridgeInterval n≃ₜOverlap n where
  toFun s := ⟨quotientMap (n+1) (bridgePoint n s),
    (quotientMap_mem_left n _).mpr s.2.2,(quotientMap_mem_right n _).mpr s.2.1⟩
  invFun q := ⟨bridgeCoordinate n q,q.2.2,q.2.1⟩
  left_inv s := by apply Subtype.ext; exact bridgeCoordinate_bridgePoint n s
  right_inv q := by
    apply Subtype.ext
    rcases q with ⟨q,hq⟩
    induction q using Quotient.inductionOn with
    | _ s=>
      have hs₁:=(quotientMap_mem_left n s).mp hq.1
      have hs₂:=(quotientMap_mem_right n s).mp hq.2
      change quotientMap (n+1) (bridgePoint n ⟨bridgeCoordinate n (quotientMap (n+1) s),hq.2,hq.1⟩)=quotientMap (n+1) s
      congr 1
      apply Subtype.ext
      apply bridgeClamp_of_mem
      constructor <;> linarith
  continuous_toFun := ((quotientMap (n+1)).continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _
  continuous_invFun := ((bridgeCoordinate n).continuous.comp continuous_subtype_val).subtype_mk _

instance overlapContractible (n:ℕ) : ContractibleSpace (Overlap n) := by
  let : ContractibleSpace (BridgeInterval n) :=
    (convex_Ioo (𝕜:=ℝ) (cut n-1/4) (cut n+1/4)).contractibleSpace
      ⟨cut n,by linarith,by linarith⟩
  exact (overlapHomeomorph n).symm.toHomotopyEquiv.contractibleSpace

instance overlapSimplyConnected (n:ℕ) : SimplyConnectedSpace (Overlap n) := inferInstance

def zeroParameter (n:ℕ) : AxisInterval n := ⟨0,by
  change -FiniteKinkPorts.outerRadius n≤0 ∧ 0≤FiniteKinkPorts.outerRadius n
  dsimp [FiniteKinkPorts.outerRadius]
  constructor <;> linarith [show (0:ℝ)≤n by positivity]⟩

def basepoint (n:ℕ) : PinchedInterval n := quotientMap n (zeroParameter n)

def cutPoint (n:ℕ) : AxisInterval (n+1) := bridgePoint n ⟨cut n,by linarith,by linarith⟩
def overlapBasepoint (n:ℕ) : PinchedInterval (n+1) := quotientMap (n+1) (cutPoint n)

theorem overlapBasepoint_mem (n:ℕ) : overlapBasepoint n∈Overlap n := by
  constructor
  · exact (quotientMap_mem_left n _).mpr (by change cut n<cut n+1/4;linarith)
  · exact (quotientMap_mem_right n _).mpr (by change cut n-1/4<cut n;linarith)

instance zeroContractible : ContractibleSpace (PinchedInterval 0) := by
  let : ContractibleSpace (AxisInterval 0) :=
    (convex_Icc (𝕜:=ℝ) (-FiniteKinkPorts.outerRadius 0) (FiniteKinkPorts.outerRadius 0)).contractibleSpace
      ⟨0,(zeroParameter 0).2⟩
  exact ((intervalQuotientHomeomorph (fun _:Fin 0=>false)).trans
    (zeroIntervalHomeomorph (fun _:Fin 0=>false)).symm).toHomotopyEquiv.contractibleSpace
end Poincare4D.FiniteKinkFundamentalGroup
