import Poincare4D.TwoKinkIntervalQuotient
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-! An explicit saturated open cover of the actual two-pair interval quotient.
Its overlap has its genuine quotient-subspace topology and is an open interval. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkFundamentalGroup
open Set Topology ContinuousMap Function
open TwoKinkCoreGraph

def quotientMap : C(AxisInterval,PinchedInterval) :=
  ⟨Quotient.mk intervalSetoid,continuous_quotient_mk'⟩

def bridgeClamp (s : ℝ) : ℝ := max (-(1/2)) (min (1/2) s)

theorem continuous_bridgeClamp : Continuous bridgeClamp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem bridgeClamp_of_mem {s : ℝ} (hs : s∈Icc (-(1/2)) (1/2)) : bridgeClamp s=s := by
  simp only [bridgeClamp,min_eq_right hs.2,max_eq_right hs.1]

theorem bridgeClamp_center (k b : Bool) :
    bridgeClamp (centerParameter (k,b):ℝ)=if k then 1/2 else -(1/2) := by
  rw [centerParameter_value]
  cases k <;> cases b <;> norm_num [TwoKinkPorts.center,bridgeClamp]

def bridgeCoordinate : C(PinchedInterval,ℝ) :=
  ⟨Quotient.lift (fun s : AxisInterval=>bridgeClamp s)
    (by
      intro s t h
      rcases h with rfl|⟨k,b,rfl,rfl⟩
      · rfl
      · rw [bridgeClamp_center,bridgeClamp_center]),
   (continuous_bridgeClamp.comp continuous_subtype_val).quotient_lift _⟩

theorem bridgeCoordinate_mk (s : AxisInterval) :
    bridgeCoordinate (quotientMap s)=bridgeClamp s := rfl

def leftOpen : Set PinchedInterval := {q | bridgeCoordinate q<1/4}
def rightOpen : Set PinchedInterval := {q | -(1/4)<bridgeCoordinate q}

theorem isOpen_leftOpen : IsOpen leftOpen :=
  isOpen_lt bridgeCoordinate.continuous continuous_const

theorem isOpen_rightOpen : IsOpen rightOpen :=
  isOpen_lt continuous_const bridgeCoordinate.continuous

theorem quotientMap_mem_left (s : AxisInterval) :
    quotientMap s∈leftOpen ↔ (s:ℝ)<1/4 := by
  change bridgeClamp (s:ℝ)<1/4 ↔ _
  rw [bridgeClamp,max_lt_iff,min_lt_iff]
  norm_num

theorem quotientMap_mem_right (s : AxisInterval) :
    quotientMap s∈rightOpen ↔ -(1/4)<(s:ℝ) := by
  change -(1/4)<bridgeClamp (s:ℝ) ↔ _
  rw [bridgeClamp,lt_max_iff,lt_min_iff]
  norm_num

theorem preimage_leftOpen : quotientMap ⁻¹' leftOpen={s : AxisInterval | (s:ℝ)<1/4} := by
  apply Set.ext; intro s; exact quotientMap_mem_left s

theorem preimage_rightOpen : quotientMap ⁻¹' rightOpen={s : AxisInterval | -(1/4)<(s:ℝ)} := by
  apply Set.ext; intro s; exact quotientMap_mem_right s

theorem leftOpen_eq_image : leftOpen=quotientMap '' {s | (s:ℝ)<1/4} := by
  ext q
  induction q using Quotient.inductionOn with
  | _ s=>
    constructor
    · intro hs; exact ⟨s,(quotientMap_mem_left s).mp hs,rfl⟩
    · rintro ⟨t,ht,he⟩; exact he ▸ (quotientMap_mem_left t).mpr ht

theorem rightOpen_eq_image : rightOpen=quotientMap '' {s | -(1/4)<(s:ℝ)} := by
  ext q
  induction q using Quotient.inductionOn with
  | _ s=>
    constructor
    · intro hs; exact ⟨s,(quotientMap_mem_right s).mp hs,rfl⟩
    · rintro ⟨t,ht,he⟩; exact he ▸ (quotientMap_mem_right t).mpr ht

theorem open_cover : leftOpen∪rightOpen=univ := by
  ext q
  simp only [mem_union,mem_univ,iff_true]
  change bridgeCoordinate q<1/4 ∨ -(1/4)<bridgeCoordinate q
  rcases lt_or_ge (bridgeCoordinate q) (1/4) with h|h
  · exact Or.inl h
  · exact Or.inr (by linarith)

abbrev BridgeInterval := Ioo (-(1/4):ℝ) (1/4)
abbrev Overlap := leftOpen∩rightOpen

def bridgePoint (s : BridgeInterval) : AxisInterval :=
  ⟨s,by constructor <;> linarith [s.2.1,s.2.2]⟩

theorem bridgeCoordinate_bridgePoint (s : BridgeInterval) :
    bridgeCoordinate (quotientMap (bridgePoint s))=(s:ℝ) := by
  change bridgeClamp (s:ℝ)=(s:ℝ)
  apply bridgeClamp_of_mem
  constructor <;> linarith [s.2.1,s.2.2]

def overlapHomeomorph : BridgeInterval ≃ₜ Overlap where
  toFun s := ⟨quotientMap (bridgePoint s),by
    constructor
    · exact (quotientMap_mem_left _).mpr s.2.2
    · exact (quotientMap_mem_right _).mpr s.2.1⟩
  invFun q := ⟨bridgeCoordinate q,q.2.2,q.2.1⟩
  left_inv s := by apply Subtype.ext; exact bridgeCoordinate_bridgePoint s
  right_inv q := by
    apply Subtype.ext
    rcases q with ⟨q,hq⟩
    induction q using Quotient.inductionOn with
    | _ s=>
      have hs₁ := (quotientMap_mem_left s).mp hq.1
      have hs₂ := (quotientMap_mem_right s).mp hq.2
      change quotientMap (bridgePoint ⟨bridgeCoordinate (quotientMap s),hq.2,hq.1⟩)=quotientMap s
      congr 1
      apply Subtype.ext
      exact bridgeClamp_of_mem (by constructor <;> linarith)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact quotientMap.continuous.comp (continuous_subtype_val.subtype_mk _)
  continuous_invFun := (bridgeCoordinate.continuous.comp continuous_subtype_val).subtype_mk _

instance overlapContractible : ContractibleSpace Overlap := by
  let : ContractibleSpace BridgeInterval :=
    (convex_Ioo (𝕜:=ℝ) (-(1/4):ℝ) (1/4)).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  exact overlapHomeomorph.symm.toHomotopyEquiv.contractibleSpace

instance overlapSimplyConnected : SimplyConnectedSpace Overlap := inferInstance
end Poincare4D.TwoKinkFundamentalGroup
