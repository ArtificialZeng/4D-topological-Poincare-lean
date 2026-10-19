import Poincare4D.FiniteIntervalCollapse

/-! A genuine contractible quotient image of the full finite source interval,
including both outer tails. No target graph or contraction is supplied. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FinitePinchedNullity
open Set Topology ContinuousMap Function
open FiniteKinkCoreGraph FiniteKinkFundamentalGroup
variable {n:ℕ}

theorem center_mem_loopSegment (k:Fin n) (b:Bool):
    (centerParameter (k,b):ℝ)∈loopSegment k:=by
  rw [centerParameter_value]
  cases b <;> dsimp [loopSegment,loopLeft,loopRight,FiniteKinkPorts.centerReal] <;>
    constructor <;> linarith

def collapseAxisReal (n:ℕ):C(AxisInterval n,ℝ):=
  ⟨fun s=>collapse n s,(continuous_collapse n).comp continuous_subtype_val⟩

abbrev CollapsedRange (n:ℕ):=range (collapseAxisReal n)

def collapseAxis (n:ℕ):C(AxisInterval n,CollapsedRange n):=
  ⟨fun s=>⟨collapseAxisReal n s,⟨s,rfl⟩⟩,(collapseAxisReal n).continuous.subtype_mk _⟩

theorem surjective_collapseAxis (n:ℕ):Surjective (collapseAxis n):=by
  rintro ⟨y,s,rfl⟩
  exact ⟨s,rfl⟩

theorem isQuotientMap_collapseAxis (n:ℕ):IsQuotientMap (collapseAxis n):=
  .of_surjective_continuous (surjective_collapseAxis n) (collapseAxis n).continuous

instance collapsedRangeContractible (n:ℕ):ContractibleSpace (CollapsedRange n):=by
  let : ContractibleSpace (AxisInterval n):=
    (convex_Icc (𝕜:=ℝ) (-FiniteKinkPorts.outerRadius n) (FiniteKinkPorts.outerRadius n)).contractibleSpace
      ⟨0,(zeroParameter n).2⟩
  exact (isPreconnected_range (collapseAxisReal n).continuous).convex.contractibleSpace (range_nonempty _)

def collapseQuotient (n:ℕ):C(PinchedInterval n,CollapsedRange n):=
  ⟨Quotient.lift (collapseAxis n) (by
    intro s t h
    apply Subtype.ext
    rcases h with rfl|⟨k,b,rfl,rfl⟩
    · rfl
    · exact collapse_same_segment n k (center_mem_loopSegment k b) (center_mem_loopSegment k (!b))),
    (collapseAxis n).continuous.quotient_lift _⟩

theorem collapseQuotient_mk (n:ℕ) (s:AxisInterval n):
    collapseQuotient n (quotientMap n s)=collapseAxis n s:=rfl
end Poincare4D.FinitePinchedNullity
