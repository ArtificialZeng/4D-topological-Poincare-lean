import Poincare4D.TwoKinkCoreGraph

/-! The actual graph image is homeomorphic to the quotient of the real
interval identifying its two prescribed pairs. This quotient description
is proved from the actual disk fibers, not assumed as graph topology. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.TwoKinkCoreGraph

open Set Metric Topology ContinuousMap
open TwoKinkCore

theorem parameter_axis (s : AxisInterval) : parameter (axisInclusion s)=s := by
  change Set.projIcc (-(3/2):ℝ) (3/2) (by norm_num) (((s:ℝ):ℂ).re)=s
  rw [Complex.ofReal_re,Set.projIcc_val]

theorem injective_axisInclusion : Function.Injective axisInclusion := by
  intro s t h
  have he := congrArg parameter h
  simpa only [parameter_axis] using he

def centerParameter (a : TwoKinkPorts.Label) : AxisInterval := parameter (sourceCenter a)

theorem axisInclusion_centerParameter (a : TwoKinkPorts.Label) :
    axisInclusion (centerParameter a)=sourceCenter a := sourceProjection_center a

theorem injective_centerParameter : Function.Injective centerParameter := by
  intro a b h
  apply injective_sourceCenter
  simpa only [axisInclusion_centerParameter] using congrArg axisInclusion h

/-- The parameter values are the four actual real hole centers. -/
theorem centerParameter_value (a : TwoKinkPorts.Label) :
    (centerParameter a:ℝ)=(TwoKinkPorts.center a).re := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [centerParameter,parameter,sourceCenter,TwoKinkPorts.center,Set.projIcc]

def intervalRelation (s t : AxisInterval) : Prop :=
  s=t ∨ ∃k b,s=centerParameter (k,b) ∧ t=centerParameter (k,!b)

theorem graphMap_eq_iff (sign : Bool→Bool) (s t : AxisInterval) :
    graphMap sign s=graphMap sign t ↔ intervalRelation s t := by
  change coreImageMap sign (axisInclusion s)=coreImageMap sign (axisInclusion t) ↔ _
  rw [Subtype.ext_iff]
  change coreDisk sign (axisInclusion s)=coreDisk sign (axisInclusion t) ↔ _
  rw [core_eq_iff]
  constructor
  · rintro (h|⟨k,b,hs,ht⟩)
    · exact Or.inl (injective_axisInclusion h)
    · exact Or.inr ⟨k,b,
        injective_axisInclusion (hs.trans (axisInclusion_centerParameter (k,b)).symm),
        injective_axisInclusion (ht.trans (axisInclusion_centerParameter (k,!b)).symm)⟩
  · rintro (rfl|⟨k,b,rfl,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k,b,axisInclusion_centerParameter (k,b),axisInclusion_centerParameter (k,!b)⟩

/-- The relation is independent of plumbing signs; its equivalence laws
follow from the proved exact fibers of any one actual graph map. -/
def intervalSetoid : Setoid AxisInterval where
  r := intervalRelation
  iseqv := {
    refl := fun _=>Or.inl rfl
    symm := fun h=>(graphMap_eq_iff (fun _=>false) _ _).mp
      (((graphMap_eq_iff (fun _=>false) _ _).mpr h).symm)
    trans := fun h₁ h₂=>(graphMap_eq_iff (fun _=>false) _ _).mp
      (((graphMap_eq_iff (fun _=>false) _ _).mpr h₁).trans
        ((graphMap_eq_iff (fun _=>false) _ _).mpr h₂))
  }

abbrev PinchedInterval := Quotient intervalSetoid

def intervalQuotientMap (sign : Bool→Bool) : C(PinchedInterval,graphSet sign) :=
  ⟨Quotient.lift (fun a=>⟨graphMap sign a,⟨a,rfl⟩⟩)
      (fun a b h=>Subtype.ext ((graphMap_eq_iff sign a b).mpr h)),
    ((graphMap sign).continuous.subtype_mk _).quotient_lift _⟩

theorem injective_intervalQuotientMap (sign : Bool→Bool) :
    Function.Injective (intervalQuotientMap sign) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  exact Quotient.sound ((graphMap_eq_iff sign a b).mp (congrArg Subtype.val h))

theorem surjective_intervalQuotientMap (sign : Bool→Bool) :
    Function.Surjective (intervalQuotientMap sign) := by
  rintro ⟨y,a,rfl⟩
  exact ⟨Quotient.mk intervalSetoid a,rfl⟩

/-- A genuine quotient homeomorphism onto the actual interval image,
using compactness of the interval quotient and Hausdorffness of the image. -/
def intervalQuotientHomeomorph (sign : Bool→Bool) : PinchedInterval ≃ₜ graphSet sign :=
  ((intervalQuotientMap sign).continuous.isClosedEmbedding
    (injective_intervalQuotientMap sign)).isEmbedding.toHomeomorphOfSurjective
      (surjective_intervalQuotientMap sign)

theorem intervalQuotientHomeomorph_apply (sign : Bool→Bool) (a : AxisInterval) :
    intervalQuotientHomeomorph sign (Quotient.mk intervalSetoid a)=⟨graphMap sign a,⟨a,rfl⟩⟩ := rfl

/-- The actual core is homotopy equivalent to this explicit two-pair interval
quotient. No free-group rank computation is inferred from its name. -/
def homotopyEquivPinchedInterval (sign : Bool→Bool) : CoreImage sign ≃ₕ PinchedInterval :=
  (homotopyEquivGraph sign).trans (intervalQuotientHomeomorph sign).symm.toHomotopyEquiv

end Poincare4D.TwoKinkCoreGraph
