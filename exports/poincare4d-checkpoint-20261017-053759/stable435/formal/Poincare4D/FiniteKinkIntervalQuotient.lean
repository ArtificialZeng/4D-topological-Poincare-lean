import Poincare4D.FiniteKinkCoreGraph

/-! The real diameter image is the actual quotient identifying precisely
n unordered pairs of real source centers. No order or orientation is
assigned to each pair, and the zero-kink relation is just equality. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkCoreGraph
open Set Metric Topology ContinuousMap
open FiniteKinkCore
variable {n:ℕ}

theorem parameter_axis (s : AxisInterval n) : parameter n (axisInclusion n s)=s := rfl

theorem injective_axisInclusion (n:ℕ) : Function.Injective (axisInclusion n) := by
  intro s t h
  have he:=congrArg (parameter n) h
  simpa only [parameter_axis] using he

def centerParameter (a : FiniteKinkPorts.Label n) : AxisInterval n := parameter n (sourceCenter a)

theorem axisInclusion_centerParameter (a : FiniteKinkPorts.Label n) :
    axisInclusion n (centerParameter a)=sourceCenter a := sourceProjection_center a

theorem injective_centerParameter (n:ℕ) : Function.Injective (centerParameter (n:=n)) := by
  intro a b h
  apply injective_sourceCenter
  simpa only [axisInclusion_centerParameter] using congrArg (axisInclusion n) h

/-- These are the actual real centers, with false on the right and true on
the left. The quotient relation below does not assume an order. -/
theorem centerParameter_value (a : FiniteKinkPorts.Label n) :
    (centerParameter a:ℝ)=FiniteKinkPorts.centerReal a := rfl

def intervalRelation (n:ℕ) (s t : AxisInterval n) : Prop :=
  s=t ∨ ∃k : Fin n,∃b : Bool,s=centerParameter (k,b) ∧ t=centerParameter (k,!b)

theorem graphMap_eq_iff (sign : Fin n→Bool) (s t : AxisInterval n) :
    graphMap sign s=graphMap sign t ↔ intervalRelation n s t := by
  change coreImageMap sign (axisInclusion n s)=coreImageMap sign (axisInclusion n t) ↔ _
  rw [Subtype.ext_iff]
  change coreDisk sign (axisInclusion n s)=coreDisk sign (axisInclusion n t) ↔ _
  rw [core_eq_iff]
  constructor
  · rintro (h|⟨k,b,hs,ht⟩)
    · exact Or.inl (injective_axisInclusion n h)
    · exact Or.inr ⟨k,b,
        injective_axisInclusion n (hs.trans (axisInclusion_centerParameter (k,b)).symm),
        injective_axisInclusion n (ht.trans (axisInclusion_centerParameter (k,!b)).symm)⟩
  · rintro (rfl|⟨k,b,rfl,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨k,b,axisInclusion_centerParameter (k,b),axisInclusion_centerParameter (k,!b)⟩

/-- The relation is explicit and sign independent. Its equivalence laws
follow from the proved exact fibers of a fixed actual finite-kink model. -/
def intervalSetoid (n:ℕ) : Setoid (AxisInterval n) where
  r:=intervalRelation n
  iseqv:={
    refl:=fun _=>Or.inl rfl
    symm:=fun h=>(graphMap_eq_iff (fun _ : Fin n=>false) _ _).mp
      (((graphMap_eq_iff (fun _ : Fin n=>false) _ _).mpr h).symm)
    trans:=fun h₁ h₂=>(graphMap_eq_iff (fun _ : Fin n=>false) _ _).mp
      (((graphMap_eq_iff (fun _ : Fin n=>false) _ _).mpr h₁).trans
        ((graphMap_eq_iff (fun _ : Fin n=>false) _ _).mpr h₂))
  }

abbrev PinchedInterval (n:ℕ) := Quotient (intervalSetoid n)

def intervalQuotientMap (sign : Fin n→Bool) : C(PinchedInterval n,graphSet sign) :=
  ⟨Quotient.lift (fun a=>⟨graphMap sign a,⟨a,rfl⟩⟩)
      (fun a b h=>Subtype.ext ((graphMap_eq_iff sign a b).mpr h)),
    ((graphMap sign).continuous.subtype_mk _).quotient_lift _⟩

theorem injective_intervalQuotientMap (sign : Fin n→Bool) : Function.Injective (intervalQuotientMap sign) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  exact Quotient.sound ((graphMap_eq_iff sign a b).mp (congrArg Subtype.val h))

theorem surjective_intervalQuotientMap (sign : Fin n→Bool) : Function.Surjective (intervalQuotientMap sign) := by
  rintro ⟨y,a,rfl⟩
  exact ⟨Quotient.mk (intervalSetoid n) a,rfl⟩

/-- Compact quotient to Hausdorff actual image gives a genuine quotient
homeomorphism, with no supplied graph topology or standardness premise. -/
def intervalQuotientHomeomorph (sign : Fin n→Bool) : PinchedInterval n≃ₜgraphSet sign :=
  ((intervalQuotientMap sign).continuous.isClosedEmbedding
    (injective_intervalQuotientMap sign)).isEmbedding.toHomeomorphOfSurjective
      (surjective_intervalQuotientMap sign)

theorem intervalQuotientHomeomorph_apply (sign : Fin n→Bool) (a : AxisInterval n) :
    intervalQuotientHomeomorph sign (Quotient.mk (intervalSetoid n) a)=⟨graphMap sign a,⟨a,rfl⟩⟩ := rfl

def homotopyEquivPinchedInterval (sign : Fin n→Bool) : CoreImage sign≃ₕPinchedInterval n :=
  (homotopyEquivGraph sign).trans (intervalQuotientHomeomorph sign).symm.toHomotopyEquiv

/-- No identifications are inserted when there are zero kinks. -/
theorem intervalRelation_zero (s t : AxisInterval 0) : intervalRelation 0 s t ↔ s=t := by
  constructor
  · rintro (h|⟨k,_⟩)
    · exact h
    · exact Fin.elim0 k
  · exact Or.inl

theorem injective_graphMap_zero (sign : Fin 0→Bool) : Function.Injective (graphMap sign) := by
  intro s t h
  exact (intervalRelation_zero s t).mp ((graphMap_eq_iff sign s t).mp h)

/-- In the zero-kink case the real diameter itself, with no pinching,
is homeomorphic to the actual graph image. -/
def zeroIntervalHomeomorph (sign : Fin 0→Bool) : AxisInterval 0≃ₜgraphSet sign :=
  ((graphMap sign).continuous.isClosedEmbedding (injective_graphMap_zero sign)).isEmbedding.toHomeomorph

end Poincare4D.FiniteKinkCoreGraph
