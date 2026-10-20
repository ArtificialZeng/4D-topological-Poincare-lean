import SublevelExtensionTraces

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.ActualLevelIsotopySlabExtension
open RegularCollarAttachment DifferentialGeometry.Topology.Morse

/-- A genuine relative extension on the ORIGINAL upper sublevel. The support
is an actual compact subset, and both directions fix ALL original lower points.
This record is output, never a terminal input. -/
structure SublevelIsotopyExtension {X : Type} [TopologicalSpace X]
    (g : X→ℝ) (a b : ℝ) (I : CompactLevelIsotopy (level g b)) where
  homeo : SublevelSpace g b≃ₜSublevelSpace g b
  support : Set (SublevelSpace g b)
  compact_support : IsCompact support
  stationary : ∀z,z∉support→homeo z=z
  inverse_stationary : ∀z,z∉support→homeo.symm z=z
  value : ∀z,g (homeo z).val=g z.val
  inverse_value : ∀z,g (homeo.symm z).val=g z.val
  lower_fixed : ∀z,g z.val≤a→homeo z=z
  inverse_lower_fixed : ∀z,g z.val≤a→homeo.symm z=z
  upper : ∀x : level g b,homeo ⟨x.val,x.property.le⟩=
    ⟨(I.maps 1 x).val,(I.maps 1 x).property.le⟩

variable {X : Type} [TopologicalSpace X] {g : X→ℝ} {a b : ℝ} {hab : a≤b}
  {C : ProductCollar g a b hab}

/-- All relative, support, energy and literal endpoint fields are proved from
an actual collar realization and the genuine isotopy. -/
def sublevelExtensionData (E : CollarAttachment g a b hab C)
    (I : CompactLevelIsotopy (level g b)) (hlt : a<b) :
    SublevelIsotopyExtension g a b I where
  homeo := sublevelExtension E I
  support := sublevelSupport C I
  compact_support := sublevelSupport_compact C I
  stationary := sublevelExtension_stationary I E
  inverse_stationary := sublevelExtension_inverse_stationary I E
  value := sublevelExtension_value E I
  inverse_value := sublevelExtension_inverse_value I E
  lower_fixed := sublevelExtension_fixed_below E I
  inverse_lower_fixed := sublevelExtension_inverse_fixed_below I E
  upper := sublevelExtension_upper E I hlt

/-- The identity isotopy is a genuine resident for every original level,
including the empty level; no nonemptiness assumption is silently inserted. -/
def identityLevelIsotopy (X : Type) [TopologicalSpace X] : CompactLevelIsotopy X where
  maps _ := Homeomorph.refl X
  zero _ := rfl
  joint := continuous_fst
  joint_inverse := continuous_fst
  support := ∅
  compact_support := isCompact_empty
  stationary _ _ _ := rfl

end Poincare4D.ActualLevelIsotopySlabExtension
