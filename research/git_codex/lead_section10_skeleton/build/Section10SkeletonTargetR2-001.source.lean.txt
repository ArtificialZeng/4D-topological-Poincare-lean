import Section10GeometryR2

/-!
R2 conditional skeleton statements ONLY. Original theorem INCOMPLETE.
H1--H6 remain DESIGN-OPEN where supplier geometry has not been defined.
No geometric node, pairing nonsingularity or exchanged-boundary equality is proved.
-/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10SkeletonR2
open Section10Skeleton OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def H1TargetR2 (R : OriginalRealization U) (D : PendingGeometryR2 R) : Prop :=
  ∃ E : ImprovedEndsR2 R, D.protected_exchanges E

def H2TargetR2 (R : OriginalRealization U) (D : PendingGeometryR2 R)
    (E : ImprovedEndsR2 R) : Prop :=
  ∃ B : Blueprint R E.raw, D.lead_triad_interface E B ∧ D.blueprint_specs E B

/-- The pairing is D versus HONEST X + ACTUAL K components. The separate
ExchangedBoundaryIdentificationTargetR2 remains OPEN, not an extra H3 input. -/
def H3TargetR2 (R : OriginalRealization U) (D : PendingGeometryR2 R)
    {E : ImprovedEndsR2 R} (B : Blueprint R E.raw) : Prop :=
  ∃ T : MiddleTowersR2 B, (∀ i, (T.intersections i).Nonsingular) ∧ D.whitney_geometry E B T

/-- Type-level chosen returned maps; full contract is supplied by lead_threading_contract. -/
def H4TargetR2 (R : OriginalRealization U) (D : PendingGeometryR2 R)
    {E : ImprovedEndsR2 R} {B : Blueprint R E.raw} (T : MiddleTowersR2 B) : Prop :=
  ∃ H : ReturnedHandlesR2 T, D.lead_threading_contract E B T H

/-- Indexed by the actual returned-handle witness. Off-B/delta fields cannot be
removed by assigning a permissive interpretation to the remaining compatibility. -/
def H5TargetR2 (R : OriginalRealization U) (D : PendingGeometryR2 R)
    {E : ImprovedEndsR2 R} {B : Blueprint R E.raw} {T : MiddleTowersR2 B}
    (H : ReturnedHandlesR2 T) : Prop :=
  ∃ I : WhitneyActionR2 H, D.return_action_compatibility E B T H I

/-- Indexed by the actual action. Its removed/added sets are DEFINED by its maps. -/
def H6TargetR2 (R : OriginalRealization U) (D : PendingGeometryR2 R)
    {E : ImprovedEndsR2 R} {B : Blueprint R E.raw} {T : MiddleTowersR2 B}
    {H : ReturnedHandlesR2 T} (I : WhitneyActionR2 H) : Prop :=
  ∃ C : CancelledChunksR2 I, D.exchange_collars E B T H I C

def H7TargetR2 (R : OriginalRealization U) : Prop := H7Target R

/-- Specialized UNMARKED product for this terminal, NOT the fully relative
proper h-cobordism theorem extending prescribed side coordinates. -/
def H8TargetR2 (R : OriginalRealization U) : Prop := H8Target R

def OwnH7TargetR2 : Prop := OwnH7Target
def OwnH8TargetR2 : Prop := OwnH8Target
universe u
def H9TargetR2 : Prop := H9Target.{u}

end Poincare4D.Section10SkeletonR2
