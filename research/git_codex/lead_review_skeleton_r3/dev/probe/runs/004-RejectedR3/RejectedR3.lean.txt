import Section10SkeletonR3
set_option autoImplicit false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.Section10Skeleton Poincare4D.Section10SkeletonR3
namespace IndependentRejectedR3
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
-- Expected failure: erasing legacy coefficients cannot keep the export proof.
def eraseExport {Z : RelTriad U} {Q : Relative23 Z} (C : PresentationExportR3 Q) :
    PresentationExportR3 {Q with boundary := 0} := {C with incidence_eq := C.incidence_eq}
-- Expected failure: old final change/simp forgery on the canonical consumer.
example {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U}
    {i : ℕ} {S : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S}
    (q : Section10SkeletonR2.SignedIntersectionsR2 F) {Zc : RelTriad U} {Qc : Relative23 Zc}
    (C : PresentationExportR3 Qc) (d : Fin Qc.three ≃ Fin Q.three)
    (a : Fin Qc.two ≃ Section10SkeletonR2.AIndexR2 Q K i) :
    ExchangedBoundaryIdentificationTargetR3 q C d a := by
  intro v j
  change q.intersectionMap (fun k => v (d (d.symm k))) (a (a.symm j)) = q.intersectionMap v j
  simp
-- Expected failure: there is no independently stored trace field.
def eraseTrace {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {B : BlueprintR3 E} (T : RawMiddleR3 B) : RawMiddleR3 B :=
  {T with BhandleTrace := fun _ _ => ∅}
-- Expected failure: no coefficient/passes shortcut on raw T.
example {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {B : BlueprintR3 E} (T : RawMiddleR3 B) : True := by
  have h := T.pass_delta
  trivial

def identityAmbient : Section10SkeletonR2.AmbientIsotopyR2 U where
  map := fun _ => Homeomorph.refl _
  joint := continuous_snd
  inverse_joint := continuous_snd
  initial := fun _ => rfl
  support := ∅
  compact := isCompact_empty
  fixed_outside := fun _ _ _ => rfl
  bottom_fixed := fun _ _ => rfl
  top_fixed := fun _ _ => rfl
-- Expected failure: the old raw identity container is no Whitney action.
def identityAction {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {B : BlueprintR3 E} {T : RawMiddleR3 B} (N : PassNormalizationR3 T)
    {J : RequestFamilyR3 T} (H : ReturnedFamilyR3 J) (M : PrescribedMotionR3 H) :
    WhitneyActionR3 N H M where
  Bmove := fun _ => identityAmbient
  Xmove := fun _ => identityAmbient
  Bsupport := by intro i; simp [identityAmbient]
  Xsupport := by intro i; simp [identityAmbient]
  local_supports := by intro x; refine ⟨univ,Filter.univ_mem,?_⟩; simp [identityAmbient]
  Bboundary := by intro i t x hx; rfl
  Xboundary := by intro i t x hx; rfl
  Blevel := by intro i t; simp [identityAmbient]
  Xlevel := by intro i t; simp [identityAmbient]
end IndependentRejectedR3
