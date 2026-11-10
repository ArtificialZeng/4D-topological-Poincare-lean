import Section10ActionR3
/-! EXPECTED REJECTION of the reviewer's coefficient-only forge; original theorem INCOMPLETE. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.Section10Skeleton Poincare4D.Section10SkeletonR3
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
-- The legacy update is valid, but cannot retain the R3 canonical export proof.
def erasedExport {Z : RelTriad U} {Q : Relative23 Z} (C : PresentationExportR3 Q) :
    PresentationExportR3 {Q with boundary := 0} := {C with incidence_eq := C.incidence_eq}
-- The reviewer's final change/simp forgery cannot replace canonical incidence by q.
example {Z : RelTriad U} {Q : Relative23 Z} {K : Section10SkeletonR2.KFamilyR2 U}
    {i : ℕ} {S : Set (W U)} {F : Section10SkeletonR2.XSystemR2 Q K i S}
    (q : Section10SkeletonR2.SignedIntersectionsR2 F) {Zc : RelTriad U} {Qc : Relative23 Zc}
    (C : PresentationExportR3 Qc) (d : Fin Qc.three ≃ Fin Q.three)
    (a : Fin Qc.two ≃ Section10SkeletonR2.AIndexR2 Q K i) :
    ExchangedBoundaryIdentificationTargetR3 q C d a := by
  intro v j
  change q.intersectionMap (fun k => v (d (d.symm k))) (a (a.symm j)) = q.intersectionMap v j
  simp
