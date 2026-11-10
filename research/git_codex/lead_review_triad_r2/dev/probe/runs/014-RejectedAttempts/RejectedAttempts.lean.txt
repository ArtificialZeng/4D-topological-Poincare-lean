import VacuityChecks
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.Section10Skeleton Poincare4D.Section10SkeletonR2
open IndependentR2Review
noncomputable section
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
-- Expected compilation failure: the old boundary update on the new triad record.
def rejectedErase {Z : CompactTriadInterface.CompactTriad U}
    {D : CompactTriadInterface.RelativeFiltration Z} {H : CompactTriadInterface.HandleHomology D}
    (S : CompactTriadInterface.RevisedSphereRecord D H) : CompactTriadInterface.RevisedSphereRecord D H :=
  {S with boundary := 0}
-- Expected compilation failure: the old unaugmented rank witness.
example {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
    (T : MiddleTowersR2 B) (i : ℕ) : (B.Xhandles i).three = (B.Xhandles i).two := by
  simpa using (T.pairing i).finrank_eq
-- Expected compilation failure: identity container lacks mandatory action data.
def rejectedIdentity {R : OriginalRealization U} {E : ImprovedEnds R} {B : Blueprint R E}
    {T : MiddleTowersR2 B} (H : ReturnedHandlesR2 T) : WhitneyActionR2 H where
  Bmove := fun _ => identityAmbient
  Xmove := fun _ => identityAmbient
  Bsupport := by intro i; simp [identityAmbient]
  Xsupport := by intro i; simp [identityAmbient]
  local_supports := by intro x; refine ⟨univ, Filter.univ_mem, ?_⟩; simp [identityAmbient]
  Bboundary := by intro i t x hx; rfl
  Xboundary := by intro i t x hx; rfl
  Blevel := by intro i t; simp [identityAmbient]
  Xlevel := by intro i t; simp [identityAmbient]
