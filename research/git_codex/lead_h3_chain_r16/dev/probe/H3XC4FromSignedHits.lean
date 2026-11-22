import H3XC4Counts

/-! Assembly of the final R5 pass after the native standard charts are supplied. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3X
open OriginalCountableMorseDecomposition Section10Skeleton H2F H2R5 H2R5PortBridge H3 Matrix
open Thm51Rows34.R2 (intersectionSign)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {a : H3aCertificateR3 T} {f : PassBasis T}

private abbrev finalFintype (G : FinalSignedFamily a f) (i : ℕ)
    (k : DIndex (B := B) i) (α : AIndex T i) :
    Fintype (SheetIntersection (finalNorm G) i k α) := by
  letI := (G i).hits.finite k α
  exact Fintype.ofEquiv _ (finalHitEquiv G i k α)

private theorem final_transferred_counts (G : FinalSignedFamily a f) (i : ℕ)
    (k : DIndex (B := B) i) (α : AIndex T i) :
    letI := finalFintype G i k α
    (∑ p : SheetIntersection (finalNorm G) i k α,
      intersectionSign ((G i).hits.D k) ((a.xsys i).orient.A α) p.d p.ap) =
      if k = ((finalNorm G).matching i).symm α then 1 else 0 := by
  letI := finalFintype G i k α
  letI := (G i).hits.finite k α
  calc
    _ = (G i).hits.table.entry k α :=
      Fintype.sum_equiv (finalHitEquiv G i k α).symm _ _ (fun _ => rfl)
    _ = _ := final_signed_delta G i k α

/-- C4 locality requiring the named standard transverse chart in the ambient W. -/
def FinalTransverseChartLeaf (G : FinalSignedFamily a f) : Prop :=
  ∀ i k α (p : SheetIntersection (finalNorm G) i k α),
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (T.M2 i)
      (Subtype.val '' range (ascending T i α))
      (Subtype.val '' range ((finalNorm G).descending i k))
      ((finalNorm G).descending i k p.d).val)

def postGeometryOfCalibrated (G : FinalSignedFamily a f) (charts : FinalTransverseChartLeaf G) :
    PostPassGeometry a (finalNorm G) where
  passedD i k := (G i).hits.D k
  passedD_regular i k := (G i).hits.D_regular k
  finite := finalFintype G
  on_main i k α p := (G i).hits.on_main k α ((finalHitEquiv G i k α).symm p)
  oriented i k α p := (G i).hits.oriented k α ((finalHitEquiv G i k α).symm p)
  standard i k := finalHitEquiv G i k _ (finalPositive G i k)
  standard_positive i k := finalPositive_sign G i k
  chart := charts
  count_delta := final_transferred_counts G

variable {seed : OriginalRealization U} {labels : Diagram106Labels}
  {I : AnchoredH3Input seed labels} {T₀ : RawMiddle I.read.blueprint.core}

def passAtR5_of_calibrated (m : MiddleAtR5 I T₀) {f₀ : PassBasis T₀}
    (G : FinalSignedFamily m.a f₀) (charts : FinalTransverseChartLeaf G) :
    PassAtR5 I T₀ m where
  N := finalNorm G
  C := (postGeometryOfCalibrated G charts).configuration
  c := passCertificate I.draft.flow m.a f₀ (finalExports G) (postGeometryOfCalibrated G charts)
  provenance := g0pass_of_geometry I.draft.flow m.a f₀
    (finalExports G) (postGeometryOfCalibrated G charts)

#print axioms signed_entry_has_positive
#print axioms final_signed_delta
#print axioms postGeometryOfCalibrated
#print axioms passAtR5_of_calibrated
end Poincare4D.H3X
