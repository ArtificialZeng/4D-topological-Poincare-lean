import NormalizedCompatibleMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalizedPrescribedCompatibleData
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualRelativeGermPlumbing ActualDoublePointNormalForm
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion
open OriginalRawGenericWhitneyFilling ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualFinitePlumbingRooms ActualRelativeGermFinite ActualGlobalPlumbingCompatibility
open ActualTriangularPlumbingIsotopy

open ActualSelectedTriangularNormalization ActualSelectedPrescribedSigns
open ActualSourceNormalTransport ActualFrameFromThickening

variable {X:Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

/-- Retain an upstream selected pair of finite source changes. The local
canonical equations are precisely its already proved endpoint output; no
second invocation of global normalization occurs in this composer. -/
theorem normalizedCompatibleOutput_of_second_stage
    (hd:ContMDiff IPlane JFour ∞ d) (hS:IsCompact S)
    (hi:∀z∈S,JFour.IsInteriorPoint (d z))
    (hu:ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩:TangentBundle JFour X)) O)
    (Tn:PrescribedThickening d S O u) (P:IsolatedDoublePointPacket d S)
    {ι κ:Type*} {F:ι→ℝ→Diff} {G:κ→ℝ→Diff}
    {R Q:ι→Set (ℂ × ℂ)} {R' Q':κ→Set (ℂ × ℂ)}
    (Z:FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (A:FiniteAssembly G R' Q' S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (δ ε:ℝ) (hδ:0<δ) (hε:0<ε)
    (hsource:∀i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
      sourceClosedBall i.val.val.2 δ⊆interior S)
    (σ:P.representatives→Bool)
    (hleft:∀i:P.representatives,∀p∈branchCore ε,
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.1 p)=
        H0 (P.normal_form i) ((canonicalChange (σ i)).Lambda p))
    (hright:∀i:P.representatives,∀p∈branchCore ε,
      secondStageMap Tn Z.K A.K 1 (shift i.val.val.2 p)=
        H1 (P.normal_form i) ((canonicalChange (σ i)).Lambda p)) :
    normalizedCompatibleOutput hd hi hu Tn P δ ε (secondStageChange Z.K A.K 1) σ := by
  obtain ⟨E,hEΩ,hEρ,hEH,hcols,V,hV,hfront,hVE,hfixed,hHeq,hveq⟩:=
    transported_second_stage hd hS hi hu Tn Z A
  obtain ⟨Gcan,hGE,hGH,hGΩ,hGρ,hGρε,hGδ,hGδε,hjets,htrans⟩:=
    compatible_from_actual_free hd P E δ ε hδ hε hsource σ
      (by intro i p hp;rw [hEH];exact hleft i p hp)
      (by intro i p hp;rw [hEH];exact hright i p hp)
  exact ⟨E,hEΩ,hEρ,hEH,hcols,V,hV,hfront,hVE,hfixed,hHeq,hveq,
    Gcan,hGE,hGH.trans hEH,hGΩ,hGρ,hGρε,hGδ,hGδε,hjets,htrans⟩

end Poincare4D.ActualNormalizedPrescribedCompatibleData
#print axioms Poincare4D.ActualNormalizedPrescribedCompatibleData.normalizedCompatibleOutput_of_second_stage
