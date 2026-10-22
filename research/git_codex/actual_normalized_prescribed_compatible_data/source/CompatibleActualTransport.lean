import NormalizedCompatibleTarget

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

/-- Extract the new actual columns of the SAME two-stage map. Its compact
support lies in the clipped original full-source domain because it lies over
interior S. Thus no smaller-domain invariance is presumed. -/
theorem transported_second_stage
    (hd:ContMDiff IPlane JFour ∞ d) (hS:IsCompact S)
    (hi:∀z∈S,JFour.IsInteriorPoint (d z))
    (hu:ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩:TangentBundle JFour X)) O)
    (Tn:PrescribedThickening d S O u)
    {ι κ:Type*} {F:ι→ℝ→Diff} {G:κ→ℝ→Diff}
    {R Q:ι→Set (ℂ × ℂ)} {R' Q':κ→Set (ℂ × ℂ)}
    (Z:FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (A:FiniteAssembly G R' Q' S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius)) :
    ∃E:FreeImmersion d S,
      E.Omega=(prescribedFullFreeImmersion hd hi hu Tn).Omega ∧
      E.rho=Tn.radius ∧ E.H=Tn.H ∘ secondStageChange Z.K A.K 1 ∧
      (∀z∈E.Omega,
        E.v 0 z=mfderiv (IPlane.prod IPlane) JFour (Tn.H ∘ secondStageChange Z.K A.K 1) (z,0) (0,1) ∧
        E.v 1 z=mfderiv (IPlane.prod IPlane) JFour (Tn.H ∘ secondStageChange Z.K A.K 1) (z,0) (0,Complex.I)) ∧
      ∃V:Set ℂ,IsOpen V ∧ frontier S⊆V ∧ V⊆E.Omega ∧
        (∀z∈V,∀w:ℂ,secondStageChange Z.K A.K 1 (z,w)=(z,w) ∧
          (secondStageChange Z.K A.K 1).symm (z,w)=(z,w)) ∧
        (∀z∈V,∀w:ℂ,E.H (z,w)=Tn.H (z,w)) ∧
        (∀z∈V,E.v 0 z=u z ∧ E.v 1 z=Tn.second z) := by
  let Eold:=prescribedFullFreeImmersion hd hi hu Tn
  let Qall:Set (ℂ × ℂ):=(⋃j,Q j) ∪ ⋃k,Q' k
  have hQ:=secondStageChange_compact_support Z A
  have hsub:Qall⊆(Eold.Omega ×ˢ ball (0:ℂ) Eold.rho) ∩ (interior S ×ˢ (univ:Set ℂ)) := by
    intro p hp
    have hs:=hQ.2 hp
    exact ⟨⟨Eold.source_sub (interior_subset hs.2.1),hs.1.2⟩,hs.2⟩
  obtain ⟨E,hΩ,hρ,hH,hcols,V,hV,hfront,hVE,hfixed,hHeq,hveq⟩:=
    sourceNormalTransportTarget_holds X d S Eold (secondStageChange Z.K A.K 1) Qall
      hQ.1 hsub (fun p hp=>secondStageChange_outside Z A 1 p hp)
      (fun z=>(secondStageChange_axis Z A 1 z).1)
  refine ⟨E,hΩ,hρ,hH,?_,V,hV,?_,?_,hfixed,hHeq,?_⟩
  · intro z hz
    apply hcols z
    rwa [←hΩ]
  · intro z hz
    exact hfront ⟨hz,Eold.source_sub (hS.isClosed.frontier_subset hz)⟩
  · simpa only [hΩ] using hVE
  · intro z hz
    exact ⟨hveq 0 z hz,hveq 1 z hz⟩

end Poincare4D.ActualNormalizedPrescribedCompatibleData
#print axioms Poincare4D.ActualNormalizedPrescribedCompatibleData.transported_second_stage
