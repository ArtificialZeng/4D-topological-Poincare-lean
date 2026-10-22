import LocalSignedFiniteTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalSignedQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling

/-- Finite local half only, with the exact enumeration and every full port. -/
theorem finiteLocalSignedTarget_holds : finiteLocalSignedTarget := by
  intro X _ _ _ _ d S P G a r ha hr hba n κ sign hσ ψ hψ0 hA hB hc
  let C : ∀ i : P.representatives, LocalSignedComparison G i a r ha (sign (κ i)) ψ :=
    fun i => (actualLocalSignedTarget_holds X d S P G i a r ha hr hba (sign (κ i))
      (hσ i) ψ hψ0 hA hB hc).some
  let f : LocalPieces G a r → FiniteKinkPlumbing.LocalPatches sign :=
    Sigma.map κ (fun i => (C i).equiv)
  have hf : IsHomeomorph f :=
    IsHomeomorph.sigmaMap κ.bijective (fun i => (C i).equiv.isHomeomorph)
  refine ⟨hf.homeomorph,?_⟩
  intro i side u w
  have hs : (C i).sphere u = sphereTransport ψ a _ hA u := by
    apply Subtype.ext
    exact (C i).sphere_apply u
  have hd : (C i).disk w = setTransport ψ _ _ hB w := by
    apply Subtype.ext
    exact (C i).disk_apply w
  change (⟨κ i,(C i).equiv
      (Quotient.mk _ (localPortParameter G ha (⟨(i,side),(u,w)⟩ : Trace P a r)))⟩ :
      FiniteKinkPlumbing.LocalPatches sign) = _
  cases side
  · rw [(C i).left_port,hs,hd]
    rfl
  · rw [(C i).right_port,hs,hd]
    rfl

end Poincare4D.ActualLocalSignedQuotient
