import NormalizedQuotientMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalizedOpenQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualPrescribedGlobalCollisionNextSpec ActualPrescribedQuotientNextSpec
open ActualRelativeGermPlumbing ActualRelativeGermFinite
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy ActualGlobalPlumbingPasting

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}
  {Tn:PrescribedThickening d S O u} {P:IsolatedDoublePointPacket d S}
  {δ ρ:ℝ} {J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ}
  {K:Diff} {Ω:Set ℂ} {r:ℝ}

/-- The literal image of H ∘ K, with the same actual full parameter domain. -/
def actualImageHomeomorph (A:NormalizedRealization Tn P J K Ω r) :
    NormalizedQuotient Tn P J K Ω r ≃ₜ ((Tn.H ∘ K) '' pulledParameters K Ω r) :=
  A.E.trans (Homeomorph.setCongr A.image_eq.symm)

theorem actualImageHomeomorph_forward (A:NormalizedRealization Tn P J K Ω r)
    (p:pulledParameters K Ω r) :
    (actualImageHomeomorph A (Quotient.mk _ p)).val=(Tn.H ∘ K) p.val := A.forward p

theorem actualImageHomeomorph_inverse (A:NormalizedRealization Tn P J K Ω r)
    (y:(Tn.H ∘ K) '' pulledParameters K Ω r) (p:pulledParameters K Ω r)
    (hp:(Tn.H ∘ K) p.val=y.val) :
    (actualImageHomeomorph A).symm y=Quotient.mk _ p := by
  have he : actualImageHomeomorph A (Quotient.mk _ p)=y :=
    Subtype.ext ((actualImageHomeomorph_forward A p).trans hp)
  exact (congrArg (actualImageHomeomorph A).symm he).symm.trans
    ((actualImageHomeomorph A).symm_apply_apply _)

theorem actualImageHomeomorph_frontier (A:NormalizedRealization Tn P J K Ω r)
    (p:pulledParameters K Ω r) (hp:p.val.1∈frontier S) :
    (actualImageHomeomorph A (Quotient.mk _ p)).val=Tn.H p.val := A.frontier_mark p hp

/-- Preservation of the large Tn domain only implies the pullback of the smaller
product lies in that large domain; it does not imply the smaller product invariant. -/
theorem pulled_domain_subset_original {ι:Type*} {F:ι→ℝ→Diff}
    {R Q:ι→Set (ℂ × ℂ)}
    (A:FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (hΩ:Ω⊆Tn.omega) (hr:r≤Tn.radius) (t:ℝ) :
    pulledParameters (A.K t) Ω r⊆Tn.omega ×ˢ ball (0:ℂ) Tn.radius := by
  intro p hp
  have hm : A.K t p∈Tn.omega ×ˢ ball (0:ℂ) Tn.radius :=
    ⟨hΩ hp.1,hp.2.trans_le hr⟩
  have hback := (A.preserves t).2 hm
  simpa only [Diffeomorph.symm_apply_apply] using hback

theorem actual_pulled_map_smooth {ι:Type*} {F:ι→ℝ→Diff}
    {R Q:ι→Set (ℂ × ℂ)}
    (A:FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (hΩ:Ω⊆Tn.omega) (hr:r≤Tn.radius) (t:ℝ) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ (Tn.H ∘ A.K t)
      (pulledParameters (A.K t) Ω r) :=
  (newMap_smooth Tn A t).mono (pulled_domain_subset_original A hΩ hr t)

theorem actual_pulled_map_rank {ι:Type*} {F:ι→ℝ→Diff}
    {R Q:ι→Set (ℂ × ℂ)}
    (A:FiniteAssembly F R Q S (Tn.omega ×ˢ ball (0:ℂ) Tn.radius))
    (hΩ:Ω⊆Tn.omega) (hr:r≤Tn.radius) (t:ℝ) (p:ℂ × ℂ)
    (hp:p∈pulledParameters (A.K t) Ω r) :
    Injective (mfderiv (IPlane.prod IPlane) JFour (Tn.H ∘ A.K t) p) :=
  newMap_rank Tn A t p (pulled_domain_subset_original A hΩ hr t hp)

end Poincare4D.ActualNormalizedOpenQuotient
