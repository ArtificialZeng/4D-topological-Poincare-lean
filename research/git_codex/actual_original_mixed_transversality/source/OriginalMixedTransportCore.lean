import OriginalMixedTransportTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMixedTransversality
open Set Function
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (tangentTransport)
open ActualFixedSheetTransverseStep
open DifferentialGeometry.Topology (CellBoundary)

/-- Surjectivity in real dimension four forces complementary ranges of the
two actual complex-plane tangent maps. -/
theorem plane_ranges_complementary
    (A B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hs : Surjective (A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) -
      B.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) : IsCompl A.range B.range := by
  let D : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) - B.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hd : Module.finrank ℝ (ℂ × ℂ)=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Module.finrank_prod]
  have hi : Injective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs
  have hdis : Disjoint A.range B.range := by
    rw [Submodule.disjoint_def]
    intro z hzA hzB
    obtain ⟨u,hu⟩ := hzA
    obtain ⟨v,hv⟩ := hzB
    change A u=z at hu
    change B v=z at hv
    have he : D (u,v)=D (0,0) := by
      change A u-B v=A 0-B 0
      rw [hu,hv,map_zero,map_zero,sub_self,sub_self]
    have hu0 : u=0 := congrArg Prod.fst (hi he)
    simpa only [hu0,map_zero] using hu.symm
  have hsup : A.range ⊔ B.range=⊤ := by
    apply top_unique
    intro z _
    obtain ⟨⟨u,v⟩,huv⟩ := hs z
    change A u-B v=z at huv
    rw [←huv]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (show A u∈A.range from ⟨u,rfl⟩))
      (Submodule.mem_sup_right (show B v∈B.range from ⟨v,rfl⟩))
  exact ⟨hdis,codisjoint_iff.mpr hsup⟩

/-- Select a cover preimage only to lift the linear surjectivity witness.
The resulting derivative is at the ORIGINAL plane point y, and q need not
be immersive or have any chosen inverse. -/
theorem plane_mixed_surjective_of_sphere_cover
    {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d g : ℂ → X) (q : CellBoundary 3 → ℂ)
    (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff IPlane JFour ∞ g)
    (hq : ContMDiff SphereModel IPlane ∞ q)
    (C K : Set ℂ) (hcover : K⊆range q)
    (hreg : NativeMixedSurjectiveOn d (g ∘ q) (C ×ˢ univ)) :
    PlaneMixedSurjectiveOn d g (C ×ˢ K) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩ heq
  obtain ⟨s,hqs⟩ := hcover hy
  have hs := hreg (x,s) ⟨hx,mem_univ s⟩ (by simpa only [comp_apply,hqs] using heq)
  have hfst := mfderiv_comp (x,s) (hd.mdifferentiableAt (x:=x) (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt MixedModel IPlane Prod.fst (x,s))
  have hsnd := mfderiv_comp (x,s) ((hg.comp hq).mdifferentiableAt (x:=s) (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt MixedModel SphereModel Prod.snd (x,s))
  have hcomp := mfderiv_comp s (hg.mdifferentiableAt (x:=q s) (by simp))
    (hq.mdifferentiableAt (x:=s) (by simp))
  rw [hfst,hsnd,mfderiv_fst,mfderiv_snd,hcomp,hqs] at hs
  have hdplane := mfderiv_comp (x,y) (hd.mdifferentiableAt (x:=x) (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.fst (x,y))
  have hgplane := mfderiv_comp (x,y) (hg.mdifferentiableAt (x:=y) (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.snd (x,y))
  rw [hdplane,hgplane,mfderiv_fst,mfderiv_snd]
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d x
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour g y
  let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv SphereModel IPlane q s
  intro z
  obtain ⟨⟨u,v⟩,huv⟩ := hs z
  refine ⟨(u,Q v),?_⟩
  change A u - B (Q v)=z
  change A u - B (Q v)=z at huv
  exact huv

/-- Exact frozen target, including equality transport to the same native
target tangent fibre at every actual original mixed intersection. -/
theorem originalMixedTransportTarget_holds : originalMixedTransportTarget := by
  intro X _ _ _ d g q hd hg hq C K hcover hreg
  have hplane := plane_mixed_surjective_of_sphere_cover d g q hd hg hq C K hcover hreg
  refine ⟨hplane,?_⟩
  intro x hx y hy h
  have hs := hplane (x,y) ⟨hx,hy⟩ h.symm
  have hfst := mfderiv_comp (x,y) (hd.mdifferentiableAt (x:=x) (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.fst (x,y))
  have hsnd := mfderiv_comp (x,y) (hg.mdifferentiableAt (x:=y) (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.snd (x,y))
  rw [hfst,hsnd,mfderiv_fst,mfderiv_snd] at hs
  have ht : (tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)=
      mfderiv IPlane JFour g y := by
    ext v
    exact ActualLocalPairTransversality.tangentTransport_apply_native h _
  rw [ht]
  exact plane_ranges_complementary _ _ hs

end Poincare4D.ActualOriginalMixedTransversality
#print axioms Poincare4D.ActualOriginalMixedTransversality.originalMixedTransportTarget_holds
