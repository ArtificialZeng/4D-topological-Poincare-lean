import LocalPairTransversalityTarget
import PairedDerivativeEquiv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalPairTransversality
open ManifoldRelativeImmersion ActualImmersionSelfPairs TransverseSphereIntersections
open CoreReembedding.WhitneyGeneralPosition

/-- A surjective actual 2+2 dimensional difference derivative is an
isomorphism, so its two plane derivatives have complementary ranges. -/
theorem complementary_of_pair_surjective
    (A B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hsur : Surjective (pairedDerivative A B)) :
    Injective A ∧ Injective B ∧ Disjoint A.range B.range ∧ A.range ⊔ B.range=⊤ := by
  have hdim : Module.finrank ℝ (ℂ × ℂ)=Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Module.finrank_prod]
  have hi : Injective (pairedDerivative A B) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur
  have hA : Injective A := by
    intro u v h
    have h' : pairedDerivative A B (u,0)=pairedDerivative A B (v,0) := by
      simpa only [pairedDerivative_apply,map_zero,sub_zero] using h
    exact congrArg Prod.fst (hi h')
  have hB : Injective B := by
    intro u v h
    have h' : pairedDerivative A B (0,u)=pairedDerivative A B (0,v) := by
      simp only [pairedDerivative_apply,map_zero,h]
    exact congrArg Prod.snd (hi h')
  refine ⟨hA,hB,?_,?_⟩
  · rw [Submodule.disjoint_def]
    intro z hzA hzB
    obtain ⟨u,hu⟩ := hzA
    obtain ⟨v,hv⟩ := hzB
    change A u=z at hu
    change B v=z at hv
    have hzero : pairedDerivative A B (u,v)=pairedDerivative A B (0,0) := by
      simp only [pairedDerivative_apply,hu,hv,map_zero,sub_self]
    have hu0 : u=0 := congrArg Prod.fst (hi hzero)
    simpa only [hu0,map_zero] using hu.symm
  · apply top_unique
    intro z _
    obtain ⟨⟨u,v⟩,huv⟩ := hsur z
    rw [←huv,pairedDerivative_apply]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (show A u∈A.range from ⟨u,rfl⟩))
      (Submodule.mem_sup_right (show B v∈B.range from ⟨v,rfl⟩))

/-- Equality-certified tangent transport acts as the identity on the common
underlying native coordinate vector space. This does not identify distinct
image points without their explicit equality proof. -/
theorem tangentTransport_apply_native
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {a b : X} (h : a=b) (v : EuclideanSpace ℝ (Fin 4)) :
    tangentTransport h v=v := by
  cases h
  rfl

theorem native_complementary_of_surjective
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (V : Set (ℂ × ℂ)) (hV : NativePairSurjectiveOn β V) :
    NativePairComplementaryOn β V := by
  intro p hp h
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour β p.1
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour β p.2
  have hfp : MDifferentiableAt (IPlane.prod IPlane) IPlane (Prod.fst : ℂ × ℂ → ℂ) p := mdifferentiableAt_fst
  have hsp : MDifferentiableAt (IPlane.prod IPlane) IPlane (Prod.snd : ℂ × ℂ → ℂ) p := mdifferentiableAt_snd
  have hfst := mfderiv_comp p (hβ.mdifferentiableAt (x:=p.1) (by simp)) hfp
  have hsnd := mfderiv_comp p (hβ.mdifferentiableAt (x:=p.2) (by simp)) hsp
  have he : ((show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (β ∘ Prod.fst) p) -
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (β ∘ Prod.snd) p)) = pairedDerivative A B := by
    rw [hfst,hsnd,mfderiv_fst,mfderiv_snd]
    apply ContinuousLinearMap.ext
    intro z
    change A z.1-B z.2=A z.1-B z.2
    rfl
  have hs : Surjective (pairedDerivative A B) := by
    rw [←he]
    exact hV p hp h
  have hc := complementary_of_pair_surjective A B hs
  have ht : (tangentTransport h.symm).toContinuousLinearMap.comp B=B := by
    ext v
    exact tangentTransport_apply_native h.symm (B v)
  dsimp only
  change Injective A ∧ Injective ((tangentTransport h.symm).toContinuousLinearMap.comp B) ∧ _
  rw [ht]
  exact hc
end Poincare4D.ActualLocalPairTransversality
