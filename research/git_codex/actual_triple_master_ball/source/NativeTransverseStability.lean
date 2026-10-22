import TripleMasterBallTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTripleMasterBall
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalPairTransversality
open FiniteNativePatchFamily CoreReembedding.WhitneyGeneralPosition TransverseSphereIntersections
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Complementary actual tangent ranges give a surjective difference map. -/
theorem pair_surjective_of_range_sup
    (A B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (h : A.range ⊔ B.range=⊤) :
    Surjective (pairedDerivative A B) := by
  intro z
  have hz : z∈A.range ⊔ B.range := by rw [h]; trivial
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hz
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨(u,-v),?_⟩
  simp only [pairedDerivative_apply,map_neg]
  change A u=a at hu
  change B v=b at hv
  rw [hu,hv,sub_neg_eq_add,hab]

/-- The original self-transversality really supplies the compact separated
pair derivative condition, without an extra successful transversality input. -/
theorem native_pair_surjective_on_separated
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (ht : NativeSelfTransverse d S) (ε : ℝ) (hε : 0<ε) :
    NativePairSurjectiveOn d ((S ×ˢ S)∩{p : ℂ × ℂ | ε≤dist p.1 p.2}) := by
  intro p hp heq
  have hne : p.1≠p.2 := by
    intro h
    have hdist : ε≤dist p.1 p.2 := hp.2
    rw [h,dist_self] at hdist
    exact (not_le_of_gt hε) hdist
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d p.1
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d p.2
  have hc := ht p.1 hp.1.1 p.2 hp.1.2 hne heq
  have hB : (tangentTransport heq.symm).toContinuousLinearMap.comp B=B := by
    ext v
    exact tangentTransport_apply_native heq.symm (B v)
  change Disjoint A.range ((tangentTransport heq.symm).toContinuousLinearMap.comp B).range ∧
    A.range ⊔ ((tangentTransport heq.symm).toContinuousLinearMap.comp B).range=⊤ at hc
  rw [hB] at hc
  have hs := pair_surjective_of_range_sup A B hc.2
  have hf := mfderiv_comp p (hd.mdifferentiableAt (x:=p.1) (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.fst p)
  have hg := mfderiv_comp p (hd.mdifferentiableAt (x:=p.2) (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.snd p)
  have he : ((show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (d ∘ Prod.fst) p) -
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (d ∘ Prod.snd) p))=pairedDerivative A B := by
    rw [hf,hg,mfderiv_fst,mfderiv_snd]
    apply ContinuousLinearMap.ext
    intro z
    change A z.1-B z.2=A z.1-B z.2
    rfl
  rw [he]
  exact hs

end Poincare4D.ActualTripleMasterBall
