import RepairedFiniteTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapFinitePlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualOriginalSameCapBoundaryFrame
open ActualIntegerFramingObstruction ActualUnitCapSelfPairPreservation ActualRepairedCapNativeLedger
open ActualDoublePointNormalForm ActualOriginalMixedTransversality
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The original product-source mixed derivative is the actual transported
nativeDifference at the common physical point, by the true chain rule. -/
theorem actual_plane_mixed_native_surjective (f g : ℂ → X)
    (hf : ContMDiff IPlane JFour ∞ f) (hg : ContMDiff IPlane JFour ∞ g)
    (C : Set ℂ) (ht : PlaneMixedSurjectiveOn f g (disk ×ˢ C))
    (x y : ℂ) (hx : x∈disk) (hy : y∈C) (heq : f x=g y) :
    Surjective (nativeDifference f g x y (f x) rfl heq.symm) := by
  have hs := ht (x,y) ⟨hx,hy⟩ heq
  have hfst := mfderiv_comp (x,y) (hf.mdifferentiableAt (x:=x) (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.fst (x,y))
  have hsnd := mfderiv_comp (x,y) (hg.mdifferentiableAt (x:=y) (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.snd (x,y))
  rw [hfst,hsnd,mfderiv_fst,mfderiv_snd] at hs
  intro w
  obtain ⟨p,hp⟩ := hs (show EuclideanSpace ℝ (Fin 4) from w)
  refine ⟨p,?_⟩
  have hp' :
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour f x) p.1 -
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour g y) p.2=
      (show EuclideanSpace ℝ (Fin 4) from w) := hp
  change tangentTransport rfl (mfderiv IPlane JFour f x p.1) -
    tangentTransport heq.symm (mfderiv IPlane JFour g y p.2)=w
  rw [transport_apply,transport_apply]
  exact hp'

/-- Real changed points land in the actual nested caller rooms. Unchanged
points use the OLD physical-interior fact; no old collar is copied. -/
theorem actual_repaired_cap_interior {cap g : ℂ → X} {C : Set ℂ}
    {hc : ContMDiff IPlane JFour ∞ cap}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ}
    {M : MarkedBoundaryFrame cap c beta}
    {Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma}
    {theta0 : Circle} {a : ℝ} {U : Set X} {caller : ℝ}
    (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller) (m : ℤ)
    (hOld : ∀ z∈disk,JFour.IsInteriorPoint (cap z))
    (hU : ∀ p∈U,JFour.IsInteriorPoint p) :
    ∀ z∈disk,JFour.IsInteriorPoint ((R.repaired.F.L m).capNew z) := by
  intro z hz
  by_cases heq : (R.repaired.F.L m).capNew z=cap z
  · rw [heq]
    exact hOld z hz
  · exact hU _ (R.room.subset_U (R.repaired.subset_U ((R.repaired.F.L m).changed_in_U z heq)))
end Poincare4D.ActualRepairedCapFinitePlumbing
