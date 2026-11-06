import NativeWhitneyTwistSelfPairsTarget
import NativeWhitneyLowerTwistFitCalculus

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyTwistSelfPairs
open ActualBoundaryTwistStrip (Plane)
open ManifoldRelativeImmersion (JFour)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel lowerTwistBaseline)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistDiskRoom lowerTwistOriginalSource)
open ActualNativeWhitneyLowerTwistFit
open ActualNativeWhitneyGlobalIntegerTwist
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (selfPairs)

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The actual original room and the fitted patch contain no foot of an old
or new double point. The resulting pair equality retains the original germs. -/
theorem fitted_twist_selfPairs_and_germs
    (β : ℂ → X) (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (ε r δ : ℝ) (V sphereSheet forbidden : Set X) (m : ℤ)
    (hAxis : ∀ t ∈ ball (1/2 : ℝ) ε, ∀ s ∈ ball (0 : ℝ) ε,
      Ψ.symm (β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s)
    (hExt : Disjoint V (β '' (complexLens \ lowerTwistDiskRoom ε)))
    (G : GlobalIntegerTwistData β Ψ r V sphereSheet forbidden δ m) :
    let β' := lowerTwistActualDisk β Ψ δ m
    selfPairs β' complexLens = selfPairs β complexLens ∧
    (∀ p ∈ selfPairs β complexLens,
      p.1 ∉ lowerTwistActualDomain δ ∧ p.2 ∉ lowerTwistActualDomain δ ∧
      β' =ᶠ[𝓝 p.1] β ∧ β' =ᶠ[𝓝 p.2] β) := by
  dsimp only
  let β' := lowerTwistActualDisk β Ψ δ m
  let F := lowerTwistFitSource δ
  let J := lowerTwistFitInverse δ
  let U := lowerTwistActualDomain δ
  let fit := G.fit
  have hSupport : lowerTwistActualSupport δ ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    change lowerTwistFitInverse δ (lowerTwistFitSource δ q) ∈ lowerTwistFitDomain
    rw [fit.source_left_inv q]
    exact fit.support_in_domain hq
  have hGerm (z : ℂ) (hz : z ∉ U) : β' =ᶠ[𝓝 z] β :=
    G.exterior_germ z (fun hs => hz (hSupport hs))
  have hInside (z : ℂ) (hz : z ∈ complexLens) (hv : β z ∈ V) :
      z ∈ lowerTwistDiskRoom ε := by
    by_contra hout
    exact (Set.disjoint_left.mp hExt) hv ⟨z,⟨hz,hout⟩,rfl⟩
  have hOldInj : InjOn β (lowerTwistDiskRoom ε) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
    have h := congrArg (fun z : X => Ψ.symm z) he
    rw [hAxis u.1 hu.1 u.2 hu.2,hAxis v.1 hv.1 v.2 hv.2] at h
    have huv : u = v := Prod.ext
      (congrArg (fun p : LowerTwistSource => p.1.1) h)
      (congrArg (fun p : LowerTwistSource => p.2.1) h)
    exact congrArg lowerTwistOriginalSource huv
  have hOldCollision (x y : ℂ) (hx : x ∈ complexLens) (hy : y ∈ complexLens)
      (hxU : x ∈ U) (he : β x = β y) : x = y := by
    have hv : β x ∈ V := by
      rw [← G.homotopy_start x]
      exact (G.homotopy_room 0 x hxU).1
    exact hOldInj (hInside x hx hv) (hInside y hy (he ▸ hv)) he
  have hClosed (x : ℂ) (hx : x ∈ U) : J x ∈ lowerTwistFitClosed := by
    rw [← fit.closure_eq]
    exact subset_closure hx
  have hSide (x : ℂ) (hx : x ∈ U) (hLens : x ∈ complexLens) : 0 ≤ (J x).2 :=
    (fit.source_side (J x) hx).1.mp (by rw [fit.source_right_inv x]; exact hLens)
  have hRead (x : ℂ) (hx : x ∈ U) :
      β' x = lowerTwistFitMap Ψ δ m (J x) := by
    have h := G.model_read (J x) hx
    rw [fit.source_right_inv x] at h
    exact h
  have hOldOfImage (x : ℂ) (hx : x ∈ U) (hLens : x ∈ complexLens)
      (hImage : β' x ∈ β '' complexLens) : β' x = β x := by
    rw [hRead x hx] at hImage
    have hZeros := (fit.physical_original_disk (J x) (hClosed x hx)).mp hImage
    have hCut := lowerTwistFitCut_eq_baseline_of_two_zero m (J x) (hSide x hx hLens)
      hZeros.1 hZeros.2.1
    rw [hRead x hx,lowerTwistFitMap,hCut]
    exact ((fit.baseline (J x) (hClosed x hx)).1).trans (congrArg β (fit.source_right_inv x))
  have hNewCollision (x y : ℂ) (hx : x ∈ complexLens) (hy : y ∈ complexLens)
      (hxU : x ∈ U) (he : β' x = β' y) : x = y := by
    by_cases hyU : y ∈ U
    · have heModel := (hRead x hxU).symm.trans (he.trans (hRead y hyU))
      have hxy := fit.physical_injective ⟨hxU,hSide x hxU hx⟩ ⟨hyU,hSide y hyU hy⟩ heModel
      exact (fit.source_right_inv x).symm.trans ((congrArg F hxy).trans (fit.source_right_inv y))
    · have hyOld := (hGerm y hyU).eq_of_nhds
      have hxOld := hOldOfImage x hxU hx ⟨y,hy,(he.trans hyOld).symm⟩
      exact hOldCollision x y hx hy hxU (hxOld.symm.trans (he.trans hyOld))
  have hOldOut (p : ℂ × ℂ) (hp : p ∈ selfPairs β complexLens) :
      p.1 ∉ U ∧ p.2 ∉ U :=
    ⟨fun h => hp.2.2.1 (hOldCollision p.1 p.2 hp.1 hp.2.1 h hp.2.2.2),
      fun h => hp.2.2.1 ((hOldCollision p.2 p.1 hp.2.1 hp.1 h hp.2.2.2.symm).symm)⟩
  have hNewOut (p : ℂ × ℂ) (hp : p ∈ selfPairs β' complexLens) :
      p.1 ∉ U ∧ p.2 ∉ U :=
    ⟨fun h => hp.2.2.1 (hNewCollision p.1 p.2 hp.1 hp.2.1 h hp.2.2.2),
      fun h => hp.2.2.1 ((hNewCollision p.2 p.1 hp.2.1 hp.1 h hp.2.2.2.symm).symm)⟩
  constructor
  · ext p
    constructor
    · intro hp
      obtain ⟨h1,h2⟩ := hNewOut p hp
      exact ⟨hp.1,hp.2.1,hp.2.2.1,
        (hGerm p.1 h1).eq_of_nhds.symm.trans (hp.2.2.2.trans (hGerm p.2 h2).eq_of_nhds)⟩
    · intro hp
      obtain ⟨h1,h2⟩ := hOldOut p hp
      exact ⟨hp.1,hp.2.1,hp.2.2.1,
        (hGerm p.1 h1).eq_of_nhds.trans (hp.2.2.2.trans (hGerm p.2 h2).eq_of_nhds.symm)⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := hOldOut p hp
    exact ⟨h1,h2,hGerm p.1 h1,hGerm p.2 h2⟩

end Poincare4D.ActualNativeWhitneyTwistSelfPairs
#print axioms Poincare4D.ActualNativeWhitneyTwistSelfPairs.fitted_twist_selfPairs_and_germs
