import NativeWhitneyCapFingerSignedDoublesTarget
import NativePairDerivativeAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (selfPairs NativeSelfTransverse tangentTransport)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

theorem native_transported_linear_eq {f : ℂ → X} {x y : ℂ} (h : f y = f x) :
    (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).toLinearMap :
      ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = (mfderiv IPlane JFour f y).toLinearMap := by
  apply LinearMap.ext
  intro u
  exact ActualLocalPairTransversality.tangentTransport_apply_native h (mfderiv IPlane JFour f y u)

theorem native_complement_swap (f : ℂ → X) {x y : ℂ} (h : f x = f y)
    (hForward : IsCompl (mfderiv IPlane JFour f x).range
      (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range)) :
    IsCompl (mfderiv IPlane JFour f y).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour f x)).range) := by
  change IsCompl (mfderiv IPlane JFour f x).toLinearMap.range
    (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).toLinearMap.range)
    at hForward
  rw [native_transported_linear_eq h]
  rw [native_transported_linear_eq h.symm] at hForward
  exact hForward.symm

/-- Whole-cap isolation and the old two sheet reads put every old
off-diagonal pair outside the compact moving support. -/
private theorem old_start_fiber_unique (g : ℂ → X) (K : Set ℂ)
    (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (B : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞)
    (hClean : K ∩ g ⁻¹' B.target ⊆ a.source ∪ b.source)
    (hStart : ∀ x ∈ a.source, startAxis (a x) ∈ B.source ∧ g x = B (startAxis (a x)))
    (hExit : ∀ x ∈ b.source, exitAxis (b x) ∈ B.source ∧ g x = B (exitAxis (b x)))
    {x y : ℂ} (hx : x ∈ a.source) (hy : y ∈ K) (h : g x = g y) : x = y := by
  have hyTarget : g y ∈ B.target := by
    rw [← h,(hStart x hx).2]
    exact B.map_source (hStart x hx).1
  rcases hClean ⟨hy,hyTarget⟩ with ha | hb
  · have hCoord := B.injOn (hStart x hx).1 (hStart y ha).1
      ((hStart x hx).2.symm.trans (h.trans (hStart y ha).2))
    exact a.injOn hx ha (congrArg Prod.snd hCoord)
  · have hCoord := B.injOn (hStart x hx).1 (hExit y hb).1
      ((hStart x hx).2.symm.trans (h.trans (hExit y hb).2))
    have hz := congrArg (fun w : ℂ × ℂ => w.1.re) hCoord
    norm_num [startAxis,exitAxis] at hz

/-- The old-pair clause uses the old native hypothesis only on the old pairs.
The added pairs already have their own complementary native tangent ranges. -/
theorem nativeSelfTransverse_of_finger_ledger
    (g f : ℂ → X) (K Pmove : Set ℂ) (newPairs : Set (ℂ × ℂ))
    (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (B : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) X ∞)
    (hClean : K ∩ g ⁻¹' B.target ⊆ a.source ∪ b.source)
    (hStart : ∀ x ∈ a.source, startAxis (a x) ∈ B.source ∧ g x = B (startAxis (a x)))
    (hExit : ∀ x ∈ b.source, exitAxis (b x) ∈ B.source ∧ g x = B (exitAxis (b x)))
    (hCompact : IsCompact Pmove) (hP : Pmove ⊆ a.source) (hFixed : EqOn f g Pmoveᶜ)
    (hPairs : selfPairs f K = selfPairs g K ∪ newPairs)
    (hNew : ∀ x y : ℂ, (x,y) ∈ newPairs → ∀ h : f x = f y,
      IsCompl (mfderiv IPlane JFour f x).range
        (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range)) :
    NativeSelfTransverse g K → NativeSelfTransverse f K := by
  intro hOld x hx y hy hne hf
  have hp : (x,y) ∈ selfPairs f K := ⟨hx,hy,hne,hf⟩
  rw [hPairs] at hp
  rcases hp with ho | hn
  · have hg : g x = g y := ho.2.2.2
    have hpx : x ∉ Pmove := fun h =>
      hne (old_start_fiber_unique g K a b B hClean hStart hExit (hP h) hy hg)
    have hpy : y ∉ Pmove := fun h =>
      hne (old_start_fiber_unique g K a b B hClean hStart hExit (hP h) hx hg.symm).symm
    have hGerm {z : ℂ} (hz : z ∉ Pmove) : f =ᶠ[𝓝 z] g := by
      filter_upwards [hCompact.isClosed.isOpen_compl.mem_nhds (show z ∈ Pmoveᶜ from hz)] with w hw
      exact hFixed hw
    have hDeriv {z : ℂ} (hz : z ∉ Pmove) :
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour f z) =
          (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour g z) :=
      (hGerm hz).mfderiv_eq.trans (by rfl)
    let U : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv IPlane JFour g x).toLinearMap
    let V : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      ((tangentTransport hg.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).toLinearMap
    let U' : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (mfderiv IPlane JFour f x).toLinearMap
    let V' : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      ((tangentTransport hf.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).toLinearMap
    have hU : U' = U := congrArg ContinuousLinearMap.toLinearMap (hDeriv hpx)
    have hV : V' = V := (native_transported_linear_eq hf.symm).trans
      ((congrArg ContinuousLinearMap.toLinearMap (hDeriv hpy)).trans
        (native_transported_linear_eq hg.symm).symm)
    have hs : Disjoint U.range V.range ∧ U.range ⊔ V.range = ⊤ := hOld x hx y hy hne hg
    change Disjoint U'.range V'.range ∧ U'.range ⊔ V'.range = ⊤
    rw [hU,hV]
    exact hs
  · have h := hNew x y hn hf
    exact ⟨h.disjoint,h.sup_eq_top⟩

end Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles

#print axioms Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles.nativeSelfTransverse_of_finger_ledger
