import NativeCapFingerSurvivorRoomTarget
import ExteriorIsolation

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativeCapFingerSurvivorRoom
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (tangentTransport)

/-- Both compact support images miss the whole frontier of the same lens. -/
theorem nativeCapFingerSurvivorRoomTarget_holds : nativeCapFingerSurvivorRoomTarget := by
  intro X _ _ β g G R A Pmove K hPC hPA hAB hg hG hFixed hFront hLens W
  have hW : IsOpen W :=
    ((hPC.image hg).union (hPC.image (hG 1))).isClosed.isOpen_compl
  have hPK : Pmove ⊆ K := hPA.trans (hAB.trans ball_subset_closedBall)
  have hFrontLens : frontier complexLens ⊆ complexLens :=
    ActualOriginalDiskIsolation.compact_complexLens.isClosed.frontier_subset
  have hFrontW : β '' frontier complexLens ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    change β z ∉ g '' Pmove ∪ (G 1) '' Pmove
    rintro (⟨x,hx,he⟩ | ⟨x,hx,he⟩)
    · exact disjoint_left.mp hFront (hPA hx) ⟨z,hz,he.symm⟩
    · exact ((hLens x (hPK hx) z (hFrontLens hz)).mp he).1 (hPA hx)
  have hGerm (x : ℂ) (hx : x ∉ Pmove) (t : ℝ) : (G t) =ᶠ[𝓝 x] g := by
    filter_upwards [hPC.isClosed.isOpen_compl.mem_nhds (show x ∈ Pmoveᶜ from hx)] with y hy
    exact hFixed t hy
  have hOldOff (x : ℂ) (hx : g x ∈ W) : x ∉ Pmove := by
    intro hxP
    exact hx (Or.inl ⟨x,hxP,rfl⟩)
  have hRead (x : ℂ) (q : X) (hq : q ∈ W) : G 1 x = q ↔ g x = q := by
    constructor
    · intro he
      have hx : x ∉ Pmove := fun hx => hq (Or.inr ⟨x,hx,he⟩)
      exact (hFixed 1 hx).symm.trans he
    · intro he
      have hx : x ∉ Pmove := fun hx => hq (Or.inl ⟨x,hx,he⟩)
      exact (hFixed 1 hx).trans he
  have hImage : ((G 1) '' K) ∩ W = (g '' K) ∩ W := by
    ext q
    constructor
    · rintro ⟨⟨x,hx,he⟩,hq⟩
      exact ⟨⟨x,hx,(hRead x q hq).mp he⟩,hq⟩
    · rintro ⟨⟨x,hx,he⟩,hq⟩
      exact ⟨⟨x,hx,(hRead x q hq).mpr he⟩,hq⟩
  have hPreimage : (G 1) ⁻¹' W = g ⁻¹' W := by
    ext x
    change G 1 x ∈ W ↔ g x ∈ W
    constructor
    · intro hx
      have he := (hRead x (G 1 x) hx).mp rfl
      rw [he]
      exact hx
    · intro hx
      have he := (hRead x (g x) hx).mpr rfl
      rw [he]
      exact hx
  refine ⟨hW,hFrontW,hRead,hImage,hPreimage,congrArg (K ∩ ·) hPreimage,
    fun x hx => hGerm x (hOldOff x hx),?_⟩
  intro z hz x hx he
  have hxA := ((hLens x hx z hz).mp he).1
  have hxOff : x ∉ Pmove := fun h => hxA (hPA h)
  have hSame : G 1 x = g x := hFixed 1 hxOff
  refine ⟨hxA,hGerm x hxOff,hSame,?_,congrArg
    (fun q => complexLens ∩ β ⁻¹' {q}) hSame⟩
  intro hOldFiber
  ext y
  constructor
  · intro hy
    have hOld : y ∈ K ∩ g ⁻¹' {β z} :=
      ⟨hy.1,((hLens y hy.1 z hz).mp hy.2).2⟩
    rwa [hOldFiber] at hOld
  · intro hy
    have hxy : y = x := mem_singleton_iff.mp hy
    subst y
    exact ⟨hx,he⟩

/-- The cap derivative at a surviving source is read in the same equality-certified native fiber. -/
theorem nativeCapFingerSurvivorRightTangentTarget_holds :
    nativeCapFingerSurvivorRightTangentTarget := by
  intro X _ _ β g f z x hGerm hOld hNew
  let hOldPoint : g x = β z := hGerm.eq_of_nhds.symm.trans hNew
  have hOldCompl := hOld hOldPoint
  have hDerivative :
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour f x) =
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour g x) :=
    (hGerm.mfderiv_eq (I := IPlane) (I' := JFour)).trans (by rfl)
  have hRead (d : ℂ → X) (h : d x = β z) :
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour d x)).toLinearMap :
        ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = (mfderiv IPlane JFour d x).toLinearMap := by
    apply LinearMap.ext
    intro u
    exact ActualLocalPairTransversality.tangentTransport_apply_native h (mfderiv IPlane JFour d x u)
  change IsCompl (mfderiv IPlane JFour β z).toLinearMap.range
    (((tangentTransport hNew).toContinuousLinearMap.comp
      (mfderiv IPlane JFour f x)).toLinearMap.range)
  change IsCompl (mfderiv IPlane JFour β z).toLinearMap.range
    (((tangentTransport hOldPoint).toContinuousLinearMap.comp
      (mfderiv IPlane JFour g x)).toLinearMap.range) at hOldCompl
  rw [hRead f hNew, congrArg ContinuousLinearMap.toLinearMap hDerivative]
  rw [hRead g hOldPoint] at hOldCompl
  exact hOldCompl

end Poincare4D.ActualNativeCapFingerSurvivorRoom

#print axioms Poincare4D.ActualNativeCapFingerSurvivorRoom.nativeCapFingerSurvivorRoomTarget_holds
#print axioms Poincare4D.ActualNativeCapFingerSurvivorRoom.nativeCapFingerSurvivorRightTangentTarget_holds
