import TransverseParallelSlices
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTransverseSphereCornerChart
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming NormalTubeParallelTransversality TransverseSphereIntersections

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)

/-- Every point of an actual full normal product tube is a native interior point.
The ambient regular level is allowed to have its genuine physical boundary. -/
theorem wholeTube_isInteriorPoint (w : NormalSphereProduct r) :
    (𝓡∂ 4).IsInteriorPoint (NormalTubeParallelTransversality.wholeTube O T w) := by
  apply ((NormalTubeParallelTransversality.wholeTube_smooth O T).mdifferentiableAt
    (by simp)).isInteriorPoint_of_surjective_mfderiv
  · rw [← wholeTubeDerivativeAt_eq O T w]
    exact (wholeTubeDerivativeAt O T w).surjective
  · exact BoundarylessManifold.isInteriorPoint

/-- The true normal coordinate on the original open tube, extended by zero
only to have an ambient function. All geometric uses stay inside O. -/
def ambientNormal (x : X) : E2 :=
  if hx : x∈O then (T.symm ⟨x,hx⟩).1.val else 0

theorem ambientNormal_apply (x : O) :
    ambientNormal O T x.val=(T.symm x).1.val := by
  simp only [ambientNormal, dite_eq_left x.property]

theorem ambientNormal_wholeTube (w : NormalSphereProduct r) :
    ambientNormal O T (NormalTubeParallelTransversality.wholeTube O T w)=w.1.val := by
  change ambientNormal O T (T w).val=w.1.val
  rw [ambientNormal_apply O T (T w)]
  rw [T.symm_apply_apply]

theorem ambientNormal_smoothAt {x : X} (hx : x∈O) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2) ∞ (ambientNormal O T) x := by
  apply (contMDiffAt_subtype_iff (x:=⟨x,hx⟩)).mp
  have hs : ContMDiff (𝓡∂ 4) 𝓘(ℝ,E2) ∞
      (fun z : O => (T.symm z).1.val) :=
    (normalBall_val_smooth r).comp (contMDiff_fst.comp T.symm.contMDiff)
  convert hs.contMDiffAt using 1
  funext z
  exact ambientNormal_apply O T z

/-- The normal zero locus is the literal original slice, throughout its tube. -/
theorem ambientNormal_eq_iff_mem_slice (a : NormalBall r) {x : X} (hx : x∈O) :
    ambientNormal O T x=a.val ↔ x∈range (normalSlice O T a) := by
  let z : O := ⟨x,hx⟩
  rw [ambientNormal_apply O T z]
  constructor
  · intro he
    have ha : (T.symm z).1=a := Subtype.ext he
    refine ⟨(T.symm z).2, ?_⟩
    change (T (a,(T.symm z).2)).val=x
    rw [← ha]
    exact congrArg Subtype.val (T.apply_symm_apply z)
  · rintro ⟨u,rfl⟩
    change (T.symm ⟨NormalTubeParallelTransversality.wholeTube O T (a,u),_⟩).1.val=a.val
    exact congrArg (fun w : NormalSphereProduct r => w.1.val) (T.symm_apply_apply (a,u))

set_option backward.isDefEq.respectTransparency false in
/-- The actual normal projection differential vanishes exactly in the original
sphere tangent directions of the SAME full tube. -/
theorem ambientNormal_derivative_eq_zero_iff (w : NormalSphereProduct r)
    (z : TangentSpace (𝓡∂ 4) (NormalTubeParallelTransversality.wholeTube O T w)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T)
      (NormalTubeParallelTransversality.wholeTube O T w) z=0 ↔
      ((wholeTubeDerivativeAt O T w).symm z).1=0 := by
  let D := wholeTubeDerivativeAt O T w
  have hnormal := (ambientNormal_smoothAt O T (T w).property).mdifferentiableAt (by simp)
  have hc := mfderiv_comp w hnormal
    ((NormalTubeParallelTransversality.wholeTube_smooth O T).mdifferentiableAt (by simp))
  have hcomp : (ambientNormal O T ∘ NormalTubeParallelTransversality.wholeTube O T)=
      (fun q : NormalSphereProduct r => q.1.val) := funext (ambientNormal_wholeTube O T)
  rw [hcomp,← wholeTubeDerivativeAt_eq O T w] at hc
  have hf := mfderiv_comp w ((normalBall_val_smooth r).mdifferentiableAt (by simp))
    ((contMDiff_fst : ContMDiff NormalProductModel 𝓘(ℝ,E2) ∞
      (Prod.fst : NormalSphereProduct r → NormalBall r)).mdifferentiableAt (by simp))
  rw [mfderiv_fst] at hf
  have he := (DFunLike.congr_fun hc (D.symm z)).symm
  change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T)
    (NormalTubeParallelTransversality.wholeTube O T w) (D (D.symm z))=_ at he
  rw [D.apply_symm_apply] at he
  have hep := DFunLike.congr_fun hf (D.symm z)
  change mfderiv NormalProductModel 𝓘(ℝ,E2) (fun q : NormalSphereProduct r => q.1.val) w
    (D.symm z)=_ at hep
  rw [he,hep]
  change openInclusionDerivative (I:=𝓘(ℝ,E2)) (normalBallOpen r) w.1
      ((D.symm z).1)=0 ↔ (D.symm z).1=0
  exact (openInclusionDerivative (I:=𝓘(ℝ,E2)) (normalBallOpen r) w.1).map_eq_zero_iff

set_option backward.isDefEq.respectTransparency false in
/-- Exact equality of the actual ambient normal kernel with the original
slice derivative range; no rank or chosen transverse subspace is assumed. -/
theorem ambientNormal_ker_eq_slice_range (a : NormalBall r) (u : CellBoundary 3) :
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)).ker=
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u).range := by
  ext z
  rw [LinearMap.mem_ker]
  change mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T)
    (NormalTubeParallelTransversality.wholeTube O T (a,u)) z=0 ↔ _
  rw [ambientNormal_derivative_eq_zero_iff O T (a,u),normalSlice_derivative]
  let D := wholeTubeDerivativeAt O T (a,u)
  constructor
  · intro hz
    refine ⟨(D.symm z).2,?_⟩
    change D (0,(D.symm z).2)=z
    have he : (0,(D.symm z).2)=D.symm z := Prod.ext hz.symm rfl
    exact (congrArg D he).trans (D.apply_symm_apply z)
  · rintro ⟨v,rfl⟩
    change (D.symm (D (0,v))).1=0
    rw [D.symm_apply_apply]

variable [IsManifold (𝓡∂ 4) ∞ X]
variable {s : ℝ} (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)

/-- Paired actual normal coordinates, centered on the two ORIGINAL slices. -/
def pairedNormal (a : NormalBall r) (b : NormalBall s) (x : X) : E2×E2 :=
  (ambientNormal O T x-a.val,ambientNormal Q S x-b.val)

theorem pairedNormal_smoothAt (a : NormalBall r) (b : NormalBall s)
    {x : X} (hxO : x∈O) (hxQ : x∈Q) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ,E2×E2) ∞ (pairedNormal O T Q S a b) x :=
  ((ambientNormal_smoothAt O T hxO).sub contMDiffAt_const).prodMk_space
    ((ambientNormal_smoothAt Q S hxQ).sub contMDiffAt_const)

/-- Actual transversality separates the kernels of the two genuine normal
projections in the SAME original ambient tangent fiber. -/
theorem paired_normal_linear_injective (a : NormalBall r) (b : NormalBall s)
    (u v : CellBoundary 3) (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h) :
    Injective ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)).prod
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u))) := by
  let A := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)
  let B := mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u)
  have hcast : ((equalTangentFiber (𝓡∂ 4) h.symm).toContinuousLinearMap).comp
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) v)=
      mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice Q S b) v := by
    apply ContinuousLinearMap.ext
    intro z
    exact equalTangentFiber_apply_model h.symm _
  have hdis : Disjoint A.ker B.ker := by
    dsimp only [A,B]
    rw [ambientNormal_ker_eq_slice_range O T a u,h,
      ambientNormal_ker_eq_slice_range Q S b v]
    have ht' := ht
    unfold MeetTransverseAt at ht'
    rw [hcast] at ht'
    exact ht'.disjoint
  apply (A.prod B).ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  apply Submodule.disjoint_def.mp hdis z
  · exact (congrArg Prod.fst hz : A z=0)
  · exact (congrArg Prod.snd hz : B z=0)

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the literal paired normal map is its pair of actual
normal differentials. The constants are the ORIGINAL two normal parameters. -/
theorem pairedNormal_derivative (a : NormalBall r) (b : NormalBall s)
    {x : X} (hxO : x∈O) (hxQ : x∈Q) :
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) (pairedNormal O T Q S a b) x :
      TangentSpace (𝓡∂ 4) x →L[ℝ] E2×E2)=
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) x).prod
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) x) := by
  have hA := ((ambientNormal_smoothAt O T hxO).mdifferentiableAt (by simp)).hasMFDerivAt
  have hB := ((ambientNormal_smoothAt Q S hxQ).mdifferentiableAt (by simp)).hasMFDerivAt
  have hAc := hA.sub (hasMFDerivAt_const (I:=𝓡∂ 4) (c:=a.val) x)
  have hBc := hB.sub (hasMFDerivAt_const (I:=𝓡∂ 4) (c:=b.val) x)
  simp only [sub_zero] at hAc hBc
  have hpair : HasMFDerivAt (𝓡∂ 4) 𝓘(ℝ,E2×E2) (pairedNormal O T Q S a b) x
      ((mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) x).prod
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) x)) :=
    ⟨hAc.1.prodMk hBc.1,hAc.2.prodMk hBc.2⟩
  exact hpair.mfderiv

/-- Actual paired normal coordinates have an invertible derivative at an
actual transverse meeting. No invertibility certificate is an input. -/
theorem pairedNormal_derivative_invertible (a : NormalBall r) (b : NormalBall s)
    (u v : CellBoundary 3) (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h) :
    (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2×E2) (pairedNormal O T Q S a b)
      (normalSlice O T a u)).IsInvertible := by
  have hxO : normalSlice O T a u∈O := (T (a,u)).property
  have hxQ : normalSlice O T a u∈Q := h ▸ (S (b,v)).property
  rw [pairedNormal_derivative O T Q S a b hxO hxQ]
  let N := (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal O T) (normalSlice O T a u)).prod
      (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u))
  let D := wholeTubeDerivativeAt O T (a,u)
  have hNi : Injective N := paired_normal_linear_injective O T Q S a b u v h ht
  have hEi : Injective (N.comp D.toContinuousLinearMap) := hNi.comp D.injective
  have hEs : Surjective (N.comp D.toContinuousLinearMap) :=
    (LinearMap.injective_iff_surjective (f:=(N.comp D.toContinuousLinearMap).toLinearMap)).mp hEi
  have hNs : Surjective N := by
    intro z
    obtain ⟨w,hw⟩ := hEs z
    exact ⟨D w,hw⟩
  exact ⟨(LinearEquiv.ofBijective N.toLinearMap ⟨hNi,hNs⟩).toContinuousLinearEquiv,rfl⟩

end Poincare4D.ActualTransverseSphereCornerChart
