import NativeWhitneyCapFingerSignedDoublesAlgebra
import NativeWhitneyCapFingerSignedDoublesTransfer
import OriginalMixedTransportCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualImmersionSelfPairs (tangentTransport)
open ActualNativeChartMixedCoefficient
open ActualIntersectionSign (localSign localSign_swap)
open CoreReembedding
open CoreReembedding.ActualArcCassonTransport (exitAxis)
open CoreReembedding.StraightArcCassonMove (move exitSheet contDiff_move hasFDerivAt_exitSheet crossing_bijective)
open CoreReembedding.StraightArcWholeMove (opposite_crossing_signs)

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

private theorem chart_plane_coefficient_swap (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f : ℂ → X) {x y : ℂ} (h : f x = f y) :
    nativeChartPlaneCoefficient c f f y x h.symm = nativeChartPlaneCoefficient c f f x y h := by
  unfold nativeChartPlaneCoefficient
  rw [nativeChartPlaneSecond_eq_first,nativeChartPlaneSecond_eq_first]
  exact localSign_swap _ _

/-- Exact native complementarity and the signed coefficient are computed
for the actual terminal map in the same retained ambient chart. -/
theorem signedDoubles_of_fingerRead
    (g f : ℂ → X) (a b : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (B : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (Rsrc r : ℝ) (hr : 0 < r) (Pmove : Set ℂ)
    (hf : ContMDiff IPlane JFour ∞ f)
    (hab : Disjoint a.source b.source)
    (hRadius : 4*r < Rsrc) (hBall : closedBall (0 : ℂ) Rsrc ⊆ a.target ∩ b.target)
    (hTube : ∀ s ∈ Icc (0 : ℝ) (1+r^2), ∀ w : ℂ, ‖w‖ ≤ 4*r → ((s : ℂ),w) ∈ B.source)
    (hP : Pmove ⊆ a.source) (hFixed : EqOn f g Pmoveᶜ)
    (hMove : ∀ x ∈ a.source, move r hr 1 (a x) ∈ B.source ∧ f x = B (move r hr 1 (a x)))
    (hExit : ∀ x ∈ b.source, exitAxis (b x) ∈ B.source ∧ g x = B (exitAxis (b x)))
    (hFPlus : f (a.symm (r : ℂ)) = B (1,(r : ℂ)))
    (hFMinus : f (a.symm ((-r : ℝ) : ℂ)) = B (1,((-r : ℝ) : ℂ)))
    (hEPlus : f (b.symm ((r : ℂ) * Complex.I)) = B (1,(r : ℂ)))
    (hEMinus : f (b.symm (((-r : ℝ) : ℂ) * Complex.I)) = B (1,((-r : ℝ) : ℂ))) :
    let uPlus := a.symm (r : ℂ)
    let uMinus := a.symm ((-r : ℝ) : ℂ)
    let vPlus := b.symm ((r : ℂ) * Complex.I)
    let vMinus := b.symm (((-r : ℝ) : ℂ) * Complex.I)
    let qPlus := B (1, (r : ℂ))
    let qMinus := B (1, ((-r : ℝ) : ℂ))
    let newPairs : Set (ℂ × ℂ) := {(uPlus,vPlus), (vPlus,uPlus), (uMinus,vMinus), (vMinus,uMinus)}
    let c := B.symm
    qPlus ∈ B.target ∧ qMinus ∈ B.target ∧
    c qPlus = (1, (r : ℂ)) ∧ c qMinus = (1, ((-r : ℝ) : ℂ)) ∧
    (∀ x y : ℂ, (x,y) ∈ newPairs → ∀ h : f x = f y,
      IsCompl (mfderiv IPlane JFour f x).range
        (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range)) ∧
    (∃ (hPlus : f uPlus = f vPlus) (hMinus : f uMinus = f vMinus),
      let sigmaPlus := nativeChartPlaneCoefficient c f f uPlus vPlus hPlus
      let sigmaMinus := nativeChartPlaneCoefficient c f f uMinus vMinus hMinus
      (sigmaPlus = 1 ∨ sigmaPlus = -1) ∧ sigmaMinus = -sigmaPlus ∧
      nativeChartPlaneCoefficient c f f vPlus uPlus hPlus.symm = sigmaPlus ∧
      nativeChartPlaneCoefficient c f f vMinus uMinus hMinus.symm = sigmaMinus) := by
  classical
  dsimp only
  let u (s : ℝ) := a.symm (s : ℂ)
  let v (s : ℝ) := b.symm ((s : ℂ) * Complex.I)
  let q (s : ℝ) := B (1, (s : ℂ))
  let c := B.symm
  let model (s : ℝ) := (fderiv ℝ (move r hr 1) (s : ℂ)).coprod
    (fderiv ℝ exitSheet ((s : ℂ) * Complex.I))
  let factor (s : ℝ) := (fderiv ℝ a (u s)).toLinearMap.det * (fderiv ℝ b (v s)).toLinearMap.det
  let newPairs : Set (ℂ × ℂ) := {(u r,v r), (v r,u r), (u (-r),v (-r)), (v (-r),u (-r))}
  have hPlus : r = r ∨ r = -r := Or.inl rfl
  have hMinus : -r = r ∨ -r = -r := Or.inr rfl
  have hNorm (s : ℝ) (hs : s = r ∨ s = -r) : ‖(s : ℂ)‖ = r := by
    rcases hs with e | e <;> rw [e,Complex.norm_real,Real.norm_eq_abs]
    · exact abs_of_pos hr
    · rw [abs_neg,abs_of_pos hr]
  have hArgA (s : ℝ) (hs : s = r ∨ s = -r) : (s : ℂ) ∈ a.target := by
    apply (hBall ?_).1
    rw [mem_closedBall,dist_zero_right,hNorm s hs]
    linarith
  have hArgB (s : ℝ) (hs : s = r ∨ s = -r) : (s : ℂ) * Complex.I ∈ b.target := by
    apply (hBall ?_).2
    rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_I,mul_one,hNorm s hs]
    linarith
  have hu (s : ℝ) (hs : s = r ∨ s = -r) : u s ∈ a.source := a.map_target (hArgA s hs)
  have hv (s : ℝ) (hs : s = r ∨ s = -r) : v s ∈ b.source := b.map_target (hArgB s hs)
  have huRead (s : ℝ) (hs : s = r ∨ s = -r) : a (u s) = (s : ℂ) :=
    a.toOpenPartialHomeomorph.right_inv (hArgA s hs)
  have hvRead (s : ℝ) (hs : s = r ∨ s = -r) : b (v s) = (s : ℂ) * Complex.I :=
    b.toOpenPartialHomeomorph.right_inv (hArgB s hs)
  have hCoord (s : ℝ) (hs : s = r ∨ s = -r) : (1,(s : ℂ)) ∈ B.source := by
    apply hTube 1 (by constructor <;> nlinarith [sq_nonneg r])
    rw [hNorm s hs]
    linarith
  have hAtU (s : ℝ) (hs : s = r ∨ s = -r) : f (u s) = q s := by
    rcases hs with e | e
    · subst s
      exact hFPlus
    · subst s
      exact hFMinus
  have hTarget (s : ℝ) (hs : s = r ∨ s = -r) : q s ∈ B.target :=
    B.map_source (hCoord s hs)
  have hUHit (s : ℝ) (hs : s = r ∨ s = -r) : f (u s) ∈ c.source := by
    rw [hAtU s hs]
    exact hTarget s hs
  have hUMove (s : ℝ) (hs : s = r ∨ s = -r) :
      (fun z => c (f z)) =ᶠ[𝓝 (u s)] move r hr 1 ∘ a := by
    filter_upwards [a.open_source.mem_nhds (hu s hs)] with z hz
    have h := hMove z hz
    exact (congrArg c h.2).trans (B.toOpenPartialHomeomorph.left_inv h.1)
  have hVExit (s : ℝ) (hs : s = r ∨ s = -r) :
      (fun z => c (f z)) =ᶠ[𝓝 (v s)] exitSheet ∘ b := by
    filter_upwards [b.open_source.mem_nhds (hv s hs)] with z hz
    have hFix : f z = g z := hFixed (fun hp => Set.disjoint_left.1 hab (hP hp) hz)
    have h := hExit z hz
    exact (congrArg c (hFix.trans h.2)).trans (B.toOpenPartialHomeomorph.left_inv h.1)
  have hMoveDiff : Differentiable ℝ (move r hr 1) :=
    ((contDiff_move r hr).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hUCoord (s : ℝ) (hs : s = r ∨ s = -r) :
      nativeChartPlaneFirst c f (u s) =
        (fderiv ℝ (move r hr 1) (s : ℂ)).comp (fderiv ℝ a (u s)) := by
    rw [nativeChartPlaneFirst_eq_fderiv c f hf (u s) (hUHit s hs),(hUMove s hs).fderiv_eq]
    have ha := (a.contMDiffOn.contMDiffAt (a.open_source.mem_nhds (hu s hs))).contDiffAt
    have h := fderiv_comp (u s) (hMoveDiff (a (u s))) (ha.differentiableAt (by simp))
    rw [huRead s hs] at h
    exact h
  have hVCoord (s : ℝ) (hs : s = r ∨ s = -r) (h : f (u s) = f (v s)) :
      nativeChartPlaneSecond c f f (u s) (v s) h =
        (fderiv ℝ exitSheet ((s : ℂ) * Complex.I)).comp (fderiv ℝ b (v s)) := by
    rw [nativeChartPlaneSecond_eq_fderiv c f f hf (u s) (v s) h (hUHit s hs),(hVExit s hs).fderiv_eq]
    have hb := (b.contMDiffOn.contMDiffAt (b.open_source.mem_nhds (hv s hs))).contDiffAt
    have hh := fderiv_comp (v s) (hasFDerivAt_exitSheet (b (v s))).differentiableAt
      (hb.differentiableAt (by simp))
    rw [hvRead s hs] at hh
    exact hh
  have hJoin (s : ℝ) (hs : s = r ∨ s = -r) (h : f (u s) = f (v s)) :
      (nativeChartPlaneFirst c f (u s)).coprod (nativeChartPlaneSecond c f f (u s) (v s) h) =
        (model s).comp ((fderiv ℝ a (u s)).prodMap (fderiv ℝ b (v s))) := by
    rw [hUCoord s hs,hVCoord s hs h,coprod_comp_sources]
  have hComp (s : ℝ) (hs : s = r ∨ s = -r) (h : f (u s) = f (v s)) :
      IsCompl (mfderiv IPlane JFour f (u s)).range
        (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f (v s))).range) := by
    let U : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour f (u s)
    let V : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f (v s))
    let dc : EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℂ × ℂ) := mfderiv JFour ICoord c (f (u s))
    have hdc := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
      c (by simp) (hUHit s hs)
    have hA := plane_chart_fderiv_invertible a (hu s hs)
    have hB := plane_chart_fderiv_invertible b (hv s hs)
    have hProd : Surjective ((fderiv ℝ a (u s)).prodMap (fderiv ℝ b (v s))) := by
      rintro ⟨x,y⟩
      obtain ⟨p,hp⟩ := hA.bijective.2 x
      obtain ⟨z,hz⟩ := hB.bijective.2 y
      exact ⟨(p,z),Prod.ext hp hz⟩
    have hModel : Bijective (model s) := crossing_bijective r hr s hs
    have hSurj : Surjective ((nativeChartPlaneFirst c f (u s)).coprod
        (nativeChartPlaneSecond c f f (u s) (v s) h)) := by
      rw [hJoin s hs h]
      exact hModel.2.comp hProd
    apply ActualOriginalMixedTransversality.plane_ranges_complementary U V
    intro z
    obtain ⟨⟨p,w⟩,hpw⟩ := hSurj (dc z)
    have hRead : dc (U p) + dc (V w) = dc z := hpw
    refine ⟨(p,-w),?_⟩
    change U p - V (-w) = z
    rw [map_neg,sub_neg_eq_add]
    apply hdc.bijective.1
    rwa [map_add]
  have hCoefficient (s : ℝ) (hs : s = r ∨ s = -r) (h : f (u s) = f (v s)) :
      nativeChartPlaneCoefficient c f f (u s) (v s) h =
        ((SignType.sign ((model s).toLinearMap.det * factor s) : SignType) : ℤ) := by
    unfold nativeChartPlaneCoefficient localSign
    rw [det_complex_joint_coprod,hJoin s hs h]
    change ((SignType.sign (((model s).toLinearMap.comp ((fderiv ℝ a (u s)).toLinearMap.prodMap
        (fderiv ℝ b (v s)).toLinearMap)).det) : SignType) : ℤ) = _
    rw [LinearMap.det_comp,LinearMap.det_prodMap]
  have hNew : ∀ x y : ℂ, (x,y) ∈ newPairs → ∀ h : f x = f y,
      IsCompl (mfderiv IPlane JFour f x).range
        (((tangentTransport h.symm).toContinuousLinearMap.comp (mfderiv IPlane JFour f y)).range) := by
    intro x y hp h
    simp only [newPairs,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq] at hp
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hComp r hPlus h
    · exact native_complement_swap f h.symm (hComp r hPlus h.symm)
    · exact hComp (-r) hMinus h
    · exact native_complement_swap f h.symm (hComp (-r) hMinus h.symm)
  refine ⟨hTarget r hPlus,hTarget (-r) hMinus,
    B.toOpenPartialHomeomorph.left_inv (hCoord r hPlus),
    B.toOpenPartialHomeomorph.left_inv (hCoord (-r) hMinus),hNew,?_⟩
  have hp : f (u r) = f (v r) := hFPlus.trans hEPlus.symm
  have hm : f (u (-r)) = f (v (-r)) := hFMinus.trans hEMinus.symm
  have hMP : (model r).toLinearMap.det < 0 := (opposite_crossing_signs r hr).1
  have hMM : 0 < (model (-r)).toLinearMap.det := by
    simpa only [model,Complex.ofReal_neg] using (opposite_crossing_signs r hr).2
  rcases source_det_product_uniform_sign a b r Rsrc hr hRadius hBall with h | h
  · have hdP : (model r).toLinearMap.det * factor r < 0 := mul_neg_of_neg_of_pos hMP h.1
    have hdM : 0 < (model (-r)).toLinearMap.det * factor (-r) := mul_pos hMM h.2
    have hP : nativeChartPlaneCoefficient c f f (u r) (v r) hp = -1 := by
      simpa only [sign_neg hdP,SignType.coe_neg_one] using hCoefficient r hPlus hp
    have hM : nativeChartPlaneCoefficient c f f (u (-r)) (v (-r)) hm = 1 := by
      simpa only [sign_pos hdM,SignType.coe_one] using hCoefficient (-r) hMinus hm
    refine ⟨hp,hm,Or.inr hP,?_,chart_plane_coefficient_swap c f hp,chart_plane_coefficient_swap c f hm⟩
    change nativeChartPlaneCoefficient c f f (u (-r)) (v (-r)) hm =
      -nativeChartPlaneCoefficient c f f (u r) (v r) hp
    simpa only [hP,neg_neg] using hM
  · have hdP : 0 < (model r).toLinearMap.det * factor r := mul_pos_of_neg_of_neg hMP h.1
    have hdM : (model (-r)).toLinearMap.det * factor (-r) < 0 := mul_neg_of_pos_of_neg hMM h.2
    have hP : nativeChartPlaneCoefficient c f f (u r) (v r) hp = 1 := by
      simpa only [sign_pos hdP,SignType.coe_one] using hCoefficient r hPlus hp
    have hM : nativeChartPlaneCoefficient c f f (u (-r)) (v (-r)) hm = -1 := by
      simpa only [sign_neg hdM,SignType.coe_neg_one] using hCoefficient (-r) hMinus hm
    refine ⟨hp,hm,Or.inl hP,?_,chart_plane_coefficient_swap c f hp,chart_plane_coefficient_swap c f hm⟩
    change nativeChartPlaneCoefficient c f f (u (-r)) (v (-r)) hm =
      -nativeChartPlaneCoefficient c f f (u r) (v r) hp
    simpa only [hP] using hM

end Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles

#print axioms Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles.signedDoubles_of_fingerRead
