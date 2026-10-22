import ActualCornerPieces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality PrescribedLocalCornerPatch

theorem image_eq_of_agree (e : Plane≃ₜPlane) (f : Plane→Plane) (U : Set Plane)
    (he : EqOn e f U) : e '' U=f '' U := by
  apply subset_antisymm
  · rintro y ⟨x,hx,hxy⟩
    exact ⟨x,hx,(he hx).symm.trans hxy⟩
  · rintro y ⟨x,hx,hxy⟩
    exact ⟨x,hx,(he hx).trans hxy⟩

theorem zero_source_smooth {δ : ℝ} (hδ : δ≤1/8) :
    ContDiffOn ℝ ∞ (sourceCornerHomeoZero : Plane→Plane) (openSquare δ) ∧
      ContDiffOn ℝ ∞ (sourceCornerHomeoZero.symm : Plane→Plane)
        (sourceCornerHomeoZero '' openSquare δ) := by
  have hpol : ContDiff ℝ ∞ cornerSourceZero := by unfold cornerSourceZero; fun_prop
  have hx : ∀ w∈sourceCornerHomeoZero '' openSquare δ,w.1<(1/2:ℝ) := by
    rintro w ⟨z,hz,rfl⟩
    change z.1+z.2<(1/2:ℝ)
    linarith [hz.1.2,hz.2.2]
  refine ⟨hpol.contDiffOn.congr (fun z hz=>sourceCornerHomeoZero_eq hδ hz),?_⟩
  have hdiv : ContDiffOn ℝ ∞ (fun w : Plane=>w.2/(1-w.1))
      (sourceCornerHomeoZero '' openSquare δ) :=
    contDiffOn_snd.div (contDiffOn_const.sub contDiffOn_fst) (fun w hw=>by linarith [hx w hw])
  apply ((contDiffOn_fst.sub hdiv).prodMk hdiv).congr
  intro w hw
  have hh : (1/2:ℝ)≤1-w.1 := by linarith [hx w hw]
  apply Prod.ext
  · change w.1-w.2/max (1/2:ℝ) (1-w.1)=w.1-w.2/(1-w.1)
    rw [max_eq_right hh]
  · change w.2/max (1/2:ℝ) (1-w.1)=w.2/(1-w.1)
    rw [max_eq_right hh]

theorem one_source_smooth {δ : ℝ} (hδ : δ≤1/8) :
    ContDiffOn ℝ ∞ (sourceCornerHomeoOne : Plane→Plane) (openSquare δ) ∧
      ContDiffOn ℝ ∞ (sourceCornerHomeoOne.symm : Plane→Plane)
        (sourceCornerHomeoOne '' openSquare δ) := by
  have hpol : ContDiff ℝ ∞ cornerSourceOne := by unfold cornerSourceOne; fun_prop
  have hx : ∀ w∈sourceCornerHomeoOne '' openSquare δ,(1/2:ℝ)<w.1 := by
    rintro w ⟨z,hz,rfl⟩
    change (1/2:ℝ)<1-(z.1+z.2)
    linarith [hz.1.2,hz.2.2]
  refine ⟨hpol.contDiffOn.congr (fun z hz=>sourceCornerHomeoOne_eq hδ hz),?_⟩
  have hdiv : ContDiffOn ℝ ∞ (fun w : Plane=>w.2/w.1)
      (sourceCornerHomeoOne '' openSquare δ) :=
    contDiffOn_snd.div contDiffOn_fst (fun w hw=>by linarith [hx w hw])
  apply (((contDiffOn_const.sub contDiffOn_fst).sub hdiv).prodMk hdiv).congr
  intro w hw
  have hh : (1/2:ℝ)≤1-(1-w.1) := by linarith [hx w hw]
  apply Prod.ext
  · change 1-w.1-w.2/max (1/2:ℝ) (1-(1-w.1))=1-w.1-w.2/w.1
    rw [max_eq_right hh,show (1:ℝ)-(1-w.1)=w.1 by ring]
  · change w.2/max (1/2:ℝ) (1-(1-w.1))=w.2/w.1
    rw [max_eq_right hh,show (1:ℝ)-(1-w.1)=w.1 by ring]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Genuine derivative transport, not a topological-homeomorphism shortcut:
both directions are proved smooth on their actual open domains first. -/
theorem immersion_pullback_homeo (e : Plane≃ₜPlane) (U : Set Plane) (hU : IsOpen U)
    (he : ContDiffOn ℝ ∞ (e : Plane→Plane) U)
    (hi : ContDiffOn ℝ ∞ (e.symm : Plane→Plane) (e '' U))
    (K : Plane→X) (hK : ContMDiffOn planeModel (𝓡∂ 4) ∞ K U)
    (hr : ∀ z∈U,Injective (mfderiv planeModel (𝓡∂ 4) K z)) :
    ContMDiffOn planeModel (𝓡∂ 4) ∞ (K ∘ e.symm) (e '' U) ∧
      ∀ z∈e '' U,Injective (mfderiv planeModel (𝓡∂ 4) (K ∘ e.symm) z) := by
  have hmaps : MapsTo e.symm (e '' U) U := by
    rintro z ⟨w,hw,rfl⟩
    simpa only [e.symm_apply_apply] using hw
  have hN : IsOpen (e '' U) := e.isOpenMap _ hU
  have hmi : ContMDiffOn planeModel planeModel ∞ (e.symm : Plane→Plane) (e '' U) := hi.contMDiffOn
  refine ⟨hK.comp hmi hmaps,?_⟩
  intro z hz
  have hma := ((he.contMDiffOn (e.symm z) (hmaps hz)).contMDiffAt
    (hU.mem_nhds (hmaps hz))).mdifferentiableAt (by simp)
  have hmb := ((hmi z hz).contMDiffAt (hN.mem_nhds hz)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z hma hmb
  have hid : (e : Plane→Plane) ∘ e.symm=id := funext e.apply_symm_apply
  rw [hid,mfderiv_id] at hd
  have hl : LeftInverse (mfderiv planeModel planeModel e (e.symm z))
      (mfderiv planeModel planeModel e.symm z) := by
    intro v
    exact (DFunLike.congr_fun hd v).symm
  rw [mfderiv_comp z (((hK (e.symm z) (hmaps hz)).contMDiffAt
    (hU.mem_nhds (hmaps hz))).mdifferentiableAt (by simp)) hmb]
  exact (hr (e.symm z) (hmaps hz)).comp hl.injective

variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

theorem openSquare_mono {δ ε : ℝ} (h : δ≤ε) : openSquare δ⊆openSquare ε := by
  intro z hz
  constructor <;> constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]

/-- An actual immersed corner patch, now in the LENS source coordinates,
with literal whole-germ equality to the original K through the true chart. -/
theorem corner_zero_pullback {p : X} {A B : ℝ→X}
    (C : CornerPiece O T Q S a b p A B cornerSourceZero) :
    let H := C.map ∘ sourceCornerHomeoZero.symm
    ContMDiffOn planeModel (𝓡∂ 4) ∞ H (cornerSourceZero '' openSquare C.width) ∧
      (∀ z∈cornerSourceZero '' openSquare C.width,Injective (mfderiv planeModel (𝓡∂ 4) H z)) ∧
      ∀ z∈openSquare C.width,H (cornerSourceZero z)=C.map z := by
  have hsub := openSquare_mono C.width_le_radius
  have hs := zero_source_smooth C.width_le_eighth
  have H := immersion_pullback_homeo sourceCornerHomeoZero (openSquare C.width)
    (isOpen_Ioo.prod isOpen_Ioo) hs.1 hs.2 C.map (C.patch.smooth_open.mono hsub)
      (fun z hz=>C.frame.injective_derivative z (hsub hz))
  have him := image_eq_of_agree sourceCornerHomeoZero cornerSourceZero (openSquare C.width)
    (fun _ hz=>sourceCornerHomeoZero_eq C.width_le_eighth hz)
  rw [him] at H
  refine ⟨H.1,H.2,?_⟩
  intro z hz
  change C.map (sourceCornerHomeoZero.symm (cornerSourceZero z))=C.map z
  rw [←sourceCornerHomeoZero_eq C.width_le_eighth hz,sourceCornerHomeoZero.symm_apply_apply]

theorem corner_one_pullback {p : X} {A B : ℝ→X}
    (C : CornerPiece O T Q S a b p A B cornerSourceOne) :
    let H := C.map ∘ sourceCornerHomeoOne.symm
    ContMDiffOn planeModel (𝓡∂ 4) ∞ H (cornerSourceOne '' openSquare C.width) ∧
      (∀ z∈cornerSourceOne '' openSquare C.width,Injective (mfderiv planeModel (𝓡∂ 4) H z)) ∧
      ∀ z∈openSquare C.width,H (cornerSourceOne z)=C.map z := by
  have hsub := openSquare_mono C.width_le_radius
  have hs := one_source_smooth C.width_le_eighth
  have H := immersion_pullback_homeo sourceCornerHomeoOne (openSquare C.width)
    (isOpen_Ioo.prod isOpen_Ioo) hs.1 hs.2 C.map (C.patch.smooth_open.mono hsub)
      (fun z hz=>C.frame.injective_derivative z (hsub hz))
  have him := image_eq_of_agree sourceCornerHomeoOne cornerSourceOne (openSquare C.width)
    (fun _ hz=>sourceCornerHomeoOne_eq C.width_le_eighth hz)
  rw [him] at H
  refine ⟨H.1,H.2,?_⟩
  intro z hz
  change C.map (sourceCornerHomeoOne.symm (cornerSourceOne z))=C.map z
  rw [←sourceCornerHomeoOne_eq C.width_le_eighth hz,sourceCornerHomeoOne.symm_apply_apply]

end Poincare4D.WholeWhitneyCollar
