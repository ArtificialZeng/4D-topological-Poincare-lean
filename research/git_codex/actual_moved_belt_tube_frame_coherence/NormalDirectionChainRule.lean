import OriginalMovedBeltCriticalTube

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMovedBeltTubeFrameCoherence
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualNormalTubeObstacleAvoidance ActualMovedBeltCriticalTube
open FramedSphereTransport OpenSubsetNormalFrames OriginalSmoothSphereTubes
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual derivative of the canonical open-ball inclusion, not a fiber cast. -/
theorem normalBall_val_derivative (r : ℝ) (x : NormalBall r) :
    mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (Subtype.val : NormalBall r→E2) x=
      ContinuousLinearMap.id ℝ E2 := by
  have he : (extChartAt 𝓘(ℝ,E2) x : NormalBall r→E2)=Subtype.val := rfl
  rw [←he]
  exact mfderiv_extChartAt_self

/-- The literal normal vector inclusion has ID derivative in BOTH factors. -/
theorem smallNormalInclusion_derivative {r δ : ℝ} (hδr : δ≤r) (w : NormalSphereProduct δ) :
    mfderiv NormalProductModel NormalProductModel
      (smallNormalInclusion (E:=E2) (S:=CellBoundary 3) hδr) w=
      ContinuousLinearMap.id ℝ (E2×E2) := by
  let j : NormalBall δ→NormalBall r := fun x=>⟨x.val,x.property.trans_le hδr⟩
  have hj : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ j :=
    normalBall_factor_smooth r _ (normalBall_val_smooth δ) (fun x=>x.property.trans_le hδr)
  have hc := mfderiv_comp w.1
    ((normalBall_val_smooth r).mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (Subtype.val : NormalBall δ→E2) w.1=_ at hc
  rw [normalBall_val_derivative,normalBall_val_derivative] at hc
  change ContinuousLinearMap.id ℝ E2=(ContinuousLinearMap.id ℝ E2).comp
    (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) j w.1 : E2→L[ℝ] E2) at hc
  rw [ContinuousLinearMap.id_comp] at hc
  change mfderiv NormalProductModel NormalProductModel (Prod.map j (id : CellBoundary 3→CellBoundary 3)) w=_
  rw [mfderiv_prodMap (hj.mdifferentiableAt (by simp)) mdifferentiableAt_id,hc.symm,mfderiv_id]
  rfl

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y]

/-- Only proved whole-sphere equality is used to reindex a true frame. -/
theorem cast_frame_vector {e f : CellBoundary 3→X} (h : e=f)
    (C : ContinuousNormalFrame e) (u : CellBoundary 3) (i : Fin 2) :
    (h ▸ C : ContinuousNormalFrame f).vector u i=C.vector u i := by
  cases h
  rfl

/-- Coherence is equality with the actual normal mfderiv of a whole map. -/
def NormalDerivativeCoherence {r : ℝ} (hr : 0<r)
    (f : NormalSphereProduct r→X) (e : CellBoundary 3→X) (C : ContinuousNormalFrame e) : Prop :=
  ∀u i,C.vector u i=mfderiv NormalProductModel (𝓡∂ 4) f (zeroNormal hr u)
    ((EuclideanSpace.basisFun (Fin 2) ℝ) i,0)

theorem diffeomorph_frame_coherence {r : ℝ} (hr : 0<r)
    (f : NormalSphereProduct r→X) (hf : ContMDiff NormalProductModel (𝓡∂ 4) ∞ f)
    (e : CellBoundary 3→X) (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hz : ∀u,f (zeroNormal hr u)=e u) (C : ContinuousNormalFrame e)
    (hC : NormalDerivativeCoherence hr f e C) (F : X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ Y) :
    NormalDerivativeCoherence hr (F∘f) (F∘e) (transportContinuousNormalFrame F e he C) := by
  intro u i
  change mfderiv (𝓡∂ 4) (𝓡∂ 4) F (e u) (C.vector u i)=_
  rw [hC u i]
  have hc := mfderiv_comp (zeroNormal hr u) (F.contMDiff.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [hz u] at hc
  exact (congrArg (fun L=>L ((EuclideanSpace.basisFun (Fin 2) ℝ) i,0)) hc).symm

theorem partial_frame_coherence {r : ℝ} (hr : 0<r)
    (f : NormalSphereProduct r→X) (hf : ContMDiff NormalProductModel (𝓡∂ 4) ∞ f)
    (e : CellBoundary 3→X) (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hz : ∀u,f (zeroNormal hr u)=e u) (C : ContinuousNormalFrame e)
    (hC : NormalDerivativeCoherence hr f e C)
    (F : OpenPartialHomeomorph X Y)
    (hF : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ F F.source)
    (hG : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ F.symm F.target)
    (hs : ∀u,e u∈F.source) :
    NormalDerivativeCoherence hr (F∘f) (F∘e)
      (partialTransportContinuousNormalFrame F hF hG e he hs C) := by
  intro u i
  change mfderiv (𝓡∂ 4) (𝓡∂ 4) F (e u) (C.vector u i)=_
  rw [hC u i]
  have hd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) F (f (zeroNormal hr u)) := by
    rw [hz u]
    exact ((hF (e u) (hs u)).contMDiffAt (F.open_source.mem_nhds (hs u))).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (zeroNormal hr u) hd
    (hf.mdifferentiableAt (by simp))
  rw [hz u] at hc
  exact (congrArg (fun L=>L ((EuclideanSpace.basisFun (Fin 2) ℝ) i,0)) hc).symm

/-- Literal small-radius restriction preserves the SAME two normal vectors. -/
theorem restrict_radius_coherence {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) (hδr : δ≤r)
    (f : NormalSphereProduct r→X) (hf : ContMDiff NormalProductModel (𝓡∂ 4) ∞ f)
    (e : CellBoundary 3→X) (C : ContinuousNormalFrame e)
    (hC : NormalDerivativeCoherence hr f e C) :
    NormalDerivativeCoherence hδ (f∘smallNormalInclusion hδr) e C := by
  intro u i
  have hc := mfderiv_comp (zeroNormal hδ u) (hf.mdifferentiableAt (by simp))
    ((smallNormalInclusion_smooth hδr).mdifferentiableAt (by simp))
  rw [smallNormalInclusion_derivative] at hc
  change (mfderiv NormalProductModel (𝓡∂ 4) (f∘smallNormalInclusion hδr) (zeroNormal hδ u) :
    E2×E2→L[ℝ] Euclidean4) =
    (mfderiv NormalProductModel (𝓡∂ 4) f (smallNormalInclusion hδr (zeroNormal hδ u)) :
    E2×E2→L[ℝ] Euclidean4).comp (ContinuousLinearMap.id ℝ (E2×E2)) at hc
  rw [ContinuousLinearMap.comp_id] at hc
  rw [hC u i]
  exact (congrArg (fun L=>L ((EuclideanSpace.basisFun (Fin 2) ℝ) i,0)) hc).symm

/-- Restriction uses the actual smooth local inverse of open inclusion;
its derivative is identified by composition with the whole source map. -/
theorem restrict_open_frame_coherence {r : ℝ} (hr : 0<r)
    (f : NormalSphereProduct r→X) (hf : ContMDiff NormalProductModel (𝓡∂ 4) ∞ f)
    (e : CellBoundary 3→X) (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hz : ∀u,f (zeroNormal hr u)=e u) (C : ContinuousNormalFrame e)
    (hC : NormalDerivativeCoherence hr f e C) (O : Opens X) (o : O)
    (hs : ∀u,e u∈O) (hfull : ∀w,f w∈O) :
    NormalDerivativeCoherence hr (fun w=>(⟨f w,hfull w⟩ : O))
      (fun u=>(⟨e u,hs u⟩ : O)) (restrictContinuousNormalFrame O o e he hs C) := by
  let F := inclusionPartial O o
  have hsF : ∀u,e u∈F.symm.source := by
    intro u
    simpa [F,inclusionPartial] using hs u
  have hff : F.symm∘f=(fun w=>(⟨f w,hfull w⟩ : O)) := by
    funext w
    apply Subtype.ext
    apply F.right_inv
    simpa [F,inclusionPartial] using hfull w
  have hc := partial_frame_coherence hr f hf e he hz C hC F.symm
    (inclusionPartial_symm_smooth O o) (inclusionPartial_smooth O o) hsF
  intro u i
  dsimp only [restrictContinuousNormalFrame]
  rw [cast_frame_vector]
  rw [←hff]
  exact hc u i

/-- Inclusion differentiates into the WHOLE target through its real derivative. -/
theorem include_open_frame_coherence {r : ℝ} (hr : 0<r) (V : Opens Y) (v : V)
    (f : NormalSphereProduct r→V) (hf : ContMDiff NormalProductModel (𝓡∂ 4) ∞ f)
    (e : CellBoundary 3→V) (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hz : ∀u,f (zeroNormal hr u)=e u) (C : ContinuousNormalFrame e)
    (hC : NormalDerivativeCoherence hr f e C) :
    NormalDerivativeCoherence hr (fun w=>(f w).val) (fun u=>(e u).val)
      (includeContinuousNormalFrame V v e he C) := by
  exact partial_frame_coherence hr f hf e he hz C hC (inclusionPartial V v)
    (inclusionPartial_smooth V v) (inclusionPartial_symm_smooth V v) (fun _=>by trivial)

/-- Full derivative coherence for the EXACT concrete frame used by frozen26:
actual restriction, E derivative, actual whole-target inclusion. -/
theorem between_opens_frame_coherence {r : ℝ} (hr : 0<r)
    (f : NormalSphereProduct r→X) (hf : ContMDiff NormalProductModel (𝓡∂ 4) ∞ f)
    (e : CellBoundary 3→X) (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hz : ∀u,f (zeroNormal hr u)=e u) (C : ContinuousNormalFrame e)
    (hC : NormalDerivativeCoherence hr f e C) (O : Opens X) (V : Opens Y)
    (o : O) (v : V) (F : O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ V)
    (hs : ∀u,e u∈O) (hfull : ∀w,f w∈O) :
    NormalDerivativeCoherence hr (fun w=>(F ⟨f w,hfull w⟩).val)
      (fun u=>(F ⟨e u,hs u⟩).val) (transportFrameBetweenOpens O V o v F e he hs C) := by
  let eO : CellBoundary 3→O := fun u=>⟨e u,hs u⟩
  let fO : NormalSphereProduct r→O := fun w=>⟨f w,hfull w⟩
  have heO : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ eO := (ContMDiff.subtypeVal_comp_iff O eO).mp he
  have hfO : ContMDiff NormalProductModel (𝓡∂ 4) ∞ fO := (ContMDiff.subtypeVal_comp_iff O fO).mp hf
  have hzO : ∀u,fO (zeroNormal hr u)=eO u := fun u=>Subtype.ext (hz u)
  let C₀ := restrictContinuousNormalFrame O o e he hs C
  let C₁ := transportContinuousNormalFrame F eO heO C₀
  have hc₀ : NormalDerivativeCoherence hr fO eO C₀ :=
    restrict_open_frame_coherence hr f hf e he hz C hC O o hs hfull
  have hc₁ : NormalDerivativeCoherence hr (F∘fO) (F∘eO) C₁ :=
    diffeomorph_frame_coherence hr fO hfO eO heO hzO C₀ hc₀ F
  exact include_open_frame_coherence hr V v (F∘fO) (F.contMDiff.comp hfO)
    (F∘eO) (F.contMDiff.comp heO) (fun u=>congrArg F (hzO u)) C₁ hc₁

/-- Equality of normal derivative representatives identifies the ACTUAL
intrinsic tube quotient basis with the concrete retained frame basis. -/
theorem coherent_tube_basis_eq {r : ℝ} (hr : 0<r) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (e : CellBoundary 3→X) (hz : tubeZeroSphere hr O T=e)
    (C : ContinuousNormalFrame e)
    (hc : NormalDerivativeCoherence hr (wholeTube O T) e C) (u : CellBoundary 3) :
    equalSphereNormalBasis hz u (tubeNormalBasis hr O T u)=C.basis u := by
  ext i
  rw [equalSphereNormalBasis_apply hz u (tubeNormalBasis hr O T u)
    (tubeNormalVector hr O T u) (tubeNormalBasis_apply hr O T u)]
  rw [tubeNormalVector_eq_derivative]
  simp only [equalSphereNormalVector,eq_rec_constant]
  rw [←hc u i]
  exact (C.basis_eq u i).symm

end Poincare4D.ActualMovedBeltTubeFrameCoherence
