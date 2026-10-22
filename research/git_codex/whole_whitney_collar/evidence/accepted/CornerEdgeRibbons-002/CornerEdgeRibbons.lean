import CornerTubeOverlap

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality PrescribedLocalCornerPatch PrescribedCornerImmersion

def lowerEdgeParameters (z : Plane) : Plane := (z.1-z.2,z.2)
def upperEdgeParameters (z : Plane) : Plane := (z.2,z.1-z.2)

theorem edge_parameters_smooth_rank :
    ContDiff ℝ ∞ lowerEdgeParameters ∧ ContDiff ℝ ∞ upperEdgeParameters ∧
    (∀ z,Injective (mfderiv planeModel planeModel lowerEdgeParameters z)) ∧
    (∀ z,Injective (mfderiv planeModel planeModel upperEdgeParameters z)) := by
  have hl : ContDiff ℝ ∞ lowerEdgeParameters := by unfold lowerEdgeParameters; fun_prop
  have hu : ContDiff ℝ ∞ upperEdgeParameters := by unfold upperEdgeParameters; fun_prop
  refine ⟨hl,hu,?_,?_⟩
  · intro z
    apply normed_mfderiv_injective_of_fderiv_injective
    have hd : HasFDerivAt lowerEdgeParameters
        (((ContinuousLinearMap.fst ℝ ℝ ℝ)-(ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
      (hasFDerivAt_fst.fun_sub hasFDerivAt_snd).prodMk hasFDerivAt_snd
    rw [hd.fderiv]
    intro v w he
    have h1 := congrArg (fun z : Plane=>z.1) he
    change v.1-v.2=w.1-w.2 at h1
    have h2 := congrArg (fun z : Plane=>z.2) he
    change v.2=w.2 at h2
    exact Prod.ext (by linarith) h2
  · intro z
    apply normed_mfderiv_injective_of_fderiv_injective
    have hd : HasFDerivAt upperEdgeParameters
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ)-(ContinuousLinearMap.snd ℝ ℝ ℝ))) z :=
      hasFDerivAt_snd.prodMk (hasFDerivAt_fst.fun_sub hasFDerivAt_snd)
    rw [hd.fderiv]
    intro v w he
    have h2 := congrArg (fun z : Plane=>z.1) he
    change v.2=w.2 at h2
    have h1 := congrArg (fun z : Plane=>z.2) he
    change v.1-v.2=w.1-w.2 at h1
    exact Prod.ext (by linarith) h2

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- The OLD whole corner patch itself supplies BOTH local edge ribbons on
one positive square width. Their rank is transported by the actual linear
source reparametrizations; the complete edge equations are retained. -/
theorem actual_corner_edge_ribbons {p : X} {A B : ℝ→X} {src : Plane→Plane}
    (C : CornerPiece O T Q S a b p A B src) :
    let η := C.width/4
    0<η ∧
      (ContMDiffOn planeModel (𝓡∂ 4) ∞ (C.map ∘ lowerEdgeParameters) (openSquare η) ∧
       ∀ z∈openSquare η,Injective (mfderiv planeModel (𝓡∂ 4) (C.map ∘ lowerEdgeParameters) z)) ∧
      (ContMDiffOn planeModel (𝓡∂ 4) ∞ (C.map ∘ upperEdgeParameters) (openSquare η) ∧
       ∀ z∈openSquare η,Injective (mfderiv planeModel (𝓡∂ 4) (C.map ∘ upperEdgeParameters) z)) ∧
      (∀ x,|x|≤η → (C.map ∘ lowerEdgeParameters) (x,0)=A x) ∧
      (∀ x,|x|≤η → (C.map ∘ upperEdgeParameters) (x,0)=B x) := by
  let η := C.width/4
  have hη : 0<η := div_pos C.width_pos (by norm_num)
  have hlmap : MapsTo lowerEdgeParameters (openSquare η) (openSquare C.radius) := by
    intro z hz
    change z.1-z.2∈Ioo (-2*C.radius) (2*C.radius) ∧ z.2∈Ioo (-2*C.radius) (2*C.radius)
    dsimp [openSquare,η] at hz
    constructor <;> constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2,C.width_le_radius,C.radius_pos]
  have humap : MapsTo upperEdgeParameters (openSquare η) (openSquare C.radius) := by
    intro z hz
    change z.2∈Ioo (-2*C.radius) (2*C.radius) ∧ z.1-z.2∈Ioo (-2*C.radius) (2*C.radius)
    dsimp [openSquare,η] at hz
    constructor <;> constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2,C.width_le_radius,C.radius_pos]
  have hl := edge_parameters_smooth_rank.1.contMDiff
  have hu := edge_parameters_smooth_rank.2.1.contMDiff
  have hr (f : Plane→Plane) (hs : ContMDiff planeModel planeModel ∞ f)
      (hfr : ∀ z,Injective (mfderiv planeModel planeModel f z))
      (hm : MapsTo f (openSquare η) (openSquare C.radius)) :
      ∀ z∈openSquare η,Injective (mfderiv planeModel (𝓡∂ 4) (C.map ∘ f) z) := by
    intro z hz
    rw [mfderiv_comp z (((C.patch.smooth_open (f z) (hm hz)).contMDiffAt
      ((show IsOpen (openSquare C.radius) from isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hm hz))).mdifferentiableAt
      (by simp)) (hs.mdifferentiableAt (by simp))]
    exact (C.frame.injective_derivative (f z) (hm hz)).comp (hfr z)
  refine ⟨hη,⟨C.patch.smooth_open.comp hl.contMDiffOn hlmap,
    hr _ hl edge_parameters_smooth_rank.2.2.1 hlmap⟩,
    ⟨C.patch.smooth_open.comp hu.contMDiffOn humap,
    hr _ hu edge_parameters_smooth_rank.2.2.2 humap⟩,?_,?_⟩
  · intro x hx
    change C.map (x-0,0)=A x
    rw [sub_zero]
    exact C.patch.first_edge x (by change |x|≤C.width/4 at hx; linarith [C.width_le_radius,C.radius_pos])
  · intro x hx
    change C.map (0,x-0)=B x
    rw [sub_zero]
    exact C.patch.second_edge x (by change |x|≤C.width/4 at hx; linarith [C.width_le_radius,C.radius_pos])

end Poincare4D.WholeWhitneyCollar
