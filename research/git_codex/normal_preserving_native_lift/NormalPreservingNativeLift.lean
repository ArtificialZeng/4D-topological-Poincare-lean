import ActualNativeSmoothEndCollar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.NormalPreservingNativeLift

abbrev planeModel := 𝓘(ℝ,ℝ×ℝ)
abbrev nativeModel := (𝓘(ℝ,ℝ)).prod (𝓡∂ 1)

def scaledCoords (w : ℝ) (q : ℝ×unitInterval) : ℝ×ℝ := (q.1,w*(q.2:ℝ))

theorem scaledCoords_continuous (w : ℝ) : Continuous (scaledCoords w) := by
  unfold scaledCoords
  fun_prop

theorem scaledCoords_smooth (w : ℝ) :
    ContMDiff nativeModel planeModel ∞ (scaledCoords w) := by
  exact contMDiff_fst.prodMk_space
    (contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd))

variable (P : PartialDiffeomorph planeModel planeModel (ℝ×ℝ) (ℝ×ℝ) ∞)

/-- The inverse normal law is derived from the ACTUAL inverse identities. -/
theorem inverse_normal_on_target (hP : ∀z∈P.source,(P z).2=z.2)
    (z : ℝ×ℝ) (hz : z∈P.target) :
    (P.symm z).2=z.2 := by
  calc
    (P.symm z).2=(P (P.symm z)).2 := (hP _ (P.map_target hz)).symm
    _ = z.2 := congrArg Prod.snd (P.right_inv hz)

def liftedForward (w : ℝ) (q : ℝ×unitInterval) : ℝ×unitInterval :=
  ((P (scaledCoords w q)).1,q.2)

def liftedInverse (w : ℝ) (q : ℝ×unitInterval) : ℝ×unitInterval :=
  ((P.symm (scaledCoords w q)).1,q.2)

theorem scaled_forward (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (q : ℝ×unitInterval)
    (hq : scaledCoords w q∈P.source) :
    scaledCoords w (liftedForward P w q)=P (scaledCoords w q) := by
  refine Prod.ext rfl ?_
  exact (hP _ hq).symm

theorem scaled_inverse (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (q : ℝ×unitInterval)
    (hq : scaledCoords w q∈P.target) :
    scaledCoords w (liftedInverse P w q)=P.symm (scaledCoords w q) := by
  refine Prod.ext rfl ?_
  exact (inverse_normal_on_target P hP _ hq).symm

theorem liftedForward_smoothOn (w : ℝ) :
    ContMDiffOn nativeModel nativeModel ∞ (liftedForward P w)
      ((scaledCoords w) ⁻¹' P.source) := by
  have hcomp := P.contMDiffOn_toFun.comp (scaledCoords_smooth w).contMDiffOn
    (fun _ hq => hq)
  have hfirst := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp_contMDiffOn hcomp
  exact hfirst.prodMk contMDiff_snd.contMDiffOn

theorem liftedInverse_smoothOn (w : ℝ) :
    ContMDiffOn nativeModel nativeModel ∞ (liftedInverse P w)
      ((scaledCoords w) ⁻¹' P.target) := by
  have hcomp := P.contMDiffOn_invFun.comp (scaledCoords_smooth w).contMDiffOn
    (fun _ hq => hq)
  have hfirst := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp_contMDiffOn hcomp
  exact hfirst.prodMk contMDiff_snd.contMDiffOn

/-- True normal-preserving native lift. Positive w is the genuine physical
normal scale; the interval coordinate itself is NEVER replaced by a real one. -/
def normalPreservingNativeLift (hP : ∀z∈P.source,(P z).2=z.2) (w : ℝ) (_hw : 0<w) :
    PartialDiffeomorph nativeModel nativeModel (ℝ×unitInterval) (ℝ×unitInterval) ∞ where
  toPartialEquiv := {
    toFun := liftedForward P w
    invFun := liftedInverse P w
    source := (scaledCoords w) ⁻¹' P.source
    target := (scaledCoords w) ⁻¹' P.target
    map_source' := by
      intro q hq
      change scaledCoords w (liftedForward P w q)∈P.target
      rw [scaled_forward P hP w q hq]
      exact P.map_source hq
    map_target' := by
      intro q hq
      change scaledCoords w (liftedInverse P w q)∈P.source
      rw [scaled_inverse P hP w q hq]
      exact P.map_target hq
    left_inv' := by
      intro q hq
      apply Prod.ext
      · change (P.symm (scaledCoords w (liftedForward P w q))).1=q.1
        rw [scaled_forward P hP w q hq]
        exact congrArg Prod.fst (P.left_inv hq)
      · rfl
    right_inv' := by
      intro q hq
      apply Prod.ext
      · change (P (scaledCoords w (liftedInverse P w q))).1=q.1
        rw [scaled_inverse P hP w q hq]
        exact congrArg Prod.fst (P.right_inv hq)
      · rfl }
  open_source := P.open_source.preimage (scaledCoords_continuous w)
  open_target := P.open_target.preimage (scaledCoords_continuous w)
  contMDiffOn_toFun := liftedForward_smoothOn P w
  contMDiffOn_invFun := liftedInverse_smoothOn P w

variable (hP : ∀z∈P.source,(P z).2=z.2)

@[simp] theorem normalPreservingNativeLift_source (w : ℝ) (hw : 0<w) :
    (normalPreservingNativeLift P hP w hw).source=(scaledCoords w) ⁻¹' P.source := rfl

@[simp] theorem normalPreservingNativeLift_target (w : ℝ) (hw : 0<w) :
    (normalPreservingNativeLift P hP w hw).target=(scaledCoords w) ⁻¹' P.target := rfl

@[simp] theorem normalPreservingNativeLift_apply (w : ℝ) (hw : 0<w)
    (q : ℝ×unitInterval) :
    normalPreservingNativeLift P hP w hw q=((P (q.1,w*(q.2:ℝ))).1,q.2) := rfl

@[simp] theorem normalPreservingNativeLift_symm_apply (w : ℝ) (hw : 0<w)
    (q : ℝ×unitInterval) :
    (normalPreservingNativeLift P hP w hw).symm q=((P.symm (q.1,w*(q.2:ℝ))).1,q.2) := rfl

end Poincare4D.NormalPreservingNativeLift
