import NormalProductDynamics

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeParallelAmbientIsotopy

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable (O : Opens X)

/-- Actual identity extension of an old open-set map. -/
def identityExtension (q : O→O) (x : X) : X :=
  if hx : x∈O then (q ⟨x,hx⟩).val else x

omit [ChartedSpace (EuclideanHalfSpace 4) X] in
@[simp] theorem identityExtension_on (q : O→O) (x : O) :
    identityExtension O q x.val=(q x).val := by simp [identityExtension,x.property]

omit [ChartedSpace (EuclideanHalfSpace 4) X] in
theorem identityExtension_off (q : O→O) (K : Set X)
    (hfix : ∀x : O,x.val∉K→q x=x) (x : X) (hx : x∉K) :
    identityExtension O q x=x := by
  by_cases hO : x∈O
  · simpa only [identityExtension,dite_eq_left hO] using congrArg Subtype.val (hfix ⟨x,hO⟩ hx)
  · simp only [identityExtension,dite_eq_right hO]

theorem identityExtension_smooth
    (q : O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ O) (K : Set X)
    (hK : IsClosed K) (hKO : K⊆O) (hfix : ∀x : O,x.val∉K→q x=x) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (identityExtension O q) := by
  intro x
  by_cases hx : x∈O
  · apply (contMDiffAt_subtype_iff (I:=𝓡∂ 4) (I':=𝓡∂ 4)
      (U:=O) (x:=⟨x,hx⟩)).mp
    have heq : (fun y : O=>identityExtension O q y.val)=(fun y : O=>(q y).val) := by
      funext y
      exact identityExtension_on O q y
    rw [heq]
    exact ((contMDiff_subtype_val (U:=O)).comp q.contMDiff).contMDiffAt
  · have hxK : x∉K := fun h=>hx (hKO h)
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    exact identityExtension_off O q K hfix y hy

/-- A genuine compactly supported open diffeomorphism extends to a genuine
ambient diffeomorphism. The original target is never assumed boundaryless. -/
def extendCompactDiffeomorph
    (q : O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ O) (K : Set X)
    (hK : IsClosed K) (hKO : K⊆O) (hfix : ∀x : O,x.val∉K→q x=x) :
    X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ X where
  toFun := identityExtension O q
  invFun := identityExtension O q.symm
  left_inv x := by
    by_cases hx : x∈O
    · simp only [identityExtension,dite_eq_left hx]
      have hy : (q ⟨x,hx⟩).val∈O := (q ⟨x,hx⟩).property
      rw [dite_eq_left hy]
      exact congrArg Subtype.val (q.symm_apply_apply ⟨x,hx⟩)
    · simp only [identityExtension,dite_eq_right hx]
  right_inv x := by
    by_cases hx : x∈O
    · simp only [identityExtension,dite_eq_left hx]
      have hy : (q.symm ⟨x,hx⟩).val∈O := (q.symm ⟨x,hx⟩).property
      rw [dite_eq_left hy]
      exact congrArg Subtype.val (q.apply_symm_apply ⟨x,hx⟩)
    · simp only [identityExtension,dite_eq_right hx]
  contMDiff_toFun := identityExtension_smooth O q K hK hKO hfix
  contMDiff_invFun := identityExtension_smooth O q.symm K hK hKO (by
    intro x hx
    apply q.injective
    change q (q.symm x)=q x
    rw [q.apply_symm_apply,hfix x hx])

/-- Joint smoothness of the genuine identity extension. Near the old tube
use its actual open product atlas; off the common closed core it is identity. -/
theorem identityExtension_joint_smooth
    (Q : ℝ→O ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ O) (K : Set X)
    (hK : IsClosed K) (hKO : K⊆O)
    (hfix : ∀t (x : O),x.val∉K→Q t x=x)
    (hQ : ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : O×ℝ=>Q p.2 p.1)) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
      (fun p : X×ℝ=>identityExtension O (Q p.2) p.1) := by
  intro p
  by_cases hx : p.1∈O
  · let P : Opens (X×ℝ) := ⟨{z | z.1∈O},O.isOpen.preimage continuous_fst⟩
    let liftFirst : P→O := fun z=>⟨z.val.1,z.property⟩
    have hl : ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞ liftFirst := by
      apply (ContMDiff.subtypeVal_comp_iff O liftFirst).mp
      exact contMDiff_fst.comp (contMDiff_subtype_val (U:=P))
    let lift : P→O×ℝ := fun z=>(liftFirst z,z.val.2)
    have hLift : ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) ∞ lift :=
      hl.prodMk (contMDiff_snd.comp (contMDiff_subtype_val (U:=P)))
    apply (contMDiffAt_subtype_iff (I:=(𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (I':=𝓡∂ 4)
      (U:=P) (x:=⟨p,hx⟩)).mp
    have heq : (fun z : P=>identityExtension O (Q z.val.2) z.val.1)=
        (fun z : P=>(Q (lift z).2 (lift z).1).val) := by
      funext z
      exact identityExtension_on O (Q z.val.2) (liftFirst z)
    rw [heq]
    exact ((contMDiff_subtype_val (U:=O)).comp (hQ.comp hLift)).contMDiffAt
  · have hxK : p.1∉K := fun h=>hx (hKO h)
    apply contMDiffAt_fst.congr_of_eventuallyEq
    have hn : ∀ᶠq : X×ℝ in 𝓝 p,q.1∉K :=
      continuous_fst.continuousAt.eventually (hK.isOpen_compl.mem_nhds hxK)
    filter_upwards [hn] with q hq
    exact identityExtension_off O (Q q.2) K (hfix q.2) q.1 hq

end Poincare4D.ActualTubeParallelAmbientIsotopy
