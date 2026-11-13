import TriadR5CylinderSide
import TriadR5TwoEndCollar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5.Cylinder
open CompactTriadInterface ProductTopology

def spherePoint : Sphere3 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ),by simp [EuclideanSpace.single,PiLp.norm_single]⟩
def resident : P := (0,spherePoint)

def swap : X ≃ₜ X where
  toFun := fun x => ((x.2,x.1.2),x.1.1)
  invFun := fun x => ((x.2,x.1.2),x.1.1)
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem swap_smooth : ContMDiff triadModel triadModel ∞ swap := by
  have hs : ContMDiff triadModel (𝓡 3) ∞ (fun x : X => x.1.2) :=
    contMDiff_snd.comp (modelDiffeomorph.symm.contMDiff.comp contMDiff_fst)
  have ht : ContMDiff triadModel (𝓡∂ 1) ∞ (fun x : X => x.1.1) :=
    contMDiff_fst.comp (modelDiffeomorph.symm.contMDiff.comp contMDiff_fst)
  exact (modelDiffeomorph.contMDiff.comp (contMDiff_snd.prodMk hs)).prodMk ht

def swapDiffeomorph : X ≃ₘ^∞⟮triadModel,triadModel⟯ X where
  toEquiv := swap.toEquiv
  contMDiff_toFun := swap_smooth
  contMDiff_invFun := swap_smooth

def sideNormalDiffeomorph : ((P ⊕ P) × EuclideanHalfSpace 1) ≃ₘ^∞⟮triadModel,triadModel⟯
    (side × EuclideanHalfSpace 1) :=
  sideDiffeomorph.prodCongr (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞)

def collar : OpenPartialHomeomorph X (side × EuclideanHalfSpace 1) :=
  (swap.toOpenPartialHomeomorph.trans (twoEndCollar resident)).trans
    (sideHomeo.prodCongr (Homeomorph.refl (EuclideanHalfSpace 1))).toOpenPartialHomeomorph

theorem collar_zero_target (a : side) : (a,collarZero) ∈ collar.target := by
  change True ∧ ((sideHomeo.symm a,collarZero) ∈ (twoEndCollar resident).target ∧ True)
  exact ⟨trivial,twoEndCollar_zero_target resident _,trivial⟩

theorem collar_zero_eq (a : side) : collar.symm (a,collarZero) = a.val := by
  change swap.symm ((twoEndCollar resident).symm (sideHomeo.symm a,collarZero)) = _
  rw [twoEndCollar_zero_eq]
  have he := congrArg Subtype.val (sideHomeo.apply_symm_apply a)
  cases hq : sideHomeo.symm a with
  | inl p =>
    rw [hq] at he
    exact he
  | inr p =>
    rw [hq] at he
    exact he

theorem collar_face (x : X) (hx : x ∈ collar.source) :
    x ∈ side ↔ (collar x).2.val 0 = 0 := by
  change (x.1.1 = 0 ∨ x.1.1 = 1) ↔ (twoEndCollar resident (swap x)).2.val 0 = 0
  exact twoEndCollar_face resident (swap x) hx.1.2

theorem collar_forward : ContMDiffOn triadModel triadModel ∞ collar collar.source := by
  have h := (twoEndCollar_forward resident).comp swap_smooth.contMDiffOn
    (show ∀ x ∈ collar.source, swap x ∈ (twoEndCollar resident).source from
      fun x hx => hx.1.2)
  exact sideNormalDiffeomorph.contMDiff.comp_contMDiffOn h

theorem collar_inverse : ContMDiffOn triadModel triadModel ∞ collar.symm collar.target := by
  have h := (twoEndCollar_inverse resident).comp sideNormalDiffeomorph.symm.contMDiff.contMDiffOn
    (show ∀ x ∈ collar.target, sideNormalDiffeomorph.symm x ∈ (twoEndCollar resident).target from
      fun x hx => hx.2.1)
  exact swapDiffeomorph.symm.contMDiff.comp_contMDiffOn h

theorem side_tangent (a : side) : Injective (mfderiv (𝓡∂ 4) triadModel (Subtype.val : side → X) a) := by
  have ht := collar_zero_target a
  have hs : a.val ∈ collar.source := by
    rw [← collar_zero_eq a]
    exact collar.map_target ht
  have hc := (collar_forward a.val hs).contMDiffAt (collar.open_source.mem_nhds hs)
  have hv := side_val_smooth a
  have he (b : side) : (collar b.val).1 = b := by
    rw [← collar_zero_eq b,collar.right_inv (collar_zero_target b)]
  have hm := mfderiv_comp a (contMDiffAt_fst.comp _ hc |>.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by simp))
  have hh : (fun b : side => (collar b.val).1) = id := funext he
  change mfderiv (𝓡∂ 4) (𝓡∂ 4) (fun b : side => (collar b.val).1) a = _ at hm
  rw [hh,mfderiv_id] at hm
  intro u v huv
  have h := congrArg (mfderiv triadModel (𝓡∂ 4) (fun x : X => (collar x).1) a.val) huv
  have hcomp := congrArg (fun f => f u) hm
  have hcomp' := congrArg (fun f => f v) hm
  have hfinal := hcomp.trans (h.trans hcomp'.symm)
  change u = v at hfinal
  exact hfinal

def sideCollaredFace : CollaredFace X side where
  charts := sideCharts
  manifold := sideManifold
  smooth := side_val_smooth
  tangent_injective := side_tangent
  collar := collar
  zero_in := collar_zero_target
  zero_eq := collar_zero_eq
  face_iff := collar_face
  forward_smooth := collar_forward
  inverse_smooth := collar_inverse

end Poincare4D.TriadContractR5.Cylinder
