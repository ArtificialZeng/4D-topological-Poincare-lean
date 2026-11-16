import SBA5R4OutsideDecode
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius)
open InteriorHalfSpace (E4)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem outside_record_of_local_data (P : ParentCollarR2 sign k N) (τ θ : ℝ)
    (V : Set Ambient) (hV : IsOpen V) (Q : ℝ × ℂ × ℝ → Ambient)
    (hdata : ∀ r ∈ V, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      (1/2 : ℝ) < r.1.re ∧ r.1.re < 1 ∧
      |(outsideModel (sign k) r).2.2-θ| < Real.pi ∧
      ContDiffAt ℝ ∞ (outsideModel (sign k)) r ∧
      ContDiffAt ℝ ∞ Q (outsideModel (sign k) r) ∧ Q (outsideModel (sign k) r) = r) :
    ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U,
      (∀ q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∩ phaseWindow τ,
        q ∈ V → P.G q ∈ U) ∧
      Nonempty (SBase.OutsideCoordinates sign ((rawParentChart P τ).restr U)) := by
  let e := rawParentChart P τ
  let W : Set H4 := {u | parentParamsE u.val ∈ V}
  have hW : IsOpen W := hV.preimage (contDiff_parentParamsE.continuous.comp continuous_subtype_val)
  let U := e.source ∩ e ⁻¹' W
  have hU : IsOpen U := e.isOpen_inter_preimage hW
  let c := e.restr U
  have info (x : SBase.Block sign) (hx : x ∈ c.source) :
      ∃ r, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∩ phaseWindow τ ∧
        r ∈ V ∧ P.G r = x ∧ (c x).val = parentCoords r := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hU] at hx
    obtain ⟨r,hr,hrx⟩ := (rawParentChart_source P τ ▸ hx.1)
    have hv : parentParamsE (e x).val ∈ V := hx.2.2
    have hc : (c x).val = parentCoords r := by rw [← hrx]; exact rawParentChart_apply P τ r hr
    have hec : (e x).val = parentCoords r := hc
    rw [hec,parentParamsE_coords] at hv
    exact ⟨r,hr,hv,hrx,hc⟩
  have rep (r : Ambient)
      (hr : r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) (hv : r ∈ V) :
      SBase.OutsideRep sign (parentCoord sign k r) (P.G r) := by
    have hd := hdata r hv hr
    exact P.outside_formula r ⟨hr.1,RevPC.parentPiece_im hr⟩ (parent_regular P hr) hd.1.le hd.2.1.le
  have pos (r : Ambient)
      (hr : r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε) :
      0 < normalRadius+r.1.im := by
    have hi := (abs_lt.mp hr.1.1).1
    have he := P.ε_small
    have hd := ExplicitFiniteGeneratorTubes.radius_pos sign k
    norm_num [normalRadius] at *
    linarith
  have coord (o : FiniteKinkPorts.Outside n) (ho : FiniteKinkPlumbing.outsideInclusion sign o ∈ c.source) :
      ∃ r, r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε ∧ r ∈ V ∧
        SBase.outsideCoords o = parentCoord sign k r ∧ (c (FiniteKinkPlumbing.outsideInclusion sign o)).val = parentCoords r := by
    obtain ⟨r,hr,hv,hx,hc⟩ := info _ ho
    obtain ⟨o',ho',hm⟩ := rep r hr.1 hv
    have heq : o' = o := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective (hm.symm.trans hx)
    exact ⟨r,hr.1,hv,by simpa only [heq,SBase.outsideCoords] using ho',hc⟩
  refine ⟨U,hU,?_,?_⟩
  · intro q hq hqV
    have hs : P.G q ∈ e.source := rawParentChart_source P τ ▸ ⟨q,hq,rfl⟩
    refine ⟨hs,?_⟩
    change parentParamsE ((rawParentChart P τ) (P.G q)).val ∈ V
    rw [rawParentChart_apply P τ q hq]
    change parentParamsE (parentCoords q) ∈ V
    rw [parentParamsE_coords]
    exact hqV
  · refine ⟨{
      F := fun y => parentCoord sign k (parentParamsE y)
      G := fun z => parentCoords (Q (outsideDecode k θ z))
      inverse := ?_
      forward := ?_
      smooth_inverse := ?_
      smooth_forward := ?_ }⟩
    · intro u hu
      obtain ⟨r,hr,hv,hx,hc⟩ := info (c.symm u) (c.map_target hu)
      rw [c.right_inv hu] at hc
      change SBase.OutsideRep sign (parentCoord sign k (parentParamsE u.val)) (c.symm u)
      rw [hc,parentParamsE_coords,← hx]
      exact rep r hr.1 hv
    · intro o ho
      obtain ⟨r,hr,hv,hoc,hc⟩ := coord o ho
      have hd := hdata r hv hr
      rw [hoc,outsideDecode_model r θ (pos r hr) hd.2.2.1,hd.2.2.2.2.2]
      exact hc
    · intro y hy hyR
      obtain ⟨r,hr,hv,hx,hc⟩ := info _ (c.map_target hy)
      rw [c.right_inv hy] at hc
      have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hyR
      rw [hyv] at hc
      have hpr : parentParamsE y = r := by rw [hc,parentParamsE_coords]
      have hd := hdata r hv hr.1
      have hs := (contDiff_outsideEncode k).contDiffAt.comp r hd.2.2.2.1
      change ContDiffAt ℝ ∞ (fun r => outsideEncode k (outsideModel (sign k) r)) r at hs
      rw [show (fun r => outsideEncode k (outsideModel (sign k) r)) = parentCoord sign k from funext outsideEncode_model] at hs
      rw [← hpr] at hs
      exact hs.comp y contDiff_parentParamsE.contDiffAt
    · intro o ho
      obtain ⟨r,hr,hv,hoc,_⟩ := coord o ho
      have hd := hdata r hv hr
      rw [hoc]
      have hdecode := outsideDecode_model r θ (pos r hr) hd.2.2.1
      have hQ := hd.2.2.2.2.1
      rw [← hdecode] at hQ
      exact contDiff_parentCoords.contDiffAt.comp _ (hQ.comp _
        (contDiffAt_outsideDecode r θ (pos r hr) hd.2.2.1))
end Poincare4D.SBA5.R4
