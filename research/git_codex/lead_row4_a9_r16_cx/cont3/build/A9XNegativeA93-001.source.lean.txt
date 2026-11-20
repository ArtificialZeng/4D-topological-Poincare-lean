import A9XNegativeCorner3
import A9XNativeCompatible3
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)

/-- The exact extended core of a negative generator cannot be regular in any
atlas satisfying the frozen rounded-stage compatibility clause. -/
theorem negativePort_no_compatible_inward {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (hs : Q.sign 1 a.1 a.2 = true) :
    ¬ ∃ E : Row34R3.Row3Geometry Q, RootChartsCompatible S E.charts := by
  rintro ⟨E,hcompat⟩
  obtain ⟨y,x,V,hy,hycore,hVo,hyV,h₁,h₂,h₃,hV⟩ := negativeExtendedCore_raw_corner a hs
  rw [← E.core_image a] at hycore
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := hycore
  have hz' : E.core a z = y := Subtype.ext hz
  let Srf := E.core_immersion a
  have hzreg : z ∈ Srf.source.regular := (E.core_regular a).symm ▸ mem_univ z
  let s := Srf.source.chart z
  have hzsrc : z ∈ s.source := Srf.source.mem_source z hzreg
  let p := s z
  have hptgt : p ∈ s.target := s.map_source hzsrc
  let G : Plane → Stage Q 2 := fun q => (E.core a (s.symm q)).val
  have hGp : G p = y.val := by
    change (E.core a (s.symm (s z))).val = y.val
    rw [s.left_inv hzsrc,hz']
  have hGc : ContinuousAt G p :=
    (continuous_subtype_val.comp (E.core a).continuous).continuousAt.comp
      (s.continuousAt_symm hptgt)
  let j := strictNativeChart a
  have hjx : j x.val = y.val.val := by
    rw [hy]
    exact strictNativeChart_apply a x
  have hxsrc : x.val ∈ j.source := by rw [strictNativeChart_source]; exact x.property
  have hjy : y.val.val ∈ j.target := hjx ▸ j.map_source hxsrc
  let N : Plane → FourSpace := j.symm ∘ Subtype.val ∘ G
  have hNp : N p = x.val := by
    change j.symm (G p).val = _
    rw [hGp,← hjx,j.left_inv hxsrc]
  have hNc : ContinuousAt N p :=
    (j.continuousAt_symm (by change (G p).val ∈ j.target; rwa [hGp])).comp
      (continuous_subtype_val.continuousAt.comp hGc)
  let H : FourSpace → FourSpace := E.charts.chart (strictNative a x) ∘ j
  let A := sheetCoordinates (Row34R3.coreAmbient E) Srf.source (E.core a) z (E.core a z)
  have hxreg : strictNative a x ∈ E.charts.regular := by
    have he : strictNative a x = (E.core a z).val.val :=
      (strictNativeChart_apply a x).symm.trans (hjx.trans (congrArg (fun w : Complement Q => w.val.val) hz'.symm))
    rw [he]
    exact Srf.image_regular z hzreg
  have hH := normalize_to_compatible_rank S E.charts hcompat a x hxreg
  let L := (LinearEquiv.ofBijective (fderiv ℝ H x.val).toLinearMap hH.2).toContinuousLinearEquiv
  have hHL : HasFDerivAt H (L : FourSpace →L[ℝ] FourSpace) (N p) := by
    rw [hNp]
    exact hH.1.hasFDerivAt
  have hA := (Srf.smooth z hzreg).differentiableAt (by simp)
  have hcomp : H ∘ N =ᶠ[𝓝 p] A := by
    have hw : ∀ᶠ q in 𝓝 p, (G q).val ∈ j.target :=
      (continuous_subtype_val.continuousAt.comp hGc).preimage_mem_nhds
        (j.open_target.mem_nhds (by change (G p).val ∈ j.target; rwa [hGp]))
    filter_upwards [hw] with q hq
    change E.charts.chart (strictNative a x) (j (j.symm (G q).val)) =
      E.charts.chart (E.core a z).val.val (G q).val
    rw [j.right_inv hq]
    have he : strictNative a x = (E.core a z).val.val :=
      (strictNativeChart_apply a x).symm.trans (hjx.trans
        (congrArg (fun w : Complement Q => w.val.val) hz'.symm))
    rw [he]
  have hdN := HasFDerivAt.of_comp_of_leftInverse
    (f'symm := (L.symm : FourSpace →L[ℝ] FourSpace))
    hNc hHL hA.hasFDerivAt hcomp L.symm_apply_apply
  let F := stripScaling ∘ N
  have hdF := stripScaling.hasFDerivAt.comp p hdN
  have hiScaling : Function.Injective stripScaling :=
    LinearMap.injective_iff_surjective.mpr (fun v => ⟨unscaleGenerator v,stripScaling_unscaleGenerator v⟩)
  have hiA : Function.Injective (fderiv ℝ A p) := Srf.rank_two z hzreg
  have hiF : Function.Injective (fderiv ℝ F p) := by
    rw [hdF.fderiv]
    exact hiScaling.comp (L.symm.injective.comp hiA)
  have hF (q : Plane) : F q = coreRawRead a (G q) := rfl
  have hwindow : ∀ᶠ q in 𝓝 p, G q ∈ V :=
    hGc.preimage_mem_nhds (hVo.mem_nhds (hGp.symm ▸ hyV))
  have hnear : ∀ᶠ q in 𝓝 p, (F q).1.re ≤ 0 ∧ (F q).2.re ≤ 0 ∧ 0 ≤ (F q).1.im - (F q).2.im := by
    filter_upwards [hwindow] with q hq
    have hk : G q ∈ extendedCoreSet Q a := by
      rw [← E.core_image a]
      exact ⟨_,mem_range_self (s.symm q),rfl⟩
    rw [hF]
    exact hV _ hk hq
  have hc₁ : (F p).1.re = 0 := by rw [hF,hGp,h₁]
  have hc₂ : (F p).2.re = 0 := by rw [hF,hGp,h₂]
  have hc₃ : (F p).1.im - (F p).2.im = 0 := by rw [hF,hGp,h₃]
  apply rawCorner_excludes_rank_two hdF.differentiableAt ?_ ?_ ?_ hiF
  · filter_upwards [hnear] with q hq
    change (F q).1.re ≤ (F p).1.re
    rw [hc₁]
    exact hq.1
  · filter_upwards [hnear] with q hq
    change (F q).2.re ≤ (F p).2.re
    rw [hc₂]
    exact hq.2.1
  · filter_upwards [hnear] with q hq
    change (F p).1.im - (F p).2.im ≤ (F q).1.im - (F q).2.im
    rw [hc₃]
    exact hq.2.2

def negativeUnaryTower : LevelTree :=
  { unaryTower with sign := fun _ _ _ => true }

def negativeUnaryPort : PortIndex negativeUnaryTower 1 := ⟨(0 : Fin 1),(0 : Fin 1)⟩

theorem negativeUnary_low : LowNonterminal negativeUnaryTower 2 :=
  fun _ _ _ => Nat.zero_lt_one

theorem not_compatibleInwardGeometryTarget : ¬ Row34R3.CompatibleInwardGeometryTarget := by
  intro H
  let G := Row34R3.pinnedTower negativeUnaryTower 2 negativeUnary_low
  obtain ⟨E,hE,_⟩ := H negativeUnaryTower G (Row34R3.pinnedTower_pin _ _ _)
  exact negativePort_no_compatible_inward G.smoothStage negativeUnaryPort rfl ⟨E,hE⟩

theorem not_r3_a9Target : ¬ Row34R3.a9Target := by
  intro H
  apply not_compatibleInwardGeometryTarget
  intro Q G hG
  obtain ⟨R,E,hc,hn,_⟩ := H Q G hG
  exact ⟨E,hc,hn⟩

end Poincare4D.A9X
