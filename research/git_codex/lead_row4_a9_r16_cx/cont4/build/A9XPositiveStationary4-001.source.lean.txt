import A9XPositiveRank4
import A9XNativeSheet4

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology
open scoped ContDiff Manifold
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem positivePort_no_literal_compatible {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (hs : Q.sign 1 a.1 a.2 = false)
    (C : OrientedCharts FourSpace (Handle Q)) (hc : RootChartsCompatible S C)
    (f : C(Plane,Complement Q))
    (himg : Subtype.val '' range f = extendedCoreSet Q a)
    (I : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) f)
    (hreg : I.source.regular = univ) : False := by
  letI := S.charts
  letI := S.manifold
  obtain ⟨y,w,V,hy,hyim,hVo,hyV,h₀,hV⟩ := positiveRightSeam_germ a hs
  rw [← himg] at hyim
  obtain ⟨_,⟨z,rfl⟩,hyz⟩ := hyim
  have hz := hreg.symm ▸ mem_univ z
  obtain ⟨φ,hsrc,hφ⟩ := S.block_charts 1 one_le_two a.1 (some (rightPort a))
  have hw : w.val ∈ φ.source := hsrc.symm ▸ w.property
  have he : φ w.val = (f z).val := (hφ w.val w.property).trans (hy.symm.trans hyz.symm)
  obtain ⟨hN,hiN⟩ := stageCoreSheet_regular hc I z hz φ w.val hw he
  let s := I.source.chart z
  let p := s z
  let G : Plane → Stage Q 2 := fun q => (f (s.symm q)).val
  let N : Plane → FourSpace := fun q => φ.symm (G q)
  have hzs : z ∈ s.source := I.source.mem_source z hz
  have hG : G p = y.val := by
    change (f (s.symm (s z))).val = _
    rw [s.left_inv hzs,hyz]
  have hGc : ContinuousAt G p :=
    (continuous_subtype_val.comp f.continuous).continuousAt.comp
      (s.continuousAt_symm (s.map_source hzs))
  let j := φ.toOpenPartialHomeomorph
  have hNp : N p = w.val := by
    change j.symm (G p) = w.val
    rw [hG,← hyz,← he]
    exact j.left_inv hw
  have hshape : ∀ᶠ q in 𝓝 p, positiveRightShape a (N q) := by
    have hv : ∀ᶠ q in 𝓝 p, G q ∈ V :=
      hGc.preimage_mem_nhds (hVo.mem_nhds (hG.symm ▸ hyV))
    filter_upwards [hv] with q hq
    have hQ : G q ∈ extendedCoreSet Q a := by
      rw [← himg]
      exact ⟨_,mem_range_self (s.symm q),rfl⟩
    obtain ⟨x,hx,hs'⟩ := hV _ hQ hq
    have hx' : G q = j x.val := hx.trans (hφ x.val x.property).symm
    change positiveRightShape a (j.symm (G q))
    rw [hx',j.left_inv (hsrc.symm ▸ x.property)]
    exact hs'
  exact positiveRightShape_no_C2_rank a (hN.of_le (by simp))
    (by change (N p).1.im = _; rw [hNp]; exact h₀) hshape hiN

theorem positivePort_empty_bend_R32 {Q : LevelTree} (S : SmoothStage Q 2)
    (B : BendNeighborhoodR32 Q) (a : PortIndex Q 1) (hs : Q.sign 1 a.1 a.2 = false)
    (hb : B a = ∅) : IsEmpty (Row3GeometryR32 Q S B) := by
  refine ⟨fun E => ?_⟩
  have hc : E.core a = actualExtendedCore Q a := by
    apply ContinuousMap.ext
    intro z
    exact (E.core_track_one a z).symm.trans (E.core_track_stationary a hb 1 z)
  have himg : Subtype.val '' range (E.core a) = extendedCoreSet Q a := by
    rw [hc,actualExtendedCore_image]
  exact positivePort_no_literal_compatible S a hs E.charts E.compatible
    (E.core a) himg (E.core_immersion a) (E.core_regular a)

def positivePinnedR32 : GeometricTower unaryTower 2 :=
  Row34R3.pinnedTower unaryTower 2 (Row34R3.unary_low 2)

theorem positivePinnedR32_pin : BlockPin positivePinnedR32 :=
  Row34R3.pinnedTower_pin unaryTower 2 (Row34R3.unary_low 2)

theorem positivePinned_empty_bend_R32 :
    IsEmpty (Row3GeometryR32 unaryTower positivePinnedR32.smoothStage (fun _ => ∅)) :=
  positivePort_empty_bend_R32 positivePinnedR32.smoothStage _ unaryPort rfl rfl

end Poincare4D.A9X
