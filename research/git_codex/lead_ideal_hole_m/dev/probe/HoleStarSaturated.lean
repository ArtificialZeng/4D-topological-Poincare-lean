import HoleStarMap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapHalfWidth)
namespace HoleMGeometry.SmallLevel.ChartRadius
variable {P : List Bool → Set (List Step)} {theta : List Bool → List Step → ℝ × ℝ → ℝ}
    {e : List Bool} {p : List Step} {G : HoleMGeometry e p (theta e p)} {S : G.SmallLevel}
    {Xm : Type} [MetricSpace Xm] {qm : ↥coreK → Xm} {lam1 : ℝ} (C : S.ChartRadius qm lam1)

theorem ambient_modelStar_saturated (h1 : 1 < lam1) (hL : lam1 < G.L)
    (hqm : IsHoleModQuotient P theta e p lam1 qm) {x y : Ambient}
    (hx : x ∈ G.F '' C.modelStar) (he : HoleModRel P theta e p lam1 x y) : y ∈ G.F '' C.modelStar := by
  obtain ⟨b,hb,rfl⟩ := hx
  have hbB := C.modelStar_source hb
  obtain ⟨c,hcB,hy⟩ := G.modRel_source_saturated hL ⟨b,hbB,rfl⟩ he
  have hrel : HoleModRel P theta e p lam1 (G.F b) (G.F c) := hy.symm ▸ he
  refine ⟨c,?_,hy⟩
  have hN := G.modRel_radius_eq hL hbB hcB hrel
  rcases hb with hb | ⟨z,t,ht,hr,rfl⟩
  · left
    rw [bundleDisk_eq_zero _ (Poincare4D.BingShrinking.Whitehead.CantorExit.gapHalfWidth_pos e)] at hb ⊢
    change bundleRadius (theta e p) (gapHalfWidth e) b = 0 at hb
    exact hN.symm.trans hb
  · have htc : t < 9/8 := hr.trans (C.bounds _).2.2
    rw [radius_bundlePolar _ _ _ ht.le htc] at hN
    have hcp : 0 < bundleRadius (theta e p) (gapHalfWidth e) c := hN ▸ ht
    let c' : BundleOff (theta e p) (gapHalfWidth e) := ⟨c,hcp,G.cap hcB⟩
    let a := bundleToCoordinates (theta e p) (gapHalfWidth e) c'
    have hce : c = bundlePolar (theta e p) (gapHalfWidth e) (a.1,a.2.val) := by
      rw [bundlePolar_from]
      exact (congrArg Subtype.val (from_to_bundle _ _ c')).symm
    have haB : bundlePolar (theta e p) (gapHalfWidth e) (a.1,a.2.val) ∈ G.B := hce ▸ hcB
    have har : a.2.val = t := hN.symm
    have ha1 : a.2.val ≤ lam1 := har ▸ (hr.trans (C.bounds _).2.1).le
    have hp := (G.modRel_polar_iff rfl hL ht a.2.property.1 (hr.trans (C.bounds _).2.1).le ha1 z a.1 hbB haB).mp (hce ▸ hrel)
    have hge : S.g qm z = S.g qm a.1 := (S.g_kernel h1 hL hqm z a.1).mpr hp.2
    right
    refine ⟨a.1,a.2.val,a.2.property.1,?_,hce⟩
    change a.2.val < C.r (S.g qm a.1)
    rw [har,← hge]
    exact hr

theorem open_quotient_modelStar (h1 : 1 < lam1) (hL : lam1 < G.L)
    (hqm : IsHoleModQuotient P theta e p lam1 qm) :
    IsOpen (qm '' {x : ↥coreK | x.val ∈ G.F '' C.modelStar}) := by
  let : CompactSpace ↥coreK := isCompact_iff_compactSpace.mp isCompact_coreK
  have hq : IsQuotientMap qm := hqm.1.isClosedMap.isQuotientMap hqm.1 hqm.2.1
  rw [← hq.isOpen_preimage]
  have heq : qm ⁻¹' (qm '' {x : ↥coreK | x.val ∈ G.F '' C.modelStar}) =
      {x : ↥coreK | x.val ∈ G.F '' C.modelStar} := by
    ext y
    constructor
    · rintro ⟨x,hx,he⟩
      exact C.ambient_modelStar_saturated h1 hL hqm hx ((hqm.2.2 x y).mp he)
    · intro hy
      exact ⟨y,hy,rfl⟩
  rw [heq]
  exact (C.open_ambient_modelStar hqm.1).preimage continuous_subtype_val

end HoleMGeometry.SmallLevel.ChartRadius
end Poincare4D.IdealDesign.HoleParam
