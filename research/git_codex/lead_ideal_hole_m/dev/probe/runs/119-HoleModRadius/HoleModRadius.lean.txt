import HoleDirectionRel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapHalfWidth)
namespace HoleMGeometry
variable {P : List Bool → Set (List Step)} {theta : List Bool → List Step → ℝ × ℝ → ℝ}
    {e : List Bool} {p : List Step} (G : HoleMGeometry e p (theta e p)) {lam1 : ℝ}

theorem modRel_radius_eq (hL : lam1 < G.L) {b c : Bundle} (hb : b ∈ G.B) (hc : c ∈ G.B)
    (he : HoleModRel P theta e p lam1 (G.F b) (G.F c)) :
    bundleRadius (theta e p) (gapHalfWidth e) b = bundleRadius (theta e p) (gapHalfWidth e) c := by
  rcases he with he | hd | ⟨t,ht,ht1,X,hX,Y,hY,_,hx,hy⟩
  · exact congrArg (bundleRadius (theta e p) (gapHalfWidth e)) (G.F_injOn hb hc he)
  · rw [(G.F_disk_iff hb).mp hd.1,(G.F_disk_iff hc).mp hd.2]
  · have htc : t < 9/8 := (ht1.trans_lt hL).trans G.L_lt_cap
    let tn := nonnegTime t ht.le
    have hxB := G.face_polar_source X hX ⟨ht.le,(ht1.trans_lt hL).le⟩
    have hyB := G.face_polar_source Y hY ⟨ht.le,(ht1.trans_lt hL).le⟩
    have hxe := G.F_injOn hb hxB (hx.trans (G.face_ray X hX tn htc).symm)
    have hye := G.F_injOn hc hyB (hy.trans (G.face_ray Y hY tn htc).symm)
    rw [hxe,hye,radius_bundlePolar _ _ _ ht.le htc,radius_bundlePolar _ _ _ ht.le htc]

theorem modRel_source_saturated (hL : lam1 < G.L) {x y : Ambient}
    (hx : x ∈ G.F '' G.B) (he : HoleModRel P theta e p lam1 x y) : y ∈ G.F '' G.B := by
  rcases he with he | hd | ⟨t,ht,ht1,X,hX,Y,hY,_,_,hy⟩
  · exact he ▸ hx
  · have him := placed_bundleDisk G.q G.st (theta e p)
    rw [← G.path_eq] at him
    rw [← him] at hd
    obtain ⟨b,hb,hy⟩ := hd.2
    exact ⟨b,G.disk_source hb,hy⟩
  · have htc : t < 9/8 := (ht1.trans_lt hL).trans G.L_lt_cap
    refine ⟨bundlePolar (theta e p) (gapHalfWidth e) (G.faceBase Y hY,t),
      G.face_polar_source Y hY ⟨ht.le,(ht1.trans_lt hL).le⟩,?_⟩
    exact (G.face_ray Y hY (nonnegTime t ht.le) htc).trans hy.symm

end HoleMGeometry
end Poincare4D.IdealDesign.HoleParam
