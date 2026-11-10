import HoleFaceBase
import HolePolarLaws

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth)
namespace HoleMGeometry
variable {e : List Bool} {p : List Step} {H : ℝ × ℝ → ℝ} (G : HoleMGeometry e p H)

def DirectionRel (P : List Bool → Set (List Step)) (z w : G.Base) : Prop :=
  z = w ∨ ∃ (X : Ambient) (hX : X ∈ faceModel e) (Y : Ambient) (hY : Y ∈ faceModel e),
    (∀ n : ℕ, SameStagePiece P n (lift4 (pathMap p) X) (lift4 (pathMap p) Y)) ∧
      z = G.faceBase X hX ∧ w = G.faceBase Y hY

theorem DirectionRel.height_eq (P : List Bool → Set (List Step)) {z w : G.Base} (h : G.DirectionRel P z w) :
    bundleHoleHeight H (gapHalfWidth e) (gapCentre e) z = bundleHoleHeight H (gapHalfWidth e) (gapCentre e) w := by
  rcases h with rfl | ⟨X,hX,Y,hY,_,rfl,rfl⟩
  · rfl
  · have hx := bundleHoleHeight_face G.contH (Poincare4D.BingShrinking.Whitehead.CantorExit.gapHalfWidth_pos e)
      G.edgeH _ (G.faceBase_mem X hX)
    have hy := bundleHoleHeight_face G.contH (Poincare4D.BingShrinking.Whitehead.CantorExit.gapHalfWidth_pos e)
      G.edgeH _ (G.faceBase_mem Y hY)
    exact hx.trans hy.symm

/-- The positive cone fibres of the frozen model relation are exactly projected
face classes at one radius. -/
theorem modRel_polar_iff {P : List Bool → Set (List Step)}
    {theta : List Bool → List Step → ℝ × ℝ → ℝ} (hH : H = theta e p)
    {lam1 : ℝ} (hL : lam1 < G.L) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hr1 : r ≤ lam1) (hs1 : s ≤ lam1) (z w : G.Base)
    (hz : bundlePolar H (gapHalfWidth e) (z,r) ∈ G.B)
    (hw : bundlePolar H (gapHalfWidth e) (w,s) ∈ G.B) :
    HoleModRel P theta e p lam1 (G.F (bundlePolar H (gapHalfWidth e) (z,r)))
      (G.F (bundlePolar H (gapHalfWidth e) (w,s))) ↔ r = s ∧ G.DirectionRel P z w := by
  have hrc : r < 9/8 := (hr1.trans_lt hL).trans G.L_lt_cap
  have hsc : s < 9/8 := (hs1.trans_lt hL).trans G.L_lt_cap
  constructor
  · rintro (he | hd | ⟨t,ht,ht1,X,hX,Y,hY,hstage,hx,hy⟩)
    · have heB := G.F_injOn hz hw he
      have hi := bundlePolar_inj ⟨hr,hrc⟩ ⟨hs,hsc⟩ heB
      exact ⟨hi.2,Or.inl hi.1⟩
    · have hdisk := hd.1
      rw [← hH] at hdisk
      have hzero := (G.F_disk_iff hz).mp hdisk
      rw [radius_bundlePolar H (gapHalfWidth e) z hr.le hrc] at hzero
      exact (hr.ne' hzero).elim
    · have htc : t < 9/8 := (ht1.trans_lt hL).trans G.L_lt_cap
      let tn := nonnegTime t ht.le
      have hxB : bundlePolar H (gapHalfWidth e) (G.faceBase X hX,t) ∈ G.B :=
        G.face_polar_source X hX ⟨ht.le,(ht1.trans_lt hL).le⟩
      have hyB : bundlePolar H (gapHalfWidth e) (G.faceBase Y hY,t) ∈ G.B :=
        G.face_polar_source Y hY ⟨ht.le,(ht1.trans_lt hL).le⟩
      have hxe : bundlePolar H (gapHalfWidth e) (z,r) = bundlePolar H (gapHalfWidth e) (G.faceBase X hX,t) := by
        apply G.F_injOn hz hxB
        exact hx.trans (G.face_ray X hX tn htc).symm
      have hye : bundlePolar H (gapHalfWidth e) (w,s) = bundlePolar H (gapHalfWidth e) (G.faceBase Y hY,t) := by
        apply G.F_injOn hw hyB
        exact hy.trans (G.face_ray Y hY tn htc).symm
      have hiX := bundlePolar_inj ⟨hr,hrc⟩ ⟨ht,htc⟩ hxe
      have hiY := bundlePolar_inj ⟨hs,hsc⟩ ⟨ht,htc⟩ hye
      exact ⟨hiX.2.trans hiY.2.symm,Or.inr ⟨X,hX,Y,hY,hstage,hiX.1,hiY.1⟩⟩
  · rintro ⟨hrs,he⟩
    subst s
    rcases he with he | ⟨X,hX,Y,hY,hstage,hz',hw'⟩
    · subst w
      exact Or.inl rfl
    · subst z
      subst w
      refine Or.inr (Or.inr ⟨r,hr,hr1,X,hX,Y,hY,hstage,?_,?_⟩)
      · exact G.face_ray X hX (nonnegTime r hr.le) hrc
      · exact G.face_ray Y hY (nonnegTime r hr.le) hrc

end HoleMGeometry
end Poincare4D.IdealDesign.HoleParam
