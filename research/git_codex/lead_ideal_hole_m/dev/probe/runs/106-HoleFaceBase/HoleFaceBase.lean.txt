import HoleMGeometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)
namespace HoleMGeometry
variable {e : List Bool} {p : List Step} {H : ℝ × ℝ → ℝ} (G : HoleMGeometry e p H)

theorem face_abs {X : Ambient} (hX : X ∈ faceModel e) : |X.2.1-gapCentre e| = gapHalfWidth e := by
  rcases face_height hX with h | h <;> rw [h] <;> simp [abs_of_pos (gapHalfWidth_pos e)]

def faceBase (X : Ambient) (hX : X ∈ faceModel e) : G.Base :=
  ⟨tubeBundle (frameTube G.st.s X hX.1) X.2.1,
    bundleRadius_face (gapHalfWidth_pos e) G.edgeH _ _
      (by rw [frameTube,norm_twist_gauge]; exact hX.1) (face_abs hX)⟩

theorem faceBase_mem (X : Ambient) (hX : X ∈ faceModel e) :
    G.faceBase X hX ∈ holeTop H (gapHalfWidth e) (gapCentre e) := by
  let x := frameTube G.st.s X hX.1
  have hx : ‖x.val.2‖ ≤ 2 := by dsimp only [x,frameTube]; rw [norm_twist_gauge]; exact hX.1
  have hh : X.2.1 ∈ Icc (gapCentre e-gapHalfWidth e) (gapCentre e+gapHalfWidth e) := by
    have h := abs_le.mp (face_abs hX).le
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨(x.val.1,⟨x.val.2,mem_closedBall_zero_iff.mpr hx⟩,⟨X.2.1,hh⟩),?_⟩
  rfl

theorem polar_face (X : Ambient) (hX : X ∈ faceModel e) (t : Nonneg) (ht : t.val < 9/8) :
    bundlePolar H (gapHalfWidth e) (G.faceBase X hX,t.val) =
      tubeBundle (rayTube G.st.s X hX.1 t ht) (gapCentre e+t.val*(X.2.1-gapCentre e)) := by
  have htime : nonnegTime (max t.val 0) (le_max_right _ _) = t := Subtype.ext (max_eq_left t.property)
  unfold bundlePolar
  rw [htime]
  have hx : ‖(frameTube G.st.s X hX.1).val.2‖ ≤ 2 := by rw [frameTube,norm_twist_gauge]; exact hX.1
  apply bundleFlow_tube G.edgeH t _ _ _ rfl
  · exact (abs_le.mp (tube_parts_bound _ hx).1).2
  · apply cutoff_inactive_of_radius H (gapHalfWidth e) t _
    change t.val * bundleRadius H (gapHalfWidth e) (G.faceBase X hX).val < 9/8
    rw [(G.faceBase X hX).property,mul_one]
    exact ht

theorem face_ray (X : Ambient) (hX : X ∈ faceModel e) (t : Nonneg) (ht : t.val < 9/8) :
    G.F (bundlePolar H (gapHalfWidth e) (G.faceBase X hX,t.val)) = holeRay e p t.val X := by
  rw [G.polar_face X hX t ht]
  have hh := placed_holeRay G.q G.st e X hX.1 t ht
  rw [← G.path_eq] at hh
  exact hh.symm

theorem face_polar_source (X : Ambient) (hX : X ∈ faceModel e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) G.L) :
    bundlePolar H (gapHalfWidth e) (G.faceBase X hX,t) ∈ G.B := G.top_source _ (G.faceBase_mem X hX) t ht

theorem F_disk_iff {b : Bundle} (hb : b ∈ G.B) :
    G.F b ∈ placedDisk p H ↔ bundleRadius H (gapHalfWidth e) b = 0 := by
  have hd : placedDisk p H = placedDisk (G.q++[G.st]) H := congrArg (fun v : List Step => placedDisk v H) G.path_eq
  rw [hd]
  change placedBundle G.q G.st b ∈ placedDisk (G.q++[G.st]) H ↔ _
  rw [bundleDisk_preimage G.q G.st H G.disk_source G.embedding hb,bundleDisk_eq_zero H (gapHalfWidth_pos e)]
  rfl

theorem F_injOn : Set.InjOn G.F G.B := by
  intro b hb c hc he
  exact congrArg Subtype.val (G.embedding.injective (show G.B.domRestrict (placedBundle G.q G.st) ⟨b,hb⟩ =
    G.B.domRestrict (placedBundle G.q G.st) ⟨c,hc⟩ from he))

end HoleMGeometry
end Poincare4D.IdealDesign.HoleParam
