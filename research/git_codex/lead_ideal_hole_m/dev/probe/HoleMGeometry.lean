import HoleFaceExtension

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre gapHalfWidth gapHalfWidth_pos)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

theorem gap_left_eq (e : List Bool) : leftEndpoint e = gapCentre e - gapHalfWidth e := by
  rw [gapCentre_eq,gapHalfWidth_eq]
  ring

theorem gap_right_eq (e : List Bool) : rightEndpoint e = gapCentre e + gapHalfWidth e := by
  rw [gapCentre_eq,gapHalfWidth_eq]
  ring

structure HoleMGeometry (e : List Bool) (p : List Step) (H : ℝ × ℝ → ℝ) where
  q : List Step
  st : Step
  path_eq : p = q ++ [st]
  contH : Continuous H
  edgeH : ∀ x ∈ truncEdge 2, H x = gapCentre e
  B : Set Bundle
  openB : IsOpen B
  body : bundleDisk H ∪ bundleHole (leftEndpoint e) (rightEndpoint e) ⊆ B
  cap : B ⊆ {b : Bundle | bundleRadius H (gapHalfWidth e) b < 9/8}
  embedding : Topology.IsOpenEmbedding (B.domRestrict (placedBundle q st))
  core : placedBundle q st '' B ⊆ coreU
  L : ℝ
  one_lt_L : 1 < L
  L_lt_cap : L < 9/8
  top_source : ∀ z ∈ holeTop H (gapHalfWidth e) (gapCentre e), ∀ t ∈ Icc (0 : ℝ) L,
    bundlePolar H (gapHalfWidth e) (z,t) ∈ B

theorem exists_holeMGeometry {P : List Bool → Set (List Step)} (hne : ∀ e, ([] : List Step) ∉ P e)
    {rho eps kap : List Bool → ℝ} {W0 : List Bool → List Step → ℝ}
    {H : List Bool → List Step → ℝ × ℝ → ℝ}
    (hrho : ∀ e, rho e < rightEndpoint e - leftEndpoint e) (hD : IsDiskFamily P rho eps kap W0 H)
    {e : List Bool} {p : List Step} (hp : p ∈ P e) : Nonempty (HoleMGeometry e p (H e p)) := by
  rcases hD.2.1 e p hp with ⟨_,_,_,_,hH,_,_,hEdge,_⟩
  obtain ⟨q,st,B,hpath,hB,hbody,hcap,hemb,hcore,_,_⟩ := ambient_bundle_neighbourhood hne hrho hD hp
  have hKB : bundleHole (gapCentre e-gapHalfWidth e) (gapCentre e+gapHalfWidth e) ⊆ B := by
    intro b hb
    apply hbody (Or.inr ?_)
    rw [gap_left_eq,gap_right_eq]
    exact hb
  obtain ⟨L,hL,hLc,htop⟩ := exists_face_extension hH (gapHalfWidth_pos e) hEdge hB hKB
  exact ⟨⟨q,st,hpath,hH,hEdge,B,hB,hbody,hcap,hemb,hcore,L,hL,hLc,htop⟩⟩

namespace HoleMGeometry
variable {e : List Bool} {p : List Step} {H : ℝ × ℝ → ℝ} (G : HoleMGeometry e p H)

abbrev Base (_G : HoleMGeometry e p H) := BundleBase H (gapHalfWidth e)
def F : Bundle → Ambient := placedBundle G.q G.st

theorem disk_source : bundleDisk H ⊆ G.B := fun _ h => G.body (Or.inl h)
theorem hole_source : bundleHole (gapCentre e-gapHalfWidth e) (gapCentre e+gapHalfWidth e) ⊆ G.B := by
  intro b hb
  apply G.body (Or.inr ?_)
  rw [gap_left_eq,gap_right_eq]
  exact hb

def corePoint (b : ↥G.B) : ↥coreK :=
  ⟨G.F b.val, coreU_subset_coreK (G.core ⟨b.val,b.property,rfl⟩)⟩

theorem continuous_corePoint : Continuous G.corePoint := G.embedding.continuous.subtype_mk _

theorem exists_small_level : ∃ rho : ℝ, 0 < rho ∧ rho < 1 ∧
    ∀ z : G.Base, bundlePolar H (gapHalfWidth e) (z,rho) ∈ G.B := by
  obtain ⟨eps,heps,heps1,hepsB⟩ := disk_radius_proper G.contH (gapHalfWidth_pos e) G.openB G.disk_source
  refine ⟨eps/2,by linarith,by linarith,?_⟩
  intro z
  apply hepsB
  rw [radius_bundlePolar H (gapHalfWidth e) z (by linarith) (by linarith)]
  linarith

end HoleMGeometry
end Poincare4D.IdealDesign.HoleParam
