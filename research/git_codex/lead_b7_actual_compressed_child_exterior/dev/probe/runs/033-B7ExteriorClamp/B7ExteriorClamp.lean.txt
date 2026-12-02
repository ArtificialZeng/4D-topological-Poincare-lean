import B7ExteriorCover
import B7ExteriorRadial

/-! Actual radial clamp with closed pasting at the real cutoff. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open SmoothStageLead SeamCompression B7BBranch Row4Design

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}
local notation "R" => branchSet Q m (seamPort s)

variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)

variable (D : Set ↥(Stage (B7A.tree Q (seamPort s)) m))
variable (hmeet : D ∩ PlacementContractR3.physicalBoundary (B7A.tree Q (seamPort s)) m = range (PlacementContractR3.rootMark (B7A.tree Q (seamPort s)) m))

include hmeet in
/-- The removed zero-depth ring is the only obstruction to using the clamp
on the new exterior. The positive-depth terminal radius stays in the exterior. -/
theorem clampValue_mem_cutExterior (u : unitInterval) {x : Stage Q (m + 1)}
    (hx : x ∈ cutExterior C hh hhε hp hl hs D) :
    clampValue C h lam (u,x) ∈ cutExterior C hh hhε hp hl hs D := by
  have ha := hx.1
  rw [exterior_eq_union C hh hhε hp hl hs D] at ha
  rcases ha with hf | hshell
  · rwa [clampValue_fixed C hh hhε hp hl hs u hf.1]
  have hi : x ∈ cutExterior C hh hhε hp hl hs D ∩ shell C h lam := ⟨hx,hshell⟩
  rw [cutExterior_inter_shell C hh hhε hp hl hs D] at hi
  obtain ⟨q,⟨hq,ht⟩,rfl⟩ := hi
  have hqs := shellCoords_subset_strip s.delta h lam hq
  let p := clampCoord s.delta h lam (u,q)
  have hps : p ∈ strip s.delta h := clamp_in_strip (delta_pos C) hh hp hl hqs u
  have hb := clamp_norm_bounds (delta_pos C) hh hp hl hqs hq.2.2.1.le u
  rw [clampValue_gamma C hh hhε hp hl hqs]
  change C.Γ p ∈ cutExterior C hh hhε hp hl hs D
  refine ⟨⟨closedStripImage_subset_branch C hs hhε ⟨p,hps,rfl⟩,?_⟩,?_⟩
  · rcases lt_or_eq_of_le hb.1 with hlt | he
    · exact (shell_subset_exterior C hh hhε hp hl hs D ⟨p,⟨hq.1,hq.2.1,hlt,hps.2.2⟩,rfl⟩).2
    · exact compressed_interface_avoids_child C hh hhε hp hl hs D hmeet hps ht he.symm
  · intro h0
    exact (show 0 < p.1.im from ht).ne' ((gamma_mem_zeroRing_iff C hh hhε hps).1 h0).1

include hmeet in
/-- Strong deformation of the actual cut exterior onto the compressed old exterior. -/
def cutRetraction : RetractionTrack (cutExterior C hh hhε hp hl hs D) (imageExterior C hh hhε hp hl hs D) := by
  let A := cutExterior C hh hhε hp hl hs D
  let g := fun p : unitInterval × A => (p.1,p.2.val)
  have hg : Continuous g := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let f := fun p : unitInterval × A => clampValue C h lam (g p)
  have hf : Continuous f := (continuousOn_clampValue C hh hhε hp hl hs).comp_continuous hg
    fun p => ⟨mem_univ _,p.2.property.1.1⟩
  have hm (p : unitInterval × A) : f p ∈ A := clampValue_mem_cutExterior C hh hhε hp hl hs D hmeet p.1 p.2.property
  refine ⟨imageExterior_subset_cut C hh hhε hp hl hs D hmeet,⟨fun p => ⟨f p,hm p⟩,hf.subtype_mk hm⟩,?_,?_,?_⟩
  · exact fun x => Subtype.ext (clampValue_zero C hh hhε hp hl x.val)
  · exact fun x => ⟨clampValue_finish C hh hhε hp hl hs x.property.1.1,(hm (1,x)).1.2⟩
  · exact fun x hx u => Subtype.ext (clampValue_fixed C hh hhε hp hl hs u hx.1)

end Poincare4D.B7Exterior
