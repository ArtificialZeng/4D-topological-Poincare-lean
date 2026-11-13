import IdealNullFactorData
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Metric Topology
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
open Poincare4D.BingShrinking (restrictPiece)

theorem stepTwo_annular {P θ} (M : AlphaCoreModel P θ) (hA : AdmissibleDesign P θ) :
    MajorantNearHomeomorphismRel (imageRestriction M.α₂ (firstOpen M))
      (Subtype.val ⁻¹' (firstMap M '' coreFixed)) := by
  letI : CompactSpace ↥(M.π '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image M.stepOne.1)
  letI := model_compact_second M
  obtain ⟨hn,hstar⟩ := disk_null_star M hA
  have hc : IsClosed (firstMap M '' coreFixed) := isClosed_collar_image M.π M.stepOne.1
  apply imageRestriction_countableNull M.α₂ M.disk.1 M.disk.2.1 hn hstar (firstOpen M)
    (secondOpen_open M hA) (factor_saturations M hA).2.1 _ hc
  obtain ⟨hP,hne,ρ,ε,κ,W,hρ,hF,hsep⟩ := hA
  obtain ⟨-,hdisj,-⟩ := idealDiskNull_holds P hP hne ρ ε κ W θ hρ hF M.π M.stepOne
  intro y hnt
  obtain ⟨e,p,hp,hfib⟩ := diskQuotient_fibre hdisj M.disk hnt
  rw [hfib,Set.disjoint_left]
  intro u hu huA
  exact collar_image_misses_disks hP hne hρ hF M.π M.stepOne e p hp u huA hu

theorem stepThree_annular {P θ} (M : AlphaCoreModel P θ)
    (hs : idealStepThreeTarget) (hA : AdmissibleDesign P θ) :
    MajorantNearHomeomorphismRel (imageRestriction M.α₃ (secondOpen M))
      (Subtype.val ⁻¹' (M.α₂ '' (firstMap M '' coreFixed))) := by
  letI : CompactSpace ↥(M.π '' coreK) := isCompact_iff_compactSpace.1 (isCompact_coreK.image M.stepOne.1)
  letI := model_compact_second M
  letI := model_compact_final M
  obtain ⟨hn,hstar⟩ := hole_null_star M hs hA
  have hc : IsClosed (M.α₂ '' (firstMap M '' coreFixed)) :=
    ((isClosed_collar_image M.π M.stepOne.1).isCompact.image M.disk.1).isClosed
  apply imageRestriction_countableNull M.α₃ M.hole.1 M.hole.2.1 hn hstar (secondOpen M)
    (thirdOpen_open M hA) (factor_saturations M hA).2.2 _ hc
  obtain ⟨hP,hne,ρ,ε,κ,W,hρ,hF,hsep⟩ := hA
  obtain ⟨-,hdisj,-,-,hfixed⟩ :=
    (idealHoles_holds P hP hne ρ ε κ W θ hρ hF M.π M.stepOne).2.2.2 M.α₂ M.disk
  intro y hnt
  obtain ⟨e,p,hp,hfib⟩ := holeQuotient_fibre hdisj M.hole hnt
  rw [hfib,Set.disjoint_left]
  rintro u hu ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact hfixed e p hp x hx hu
end Poincare4D.AnnularLayers
