import DiskRadialMaps

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
namespace Poincare4D.CollarFillingInsertion
open WhiskeredWhitney ActualWhitneyCircle
universe u

/-- Closed-piece pasting after actual radial reparametrization. On the inner
seam the original boundary equation supplies equality in arbitrary X; no
addition, averaging, extension certificate, or linear structure on X is used. -/
theorem genericDiskInsertionTarget_holds : genericDiskInsertionTarget.{u} := by
  intro X _ D U K hU hK hboundary hagree
  obtain ⟨a,ha,ha1,hann⟩ := exists_disk_annulus U hU hboundary
  let b := (1+a)/2
  have hab : a<b := by dsimp [b]; linarith
  have hb : 0<b := ha.trans hab
  have hb1 : b<1 := by dsimp [b]; linarith
  let L : Set ClosedDisk := {z | ‖z.val‖≤a}
  have hR : Continuous (fun z : ClosedDisk => ‖z.val‖) := continuous_subtype_val.norm
  have hLc : IsClosed L := isClosed_le hR continuous_const
  have hcl : closure Lᶜ⊆{z : ClosedDisk | a≤‖z.val‖} := by
    apply closure_minimal
    · intro z hz
      change ¬‖z.val‖≤a at hz
      exact le_of_lt (lt_of_not_ge hz)
    · exact isClosed_le continuous_const hR
  have hout : ContinuousOn (fun z => K (outerRadial a ha z)) {z : ClosedDisk | a≤‖z.val‖} := by
    apply hK.comp (continuous_outerRadial a ha).continuousOn
    intro z hz
    exact hann _ (hab.le.trans (outerRadial_annulus a ha ha1 z hz))
  have hcont : Continuous (fun z : ClosedDisk =>
      if z∈L then D (innerRadial a ha z) else K (outerRadial a ha z)) := by
    apply continuous_if
    · intro z hz
      have hle : ‖z.val‖≤a := by
        have hh : z∈closure L := hz.1
        change z∈L
        exact hLc.closure_eq ▸ hh
      have hz' : z∈closure Lᶜ := by rw [closure_compl]; exact hz.2
      have hge : a≤‖z.val‖ := hcl hz'
      rw [outerRadial_at_seam a ha ha1 z (le_antisymm hle hge)]
      exact (hagree _ (innerRadial_norm a ha z hge)).symm
    · exact (D.continuous.comp (continuous_innerRadial a ha)).continuousOn
    · exact hout.mono hcl
  let F : C(ClosedDisk,X) := ⟨_,hcont⟩
  have houter : ∀ z : ClosedDisk, b≤‖z.val‖ → z∈U ∧ F z=K z := by
    intro z hz
    refine ⟨hann z (hab.le.trans hz),?_⟩
    change (if z∈L then D (innerRadial a ha z) else K (outerRadial a ha z))=K z
    have hn : z∉L := by change ¬‖z.val‖≤a; linarith
    rw [ite_eq_right hn,outerRadial_eq_self a ha ha1 z hz]
  refine ⟨b,F,hb,hb1,houter,?_⟩
  intro z hz
  exact ((houter z (by rw [hz]; exact hb1.le)).2).trans (hagree z hz)

end Poincare4D.CollarFillingInsertion

#print axioms Poincare4D.CollarFillingInsertion.genericDiskInsertionTarget_holds
