import A9XCapRimExtension4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private abbrev DiskTrack := unitInterval × UnitDisk

def gluedCapPieces : Bool → Set DiskTrack
  | false => {p | ‖(p.2 : ℂ)‖ ≤ 3/4}
  | true => {p | 3/4 ≤ ‖(p.2 : ℂ)‖}

private theorem gluedCapPieces_closed (b : Bool) : IsClosed (gluedCapPieces b) := by
  have h : Continuous (fun p : DiskTrack => ‖(p.2 : ℂ)‖) :=
    (continuous_subtype_val.comp continuous_snd).norm
  cases b
  · exact isClosed_le h continuous_const
  · exact isClosed_le continuous_const h

private theorem gluedCapPieces_cover : ⋃ b, gluedCapPieces b = univ := by
  apply eq_univ_of_forall
  intro p
  rcases le_total ‖(p.2 : ℂ)‖ (3/4) with h | h
  · exact mem_iUnion.mpr ⟨false,h⟩
  · exact mem_iUnion.mpr ⟨true,h⟩

def gluedCapInnerCoordinate : C(gluedCapPieces false,unitInterval × UnitDisk) := by
  let F := fun p : gluedCapPieces false => (4/3 : ℝ) • (p.val.2 : ℂ)
  have hf (p : gluedCapPieces false) : F p ∈ UnitDisk := by
    rw [mem_closedBall_zero_iff]
    change ‖(4/3 : ℝ) • (p.val.2 : ℂ)‖ ≤ 1
    rw [norm_smul,show ‖(4/3 : ℝ)‖ = 4/3 by norm_num]
    have hp : ‖(p.val.2 : ℂ)‖ ≤ 3/4 := p.property
    linarith
  have hc : Continuous F :=
    (continuous_const_smul _).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  exact ⟨fun p => (p.val.1,⟨F p,hf p⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk (hc.subtype_mk hf)⟩

def gluedCapCollarCoordinate : C(gluedCapPieces true,unitInterval × UnfoldedCollarCircle) := by
  let Z := fun p : gluedCapPieces true => (p.val.2 : ℂ)
  let P := fun p : gluedCapPieces true => ‖Z p‖⁻¹ • Z p
  let S := fun p : gluedCapPieces true => ‖Z p‖⁻¹ - 1
  have hc : Continuous Z := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have h₀ (p : gluedCapPieces true) : 0 < ‖Z p‖ := (by norm_num : (0:ℝ)<3/4).trans_le p.property
  have hN (p : gluedCapPieces true) : ‖Z p‖ ≤ 1 := mem_closedBall_zero_iff.mp p.val.2.property
  have hP (p : gluedCapPieces true) : P p ∈ S1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖Z p‖⁻¹ • Z p‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (h₀ p).le),inv_mul_cancel₀ (h₀ p).ne']
  have hS (p : gluedCapPieces true) : S p ∈ Icc (-(1/7) : ℝ) (1/3) := by
    have h₁ : 1 ≤ ‖Z p‖⁻¹ := (one_le_inv₀ (h₀ p)).mpr (hN p)
    have h₂ : ‖Z p‖⁻¹ ≤ 4/3 := by
      apply (inv_le_iff_one_le_mul₀ (h₀ p)).mpr
      have hp : 3/4 ≤ ‖Z p‖ := p.property
      linarith
    change -(1/7 : ℝ) ≤ ‖Z p‖⁻¹-1 ∧ ‖Z p‖⁻¹-1 ≤ 1/3
    exact ⟨by linarith,by linarith⟩
  have hi := hc.norm.inv₀ (fun p => (h₀ p).ne')
  exact ⟨fun p => (p.val.1,⟨P p,hP p⟩,⟨S p,hS p⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk
      (((hi.smul hc).subtype_mk hP).prodMk ((hi.sub continuous_const).subtype_mk hS))⟩

variable {Q : LevelTree} (R : OutputsR32 Q) (a : PortIndex Q 1)
variable (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1)

private def gluedPieceMap : ∀ i, C(gluedCapPieces i,Complement Q)
  | false => (unfoldedInnerCapTrack R a b r hr).comp gluedCapInnerCoordinate
  | true => (unfoldedCircleCollarPush R a b r hr).comp gluedCapCollarCoordinate

private theorem gluedPieces_agree :
    ∀ i j p (hi : p ∈ gluedCapPieces i) (hj : p ∈ gluedCapPieces j),
      gluedPieceMap R a b r hr i ⟨p,hi⟩ = gluedPieceMap R a b r hr j ⟨p,hj⟩ := by
  have h (p : DiskTrack) (hi : p ∈ gluedCapPieces false) (hj : p ∈ gluedCapPieces true) :
      gluedPieceMap R a b r hr false ⟨p,hi⟩ = gluedPieceMap R a b r hr true ⟨p,hj⟩ := by
    have hρ : ‖(p.2 : ℂ)‖ = 3/4 := le_antisymm hi hj
    let u := (gluedCapCollarCoordinate ⟨p,hj⟩).2.1
    have hu : gluedCapInnerCoordinate ⟨p,hi⟩ = (p.1,rim u) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change (4/3 : ℝ) • (p.2 : ℂ) = ‖(p.2 : ℂ)‖⁻¹ • (p.2 : ℂ)
        rw [hρ]
        norm_num
    have hv : gluedCapCollarCoordinate ⟨p,hj⟩ = (p.1,u,unfoldedJoinParameter) := by
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · apply Subtype.ext
          change ‖(p.2 : ℂ)‖⁻¹-1 = 1/3
          rw [hρ]
          norm_num
    change unfoldedInnerCapTrack R a b r hr (gluedCapInnerCoordinate ⟨p,hi⟩) =
      unfoldedCircleCollarPush R a b r hr (gluedCapCollarCoordinate ⟨p,hj⟩)
    rw [hu,hv,unfoldedInnerCapTrack_agrees_collar]
  intro i j p hi hj
  cases i <;> cases j
  · rfl
  · exact h p hi hj
  · exact (h p hj hi).symm
  · rfl

/-- Continuous gluing of the prescribed collar motion to the original cap,
with the old inner disk rescaled and a moving annulus at the radius-3/4 cut. -/
def unfoldedGluedCapTrack : C(unitInterval × UnitDisk,Complement Q) :=
  ContinuousMap.liftClosedCover gluedCapPieces (gluedPieceMap R a b r hr) (gluedPieces_agree R a b r hr)
    gluedCapPieces_cover gluedCapPieces_closed (locallyFinite_of_finite _)

theorem unfoldedGluedCapTrack_collar (m : unitInterval) (z : UnitDisk) (hz : 3/4 ≤ ‖(z : ℂ)‖) :
    unfoldedGluedCapTrack R a b r hr (m,z) =
      unfoldedCircleCollarPush R a b r hr (gluedCapCollarCoordinate ⟨(m,z),hz⟩) :=
  ContinuousMap.liftClosedCover_coe (S := gluedCapPieces) (φ := gluedPieceMap R a b r hr)
    (hφ := gluedPieces_agree R a b r hr) (hcov := gluedCapPieces_cover)
    (hclosed := gluedCapPieces_closed) (hfinite := locallyFinite_of_finite _) (i := true) ⟨(m,z),hz⟩

theorem unfoldedGluedCapTrack_inside (m : unitInterval) (z : UnitDisk) (hz : ‖(z : ℂ)‖ ≤ 3/4) :
    unfoldedGluedCapTrack R a b r hr (m,z) =
      unfoldedInnerCapTrack R a b r hr (gluedCapInnerCoordinate ⟨(m,z),hz⟩) :=
  ContinuousMap.liftClosedCover_coe (S := gluedCapPieces) (φ := gluedPieceMap R a b r hr)
    (hφ := gluedPieces_agree R a b r hr) (hcov := gluedCapPieces_cover)
    (hclosed := gluedCapPieces_closed) (hfinite := locallyFinite_of_finite _) (i := false) ⟨(m,z),hz⟩

end Poincare4D.A9X
