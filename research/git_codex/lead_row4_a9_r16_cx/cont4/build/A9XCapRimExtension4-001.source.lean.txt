import A9XPushedCap3
import A9XStatementsR32

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private def capTrackCut (t : unitInterval) : ℝ := 1-t.val/4

private theorem capTrackCut_pos (t : unitInterval) : 0 < capTrackCut t := by
  unfold capTrackCut
  linarith [t.property.2]

private theorem capTrackCut_le_one (t : unitInterval) : capTrackCut t ≤ 1 := by
  unfold capTrackCut
  linarith [t.property.1]

private theorem capTrackCut_continuous : Continuous capTrackCut :=
  continuous_const.sub (continuous_subtype_val.div_const _)

private abbrev DiskTrack := unitInterval × UnitDisk

private def capTrackPieces : Bool → Set DiskTrack
  | false => {p | ‖(p.2 : ℂ)‖ ≤ capTrackCut p.1}
  | true => {p | capTrackCut p.1 ≤ ‖(p.2 : ℂ)‖}

private theorem capTrackPieces_closed (b : Bool) : IsClosed (capTrackPieces b) := by
  have h : Continuous (fun p : DiskTrack => ‖(p.2 : ℂ)‖) :=
    (continuous_subtype_val.comp continuous_snd).norm
  cases b
  · exact isClosed_le h (capTrackCut_continuous.comp continuous_fst)
  · exact isClosed_le (capTrackCut_continuous.comp continuous_fst) h

private theorem capTrackPieces_cover : ⋃ b, capTrackPieces b = univ := by
  apply eq_univ_of_forall
  intro p
  rcases le_total ‖(p.2 : ℂ)‖ (capTrackCut p.1) with h | h
  · exact mem_iUnion.mpr ⟨false,h⟩
  · exact mem_iUnion.mpr ⟨true,h⟩

private def capTrackInner : C(capTrackPieces false,UnitDisk) := by
  have hf (p : capTrackPieces false) : (capTrackCut p.val.1)⁻¹ • (p.val.2 : ℂ) ∈ UnitDisk := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (capTrackCut_pos _).le)]
    exact (inv_mul_le_iff₀ (capTrackCut_pos _)).mpr (by rw [mul_one]; exact p.property)
  exact ⟨fun p => ⟨_,hf p⟩,
    ((((capTrackCut_continuous.comp (continuous_fst.comp continuous_subtype_val)).inv₀
        (fun p => (capTrackCut_pos p.val.1).ne')).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk hf⟩

private theorem outer_norm_pos (p : capTrackPieces true) : 0 < ‖(p.val.2 : ℂ)‖ :=
  (capTrackCut_pos _).trans_le p.property

private def capTrackOuter : C(capTrackPieces true,unitInterval × S1) := by
  let T := fun p : capTrackPieces true => 4*(‖(p.val.2 : ℂ)‖-capTrackCut p.val.1)
  have hT (p : capTrackPieces true) : T p ∈ unitInterval := by
    have h := mem_closedBall_zero_iff.mp p.val.2.property
    have hw : capTrackCut p.val.1 ≤ ‖(p.val.2 : ℂ)‖ := p.property
    change 0 ≤ T p ∧ T p ≤ 1
    dsimp [T,capTrackCut] at *
    exact ⟨by linarith,by linarith [p.val.1.property.2]⟩
  have hz : Continuous (fun p : capTrackPieces true => (p.val.2 : ℂ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have ht : Continuous T := continuous_const.mul (hz.norm.sub
    (capTrackCut_continuous.comp (continuous_fst.comp continuous_subtype_val)))
  have hp (p : capTrackPieces true) : ‖(p.val.2 : ℂ)‖⁻¹ • (p.val.2 : ℂ) ∈ S1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (outer_norm_pos p).le),inv_mul_cancel₀ (outer_norm_pos p).ne']
  exact ⟨fun p => (⟨T p,hT p⟩,⟨_,hp p⟩),
    (ht.subtype_mk hT).prodMk (((hz.norm.inv₀ (fun p => (outer_norm_pos p).ne')).smul hz).subtype_mk hp)⟩

section
variable {X : Type*} [TopologicalSpace X] (d : C(UnitDisk,X)) (g : C(unitInterval × S1,X))
variable (hg : ∀ u : S1, g (0,u) = d (rim u))

private def capTrackMap : ∀ b, C(capTrackPieces b,X)
  | false => d.comp capTrackInner
  | true => g.comp capTrackOuter

include hg in
private theorem capTrack_agree :
    ∀ i j p (hi : p ∈ capTrackPieces i) (hj : p ∈ capTrackPieces j),
      capTrackMap d g i ⟨p,hi⟩ = capTrackMap d g j ⟨p,hj⟩ := by
  have he (p : DiskTrack) (hI : p ∈ capTrackPieces false) (hO : p ∈ capTrackPieces true) :
      capTrackMap d g false ⟨p,hI⟩ = capTrackMap d g true ⟨p,hO⟩ := by
    have hn : ‖(p.2 : ℂ)‖ = capTrackCut p.1 := le_antisymm hI hO
    let u := (capTrackOuter ⟨p,hO⟩).2
    have ht : (capTrackOuter ⟨p,hO⟩).1 = 0 := by
      apply Subtype.ext
      change 4*(‖(p.2 : ℂ)‖-capTrackCut p.1) = 0
      rw [hn,sub_self,mul_zero]
    have harg : capTrackInner ⟨p,hI⟩ = rim u := by
      apply Subtype.ext
      change (capTrackCut p.1)⁻¹ • (p.2 : ℂ) = ‖(p.2 : ℂ)‖⁻¹ • (p.2 : ℂ)
      rw [hn]
    have hq : capTrackOuter ⟨p,hO⟩ = (0,u) := Prod.ext ht rfl
    change d (capTrackInner ⟨p,hI⟩) = g (capTrackOuter ⟨p,hO⟩)
    rw [harg,hq,hg]
  intro i j p hi hj
  cases i <;> cases j
  · rfl
  · exact he p hi hj
  · exact (he p hj hi).symm
  · rfl

/-- Extend a rim homotopy over the actual parametrized disk by pushing
the original disk into the smaller concentric disk. -/
def capRimExtension : C(unitInterval × UnitDisk,X) :=
  ContinuousMap.liftClosedCover capTrackPieces (capTrackMap d g) (capTrack_agree d g hg)
    capTrackPieces_cover capTrackPieces_closed (locallyFinite_of_finite _)

theorem capRimExtension_initial (z : UnitDisk) : capRimExtension d g hg (0,z) = d z := by
  have hcut : capTrackCut (0 : unitInterval) = 1 := by norm_num [capTrackCut]
  have h : (0,z) ∈ capTrackPieces false := by
    change ‖(z : ℂ)‖ ≤ capTrackCut 0
    rw [hcut]
    exact mem_closedBall_zero_iff.mp z.property
  have he := ContinuousMap.liftClosedCover_coe (S := capTrackPieces)
    (φ := capTrackMap d g) (hφ := capTrack_agree d g hg) (hcov := capTrackPieces_cover)
    (hclosed := capTrackPieces_closed) (hfinite := locallyFinite_of_finite _) (i := false) ⟨(0,z),h⟩
  change capRimExtension d g hg (0,z) = d (capTrackInner ⟨(0,z),h⟩) at he
  rw [he]
  apply congrArg d
  apply Subtype.ext
  change (capTrackCut 0)⁻¹ • (z : ℂ) = z.val
  rw [hcut,inv_one,one_smul]

theorem capRimExtension_rim (m : unitInterval) (u : S1) :
    capRimExtension d g hg (m,rim u) = g (m,u) := by
  have hn := mem_sphere_zero_iff_norm.mp u.property
  have h : (m,rim u) ∈ capTrackPieces true := by
    change capTrackCut m ≤ ‖(u : ℂ)‖
    rw [hn]
    exact capTrackCut_le_one m
  have he := ContinuousMap.liftClosedCover_coe (S := capTrackPieces)
    (φ := capTrackMap d g) (hφ := capTrack_agree d g hg) (hcov := capTrackPieces_cover)
    (hclosed := capTrackPieces_closed) (hfinite := locallyFinite_of_finite _) (i := true) ⟨(m,rim u),h⟩
  change capRimExtension d g hg (m,rim u) = g (capTrackOuter ⟨(m,rim u),h⟩) at he
  rw [he]
  apply congrArg g
  apply Prod.ext <;> apply Subtype.ext
  · change 4*(‖(u : ℂ)‖-capTrackCut m) = m.val
    rw [hn]
    unfold capTrackCut
    ring
  · change ‖(u : ℂ)‖⁻¹ • (u : ℂ) = u.val
    rw [hn,inv_one,one_smul]

end

abbrev unfoldedJoinParameter : Set.Icc (-(1/7) : ℝ) (1/3) := ⟨1/3,by norm_num,le_rfl⟩

def unfoldedJoinRimTrack {Q : LevelTree} (R : OutputsR32 Q) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) : C(unitInterval × S1,Complement Q) :=
  (unfoldedCircleCollarPush R a b r hr).comp
    ⟨fun p => (p.1,p.2,unfoldedJoinParameter),
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)⟩

theorem unfoldedJoinRimTrack_initial {Q : LevelTree} (R : OutputsR32 Q) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) (u : S1) :
    unfoldedJoinRimTrack R a b r hr (0,u) = (R.compression a.1 a.2).cap (rim u) := by
  change unfoldedCircleCollarPush R a b r hr (0,(u,unfoldedJoinParameter)) = _
  rw [unfoldedCircleCollarPush_initial]
  change unfoldedAtOneSeventh R a (compressionMeridian u b (1/3)) = _
  rw [unfoldedInnerJoin_read,(R.compression a.1 a.2).cap_boundary]

/-- With the inner cap rescaled to the unit disk, extend the collar's
joint boundary at the radius-3/4 cut for every homotopy time. -/
def unfoldedInnerCapTrack {Q : LevelTree} (R : OutputsR32 Q) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) : C(unitInterval × UnitDisk,Complement Q) :=
  capRimExtension (R.compression a.1 a.2).cap (unfoldedJoinRimTrack R a b r hr)
    (unfoldedJoinRimTrack_initial R a b r hr)

theorem unfoldedInnerCapTrack_initial {Q : LevelTree} (R : OutputsR32 Q) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) (z : UnitDisk) :
    unfoldedInnerCapTrack R a b r hr (0,z) = (R.compression a.1 a.2).cap z :=
  capRimExtension_initial _ _ _ z

theorem unfoldedInnerCapTrack_agrees_collar {Q : LevelTree} (R : OutputsR32 Q) (a : PortIndex Q 1)
    (b : Bool) (r : ℝ) (hr : 0 < r ∧ r < 1) (m : unitInterval) (u : S1) :
    unfoldedInnerCapTrack R a b r hr (m,rim u) =
      unfoldedCircleCollarPush R a b r hr (m,(u,unfoldedJoinParameter)) :=
  capRimExtension_rim _ _ _ m u

end Poincare4D.A9X
