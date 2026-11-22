import A9XStatementsR32

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X

section CompactifiedTrack
variable {X : Type*} [TopologicalSpace X] {r : ℝ}

private def trackPieces (r : ℝ) : Bool → Set (unitInterval × ℂ)
  | false => Prod.snd ⁻¹' closedBall 0 r
  | true => Prod.snd ⁻¹' coreExterior r

private def trackPieceMap (hr : 0 < r) (D : C(closedBall (0 : ℂ) r,X))
    (K : C(unitInterval × (sphere (0 : ℂ) r × unitInterval),X)) :
    ∀ b, C(trackPieces r b,X)
  | false => D.comp ⟨fun p => ⟨p.val.2,p.property⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  | true => K.comp ⟨fun p => (p.val.1,coreExteriorCoordinates hr ⟨p.val.2,p.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk ((coreExteriorCoordinates hr).continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))⟩

private theorem trackPieces_closed (r : ℝ) (b : Bool) : IsClosed (trackPieces r b) := by
  cases b
  · exact isClosed_closedBall.preimage continuous_snd
  · exact (isClosed_le continuous_const continuous_norm).preimage continuous_snd

private theorem trackPieces_cover (r : ℝ) : ⋃ b, trackPieces r b = univ := by
  apply eq_univ_of_forall
  intro z
  rcases le_total ‖z.2‖ r with h | h
  · exact mem_iUnion.mpr ⟨false,mem_closedBall_zero_iff.mpr h⟩
  · exact mem_iUnion.mpr ⟨true,h⟩

private theorem trackPieces_agree (hr : 0 < r) (D : C(closedBall (0 : ℂ) r,X))
    (K : C(unitInterval × (sphere (0 : ℂ) r × unitInterval),X))
    (hj : ∀ (t : unitInterval) (z : sphere (0 : ℂ) r), D ⟨z.val,z.property.le⟩ = K (t,(z,1))) :
    ∀ i j (q : unitInterval × ℂ) (hi : q ∈ trackPieces r i) (hj' : q ∈ trackPieces r j),
      trackPieceMap hr D K i ⟨q,hi⟩ = trackPieceMap hr D K j ⟨q,hj'⟩ := by
  have he (q : unitInterval × ℂ) (hi : q.2 ∈ closedBall 0 r) (ho : q.2 ∈ coreExterior r) :
      D ⟨q.2,hi⟩ = K (q.1,coreExteriorCoordinates hr ⟨q.2,ho⟩) := by
    let w : sphere (0 : ℂ) r := ⟨q.2,mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp hi) ho)⟩
    rw [show coreExteriorCoordinates hr ⟨q.2,ho⟩ = (w,1) from coreExteriorCoordinates_boundary hr w]
    exact hj q.1 w
  intro i j q hi hj'
  cases i <;> cases j
  · rfl
  · exact he q hi hj'
  · exact (he q hj' hi).symm
  · rfl

variable (hr : 0 < r) (D : C(closedBall (0 : ℂ) r,X))
variable (K : C(unitInterval × (sphere (0 : ℂ) r × unitInterval),X))
variable (hj : ∀ (t : unitInterval) (z : sphere (0 : ℂ) r), D ⟨z.val,z.property.le⟩ = K (t,(z,1)))

def coreTrackStage : C(unitInterval × ℂ,X) :=
  ContinuousMap.liftClosedCover (trackPieces r) (trackPieceMap hr D K)
    (trackPieces_agree hr D K hj) (trackPieces_cover r) (trackPieces_closed r)
    (locallyFinite_of_finite _)

theorem coreTrackStage_disk (t : unitInterval) (z : closedBall (0 : ℂ) r) :
    coreTrackStage hr D K hj (t,z.val) = D z :=
  ContinuousMap.liftClosedCover_coe (S := trackPieces r) (φ := trackPieceMap hr D K)
    (hφ := trackPieces_agree hr D K hj) (hcov := trackPieces_cover r)
    (hclosed := trackPieces_closed r) (hfinite := locallyFinite_of_finite _) (i := false)
    ⟨(t,z.val),z.property⟩

theorem coreTrackStage_cylinder (t : unitInterval) (z : coreExterior r) :
    coreTrackStage hr D K hj (t,z.val) = K (t,coreExteriorCoordinates hr z) :=
  ContinuousMap.liftClosedCover_coe (S := trackPieces r) (φ := trackPieceMap hr D K)
    (hφ := trackPieces_agree hr D K hj) (hcov := trackPieces_cover r)
    (hclosed := trackPieces_closed r) (hfinite := locallyFinite_of_finite _) (i := true)
    ⟨(t,z.val),z.property⟩

variable {A : Set X} (hD : ∀ z, D z ∉ A)
variable (hK : ∀ (t : unitInterval) (q : sphere (0 : ℂ) r × unitInterval),
  0 < q.2.val → K (t,q) ∉ A)

include hD hK in
private theorem coreTrack_avoids (q : unitInterval × ℂ) : coreTrackStage hr D K hj q ∉ A := by
  rcases le_total ‖q.2‖ r with h | h
  · rw [coreTrackStage_disk hr D K hj q.1 ⟨q.2,mem_closedBall_zero_iff.mpr h⟩]
    exact hD _
  · rw [coreTrackStage_cylinder hr D K hj q.1 ⟨q.2,h⟩]
    exact hK _ _ (coreExteriorCoordinates_pos hr ⟨q.2,h⟩)

def coreTrack : C(unitInterval × ℂ,↥Aᶜ) :=
  ⟨fun q => ⟨coreTrackStage hr D K hj q,coreTrack_avoids hr D K hj hD hK q⟩,
    (coreTrackStage hr D K hj).continuous.subtype_mk _⟩

/-- A cylinder motion on the compactification is proper jointly in time,
provided its zero end stays on the deleted set and its positive end avoids it. -/
theorem coreTrack_proper [T2Space X] [CompactlyCoherentSpace ↥Aᶜ]
    (h₀ : ∀ (t : unitInterval) (z : sphere (0 : ℂ) r), K (t,(z,0)) ∈ A) :
    IsProperMap (coreTrack hr D K hj hD hK) := by
  let F := coreTrack hr D K hj hD hK
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨F.continuous,?_⟩
  intro L hL
  let M := Subtype.val '' L
  have hM : IsClosed (K ⁻¹' M) := (hL.image continuous_subtype_val).isClosed.preimage K.continuous
  have hMpos (p : unitInterval × (sphere (0 : ℂ) r × unitInterval))
      (hp : p ∈ K ⁻¹' M) : 0 < p.2.2.val := by
    rcases eq_or_lt_of_le p.2.2.property.1 with h | h
    · obtain ⟨x,hx,he⟩ := hp
      have hz : (p.1,(p.2.1,(0 : unitInterval))) = p :=
        Prod.ext rfl (Prod.ext rfl (Subtype.ext h))
      exact (x.property (he.symm ▸ (hz ▸ h₀ p.1 p.2.1))).elim
    · exact h
  have hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K ⁻¹' M, ε ≤ p.2.2.val := by
    by_cases hne : (K ⁻¹' M).Nonempty
    · obtain ⟨p,hp,hm⟩ := hM.isCompact.exists_isMinOn hne
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousOn
      exact ⟨p.2.2.val,hMpos p hp,hm⟩
    · exact ⟨1,zero_lt_one,fun p hp => (hne ⟨p,hp⟩).elim⟩
  obtain ⟨ε,hε,hεM⟩ := hsep
  apply (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (max r (r / ε)))).of_isClosed_subset
    (hL.isClosed.preimage F.continuous)
  intro z hz
  refine ⟨mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩
  by_cases h : ‖z.2‖ ≤ r
  · exact h.trans (le_max_left _ _)
  · let q : coreExterior r := ⟨z.2,(lt_of_not_ge h).le⟩
    have hk : (z.1,coreExteriorCoordinates hr q) ∈ K ⁻¹' M :=
      ⟨F z,hz,coreTrackStage_cylinder hr D K hj z.1 q⟩
    have he := hεM _ hk
    change ε ≤ r / ‖z.2‖ at he
    have hh := (le_div_iff₀ (hr.trans_le q.property)).mp he
    exact ((le_div_iff₀ hε).mpr (by rwa [mul_comm])).trans (le_max_right _ _)

end CompactifiedTrack

end Poincare4D.A9X
