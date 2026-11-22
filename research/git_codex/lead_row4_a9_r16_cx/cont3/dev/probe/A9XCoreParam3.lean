import A9XTorusImmersion3

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X

def coreExterior (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖}

def coreExteriorCoordinates {r : ℝ} (hr : 0 < r) :
    C(coreExterior r,sphere (0 : ℂ) r × unitInterval) := by
  have h (z : coreExterior r) : 0 < ‖z.val‖ := hr.trans_le z.property
  have hnorm : Continuous (fun z : coreExterior r => r / ‖z.val‖) :=
    continuous_const.div continuous_subtype_val.norm (fun z => (h z).ne')
  refine ⟨fun z => (⟨(r / ‖z.val‖) • z.val,?_⟩,⟨r / ‖z.val‖,?_⟩),?_⟩
  · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
      div_mul_cancel₀ _ (h z).ne']
  · exact ⟨div_nonneg hr.le (norm_nonneg _),(div_le_one (h z)).mpr z.property⟩
  · exact ((hnorm.smul continuous_subtype_val).subtype_mk _).prodMk (hnorm.subtype_mk _)

theorem coreExteriorCoordinates_pos {r : ℝ} (hr : 0 < r) (z : coreExterior r) :
    0 < (coreExteriorCoordinates hr z).2.val :=
  div_pos hr (hr.trans_le z.property)

theorem coreExteriorCoordinates_boundary {r : ℝ} (hr : 0 < r)
    (z : sphere (0 : ℂ) r) :
    coreExteriorCoordinates hr ⟨z.val,(mem_sphere_zero_iff_norm.mp z.property).ge⟩ = (z,1) := by
  have h := mem_sphere_zero_iff_norm.mp z.property
  have ht : r / ‖z.val‖ = 1 := by rw [h,div_self hr.ne']
  apply Prod.ext <;> apply Subtype.ext
  · change (r / ‖z.val‖) • z.val = z.val
    rw [ht,one_smul]
  · exact ht

theorem coreExteriorCoordinates_surj {r : ℝ} (hr : 0 < r)
    (p : sphere (0 : ℂ) r × unitInterval) (hp : 0 < p.2.val) :
    ∃ z, coreExteriorCoordinates hr z = p := by
  let x : ℂ := p.2.val⁻¹ • p.1.val
  have hx : ‖x‖ = r / p.2.val := by
    change ‖p.2.val⁻¹ • p.1.val‖ = _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      mem_sphere_zero_iff_norm.mp p.1.property,div_eq_mul_inv,mul_comm]
  have hes : x ∈ coreExterior r := by
    change r ≤ ‖x‖
    rw [hx,le_div_iff₀ hp]
    exact mul_le_of_le_one_right hr.le p.2.property.2
  have ht : r / ‖x‖ = p.2.val := by
    rw [hx,div_div_eq_mul_div,mul_div_cancel_left₀ _ hr.ne']
  refine ⟨⟨x,hes⟩,?_⟩
  apply Prod.ext <;> apply Subtype.ext
  · change (r / ‖x‖) • (p.2.val⁻¹ • p.1.val) = p.1.val
    rw [ht,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  · exact ht

section Paste
variable {X : Type*} [TopologicalSpace X] {r : ℝ}

private def corePieces (r : ℝ) : Bool → Set ℂ
  | false => closedBall 0 r
  | true => coreExterior r

private def corePieceMap (hr : 0 < r) (D : C(closedBall (0 : ℂ) r,X))
    (C : C(sphere (0 : ℂ) r × unitInterval,X)) : ∀ b, C(corePieces r b,X)
  | false => D
  | true => C.comp (coreExteriorCoordinates hr)

private theorem corePieces_closed (r : ℝ) (b : Bool) : IsClosed (corePieces r b) := by
  cases b
  · exact isClosed_closedBall
  · exact isClosed_le continuous_const continuous_norm

private theorem corePieces_cover (r : ℝ) : ⋃ b, corePieces r b = univ := by
  apply eq_univ_of_forall
  intro z
  rcases le_total ‖z‖ r with h | h
  · exact mem_iUnion.mpr ⟨false,mem_closedBall_zero_iff.mpr h⟩
  · exact mem_iUnion.mpr ⟨true,h⟩

private theorem corePieces_agree (hr : 0 < r) (D : C(closedBall (0 : ℂ) r,X))
    (C : C(sphere (0 : ℂ) r × unitInterval,X))
    (h : ∀ z : sphere (0 : ℂ) r, D ⟨z.val,z.property.le⟩ = C (z,1)) :
    ∀ i j (z : ℂ) (hi : z ∈ corePieces r i) (hj : z ∈ corePieces r j),
      corePieceMap hr D C i ⟨z,hi⟩ = corePieceMap hr D C j ⟨z,hj⟩ := by
  have he (z : ℂ) (hi : z ∈ closedBall 0 r) (hj : z ∈ coreExterior r) :
      D ⟨z,hi⟩ = C (coreExteriorCoordinates hr ⟨z,hj⟩) := by
    let w : sphere (0 : ℂ) r := ⟨z,mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp hi) hj)⟩
    rw [show coreExteriorCoordinates hr ⟨z,hj⟩ = (w,1) from coreExteriorCoordinates_boundary hr w]
    exact h w
  intro i j z hi hj
  cases i <;> cases j
  · rfl
  · exact he z hi hj
  · exact (he z hj hi).symm
  · rfl

/-- Paste the actual compact core disk to the cylinder, whose end at time
zero is approached when the parameter escapes to infinity. -/
def corePlaneMapStage (hr : 0 < r) (D : C(closedBall (0 : ℂ) r,X))
    (C : C(sphere (0 : ℂ) r × unitInterval,X))
    (h : ∀ z : sphere (0 : ℂ) r, D ⟨z.val,z.property.le⟩ = C (z,1)) : C(ℂ,X) :=
  ContinuousMap.liftClosedCover (corePieces r) (corePieceMap hr D C)
    (corePieces_agree hr D C h) (corePieces_cover r) (corePieces_closed r)
    (locallyFinite_of_finite _)

theorem corePlaneMapStage_disk (hr : 0 < r) (D : C(closedBall (0 : ℂ) r,X))
    (C : C(sphere (0 : ℂ) r × unitInterval,X))
    (h : ∀ z : sphere (0 : ℂ) r, D ⟨z.val,z.property.le⟩ = C (z,1))
    (z : closedBall (0 : ℂ) r) : corePlaneMapStage hr D C h z.val = D z :=
  ContinuousMap.liftClosedCover_coe (S := corePieces r) (φ := corePieceMap hr D C)
    (hφ := corePieces_agree hr D C h) (hcov := corePieces_cover r)
    (hclosed := corePieces_closed r) (hfinite := locallyFinite_of_finite _) (i := false) z

theorem corePlaneMapStage_cylinder (hr : 0 < r) (D : C(closedBall (0 : ℂ) r,X))
    (C : C(sphere (0 : ℂ) r × unitInterval,X))
    (h : ∀ z : sphere (0 : ℂ) r, D ⟨z.val,z.property.le⟩ = C (z,1))
    (z : coreExterior r) :
    corePlaneMapStage hr D C h z.val = C (coreExteriorCoordinates hr z) :=
  ContinuousMap.liftClosedCover_coe (S := corePieces r) (φ := corePieceMap hr D C)
    (hφ := corePieces_agree hr D C h) (hcov := corePieces_cover r)
    (hclosed := corePieces_closed r) (hfinite := locallyFinite_of_finite _) (i := true) z

variable (hr : 0 < r) (D : C(closedBall (0 : ℂ) r,X))
variable (C : C(sphere (0 : ℂ) r × unitInterval,X))
variable (hb : ∀ z : sphere (0 : ℂ) r, D ⟨z.val,z.property.le⟩ = C (z,1))
variable {A : Set X} (hD : ∀ z, D z ∉ A)
variable (hC : ∀ p : sphere (0 : ℂ) r × unitInterval, 0 < p.2.val → C p ∉ A)

include hD hC in
private theorem corePlaneMap_avoids (z : ℂ) : corePlaneMapStage hr D C hb z ∉ A := by
  rcases le_total ‖z‖ r with h | h
  · rw [corePlaneMapStage_disk hr D C hb ⟨z,mem_closedBall_zero_iff.mpr h⟩]
    exact hD _
  · rw [corePlaneMapStage_cylinder hr D C hb ⟨z,h⟩]
    exact hC _ (coreExteriorCoordinates_pos hr ⟨z,h⟩)

def corePlaneMap : C(ℂ,↥Aᶜ) :=
  ⟨fun z => ⟨corePlaneMapStage hr D C hb z, corePlaneMap_avoids hr D C hb hD hC z⟩,
    (corePlaneMapStage hr D C hb).continuous.subtype_mk _⟩

theorem corePlaneMap_range (h₀ : ∀ z : sphere (0 : ℂ) r, C (z,0) ∈ A) :
    Subtype.val '' range (corePlaneMap hr D C hb hD hC) = (range D ∪ range C) \ A := by
  ext x
  constructor
  · rintro ⟨y,⟨z,rfl⟩,rfl⟩
    refine ⟨?_,(corePlaneMap hr D C hb hD hC z).property⟩
    rcases le_total ‖z‖ r with h | h
    · exact Or.inl ⟨_,(corePlaneMapStage_disk hr D C hb ⟨z,mem_closedBall_zero_iff.mpr h⟩).symm⟩
    · exact Or.inr ⟨_,(corePlaneMapStage_cylinder hr D C hb ⟨z,h⟩).symm⟩
  · rintro ⟨(⟨z,rfl⟩ | ⟨p,rfl⟩),hx⟩
    · exact ⟨_,mem_range_self z.val,corePlaneMapStage_disk hr D C hb z⟩
    · have hp : 0 < p.2.val := by
        rcases eq_or_lt_of_le p.2.property.1 with h | h
        · have hz : (p.1,(0 : unitInterval)) = p := Prod.ext rfl (Subtype.ext h)
          exact (hx (hz ▸ h₀ p.1)).elim
        · exact h
      obtain ⟨z,hz⟩ := coreExteriorCoordinates_surj hr p hp
      exact ⟨_,mem_range_self z.val,(corePlaneMapStage_cylinder hr D C hb z).trans (congrArg C hz)⟩

theorem corePlaneMap_proper [T2Space X] [CompactlyCoherentSpace ↥Aᶜ] (h₀ : ∀ z : sphere (0 : ℂ) r, C (z,0) ∈ A) :
    IsProperMap (corePlaneMap hr D C hb hD hC) := by
  let F := corePlaneMap hr D C hb hD hC
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨F.continuous,?_⟩
  intro K hK
  let L := Subtype.val '' K
  have hL : IsClosed (C ⁻¹' L) := (hK.image continuous_subtype_val).isClosed.preimage C.continuous
  have hLc : IsCompact (C ⁻¹' L) := hL.isCompact
  have hLpos (p : sphere (0 : ℂ) r × unitInterval) (hp : p ∈ C ⁻¹' L) : 0 < p.2.val := by
    rcases eq_or_lt_of_le p.2.property.1 with h | h
    · obtain ⟨x,hx,he⟩ := hp
      have hz : (p.1,(0 : unitInterval)) = p := Prod.ext rfl (Subtype.ext h)
      exact (x.property (he.symm ▸ (hz ▸ h₀ p.1))).elim
    · exact h
  have hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ C ⁻¹' L, ε ≤ (p.2 : ℝ) := by
    by_cases hne : (C ⁻¹' L).Nonempty
    · obtain ⟨p,hp,hm⟩ := hLc.exists_isMinOn hne
        (continuous_subtype_val.comp continuous_snd).continuousOn
      exact ⟨p.2.val,hLpos p hp,hm⟩
    · exact ⟨1,zero_lt_one,fun p hp => (hne ⟨p,hp⟩).elim⟩
  obtain ⟨ε,hε,hεL⟩ := hsep
  apply (isCompact_closedBall (0 : ℂ) (max r (r / ε))).of_isClosed_subset
    (hK.isClosed.preimage F.continuous)
  intro z hz
  apply mem_closedBall_zero_iff.mpr
  by_cases h : ‖z‖ ≤ r
  · exact h.trans (le_max_left _ _)
  · let q : coreExterior r := ⟨z,(lt_of_not_ge h).le⟩
    have hCmem : coreExteriorCoordinates hr q ∈ C ⁻¹' L :=
      ⟨F z,hz,corePlaneMapStage_cylinder hr D C hb q⟩
    have he := hεL _ hCmem
    change ε ≤ r / ‖z‖ at he
    have hn := hr.trans_le q.property
    exact ((le_div_iff₀ hε).mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ hn).mp he)).trans (le_max_right _ _)

end Paste

end Poincare4D.A9X
