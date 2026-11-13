import Pair4Quotients
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.TriadContractR4.OnePair4
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3

def left23 (v : V5) : V2 := WithLp.toLp 2 ![v 0,v 1]
def right23 (v : V5) : V3 := WithLp.toLp 2 ![v 2,v 3,v 4]

theorem left23_join (u : V2) (v : V3) : left23 (join23 u v) = u := by
  ext i; fin_cases i <;> rfl

theorem right23_join (u : V2) (v : V3) : right23 (join23 u v) = v := by
  ext i; fin_cases i <;> rfl

theorem join_left_right (v : V5) : join23 (left23 v) (right23 v) = v := by
  ext i; fin_cases i <;> rfl

theorem split_norm_sq (v : V5) : ‖left23 v‖^2 + ‖right23 v‖^2 = ‖v‖^2 := by
  rw [← join23_norm_sq,join_left_right]

theorem left23_continuous : Continuous left23 := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
  apply continuous_pi_iff.mpr
  intro i; fin_cases i <;> dsimp [left23] <;> fun_prop

theorem right23_continuous : Continuous right23 := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
  apply continuous_pi_iff.mpr
  intro i; fin_cases i <;> dsimp [right23] <;> fun_prop

theorem sphere_split (p : Sphere4) : ‖left23 p.val‖^2 + ‖right23 p.val‖^2 = 1 := by
  have h : ‖p.val‖ = 1 := by simpa only [Sphere4,Metric.mem_sphere,dist_zero_right] using p.property
  rw [split_norm_sq,h]; norm_num

def innerTwoFoot : Set (Fin 1 × Foot 2) := {q | ‖q.2.val.2.val‖ < 1}

theorem alphaTwo_right (q : Fin 1 × Foot 2) :
    right23 (alphaTwo q).1.val = (1/2 : ℝ) • q.2.val.2.val :=
  right23_join _ _

theorem alphaTwo_footprint (z : A) : z ∈ alphaTwo '' innerTwoFoot ↔
    z.2 = 1 ∧ ‖right23 z.1.val‖ < (1/2 : ℝ) := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨rfl,?_⟩
    rw [alphaTwo_right,norm_smul]
    norm_num
    change ‖q.2.val.2.val‖ < 1 at hq
    linarith
  · rintro ⟨ht,hy⟩
    let v : Disk 3 := ⟨(2 : ℝ) • right23 z.1.val,by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul]
      norm_num
      linarith⟩
    have hx : 0 < ‖left23 z.1.val‖ := by
      have hs := sphere_split z.1
      have hn := norm_nonneg (right23 z.1.val)
      have hn' := norm_nonneg (left23 z.1.val)
      nlinarith
    let u : Disk 2 := ⟨‖left23 z.1.val‖⁻¹ • left23 z.1.val,by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_inv,abs_of_pos hx,inv_mul_cancel₀ (ne_of_gt hx)]⟩
    have hu : ‖u.val‖ = 1 := by
      dsimp [u]
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hx,inv_mul_cancel₀ (ne_of_gt hx)]
    let q : Fin 1 × Foot 2 := (0,⟨(u,v),hu⟩)
    refine ⟨q,?_,?_⟩
    · change ‖(2 : ℝ) • right23 z.1.val‖ < 1
      rw [norm_smul]; norm_num; linarith
    · have hv : ‖v.val‖^2 = 4 * ‖right23 z.1.val‖^2 := by
        dsimp [v]; rw [norm_smul]; norm_num; ring
      have hscale : scale2 v = ‖left23 z.1.val‖ := by
        have hs := scale2_sq v
        have hp := scale2_pos v
        have hz := sphere_split z.1
        rw [hv] at hs
        nlinarith
      apply Prod.ext
      · apply Subtype.ext
        change join23 (scale2 v • u.val) ((1/2 : ℝ) • v.val) = z.1.val
        rw [hscale]
        have he : ‖left23 z.1.val‖ • u.val = left23 z.1.val := by
          dsimp [u]
          rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hx),one_smul]
        rw [he]
        have he' : (1/2 : ℝ) • v.val = right23 z.1.val := by
          dsimp [v]; rw [smul_smul]; norm_num
        rw [he',join_left_right]
      · exact ht.symm

/-- The old upper face outside the interior of the attaching tube. -/
def retainedTwo : Set A := initialFaces.upper \ (alphaTwo '' innerTwoFoot)

theorem retainedTwo_eq : retainedTwo = {z : A | z.2 = 1 ∧ (1/2 : ℝ) ≤ ‖right23 z.1.val‖} := by
  ext z
  simp only [retainedTwo,Set.mem_diff,initialFaces,Set.mem_setOf_eq,alphaTwo_footprint]
  constructor
  · rintro ⟨ht,hn⟩; exact ⟨ht,le_of_not_gt (fun h => hn ⟨ht,h⟩)⟩
  · rintro ⟨ht,hn⟩; exact ⟨ht,fun h => (not_lt_of_ge hn) h.2⟩

theorem retainedTwo_closed : IsClosed retainedTwo := by
  rw [retainedTwo_eq]
  exact (isClosed_eq continuous_snd continuous_const).inter
    (isClosed_le continuous_const (continuous_norm.comp
      (right23_continuous.comp (continuous_subtype_val.comp continuous_fst))))

def middleLower : Set B := oldTwo '' initialFaces.lower
def middleUpper : Set B := oldTwo '' retainedTwo ∪ cellTwo '' {q | q.2 ∈ FreeFace 2}

theorem middleLower_closed : IsClosed middleLower := oldTwo_embedding.isClosedMap _ initialFaces.lower_closed

theorem middleUpper_closed : IsClosed middleUpper := by
  apply IsClosed.union (oldTwo_embedding.isClosedMap _ retainedTwo_closed)
  apply cellTwo_embedding.isClosedMap
  exact isClosed_eq (continuous_norm.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))) continuous_const

theorem middle_disjoint : Disjoint middleLower middleUpper := by
  rw [Set.disjoint_left]
  rintro x ⟨l,hl,rfl⟩ (⟨u,hu,he⟩ | ⟨q,hq,he⟩)
  · have h : u = l := oldTwo_injective he
    have htop : l.2 = 1 := by
      rw [← h]
      exact hu.1
    exact zero_ne_one (hl.symm.trans htop)
  · obtain ⟨s,hs,ha⟩ := (adjunction_cell_eq_lower_iff footTwoInclusion alphaTwo
      alphaTwo_injective q l).mp he
    have htop : l.2 = 1 := by rw [← ha]; rfl
    exact zero_ne_one (hl.symm.trans htop)

def middleFaces : Faces B :=
  ⟨middleLower,middleUpper,middleLower_closed,middleUpper_closed,middle_disjoint⟩

/-- The actual one-2-handle adjunction, with its full outgoing free face. -/
def twoLayer : Layer initialFaces middleFaces 2 1 where
  inclusion := oldTwo
  inclusion_embedding := oldTwo_embedding
  attach := alphaTwo
  attach_embedding := alphaTwo_embedding
  attach_upper := alphaTwo_upper
  cells := cellTwo
  cells_embedding := cellTwo_embedding
  quotient := Homeomorph.refl B
  old_eq := fun _ => rfl
  cell_eq := fun _ => rfl
  seam := two_seam
  lower_eq := rfl
  upper_eq := rfl

end Poincare4D.TriadContractR4.OnePair4
