import Submission.P4D.Port436
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The same physical four-dimensional rectangular handle for every index.
The first k coordinates are real attaching coordinates, not parameters. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyUniformHandle
open Set Topology Function Metric
open scoped ContinuousMap

abbrev E4 := Fin 4 → ℝ
abbrev Index := Fin 5

def side (k : Index) (i : Fin 4) : Prop := i.val < k.val
instance (k : Index) (i : Fin 4) : Decidable (side k i) := inferInstanceAs (Decidable (i.val < k.val))
def radius (k : Index) (i : Fin 4) : ℝ := if side k i then 1 else 4

theorem radius_pos (k : Index) (i : Fin 4) : 0 < radius k i := by
  simp only [radius]
  split_ifs <;> norm_num

theorem radius_le_four (k : Index) (i : Fin 4) : radius k i ≤ 4 := by
  simp only [radius]
  split_ifs <;> norm_num

def sourceSet (k : Index) : Set E4 := {v | ∀i,|v i| ≤ radius k i}
def targetSet (k : Index) : Set E4 := {v | ∀i,side k i → |v i| ≤ 1}
abbrev Source (k : Index) := sourceSet k
abbrev Target (k : Index) := targetSet k

def attaching (k : Index) (v : E4) : Prop := ∃i,side k i ∧ |v i| = 1
def sourceBoundary (k : Index) : Set (Source k) := {v | ∃i,|v.val i| = radius k i}
def core (k : Index) : Set (Source k) := {v | ∀i,¬side k i → |v.val i| ≤ 1}

def inclusion (k : Index) : C(Source k,Target k) :=
  ⟨fun v => ⟨v.val,fun i hi => by simpa only [radius,ite_eq_left hi] using v.property i⟩,
    continuous_subtype_val.subtype_mk _⟩

def normalize (k : Index) : E4 ≃ₜ E4 where
  toFun v i := v i / radius k i
  invFun w i := radius k i * w i
  left_inv v := by
    funext i
    exact mul_div_cancel₀ (v i) (ne_of_gt (radius_pos k i))
  right_inv w := by
    funext i
    exact mul_div_cancel_left₀ (w i) (ne_of_gt (radius_pos k i))
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (continuous_apply i).div_const _
  continuous_invFun := by
    apply continuous_pi
    intro i
    exact continuous_const.mul (continuous_apply i)

theorem sourceSet_normalize (k : Index) (v : E4) :
    v ∈ sourceSet k ↔ normalize k v ∈ closedBall (0 : E4) 1 := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  change (∀i,|v i| ≤ radius k i) ↔ ∀i,‖v i / radius k i‖ ≤ 1
  simp only [Real.norm_eq_abs,abs_div,abs_of_pos (radius_pos k _)]
  exact forall_congr' fun i => (div_le_one (radius_pos k i)).symm

/-- This is the explicit diagonal normalization of the same physical handle. -/
def sourceDiskHomeomorph (k : Index) : Source k ≃ₜ closedBall (0 : E4) 1 :=
  (normalize k).subtype (sourceSet_normalize k)

theorem isCompact_sourceSet (k : Index) : IsCompact (sourceSet k) := by
  have he : sourceSet k = normalize k ⁻¹' closedBall (0 : E4) 1 :=
    Set.ext (sourceSet_normalize k)
  rw [he]
  exact (normalize k).isCompact_preimage.mpr (isCompact_closedBall _ _)
instance (k : Index) : CompactSpace (Source k) :=
  isCompact_iff_compactSpace.mp (isCompact_sourceSet k)

def zero (k : Index) : Source k := ⟨0,fun i => by simpa using (radius_pos k i).le⟩
instance (k : Index) : Nonempty (Source k) := ⟨zero k⟩

theorem normalize_source_boundary (k : Index) (v : Source k) :
    ‖(sourceDiskHomeomorph k v).val‖ = 1 ↔ v ∈ sourceBoundary k := by
  have hle : ‖(sourceDiskHomeomorph k v).val‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (sourceDiskHomeomorph k v).property
  constructor
  · intro he
    by_contra hb
    have hlt : ‖(sourceDiskHomeomorph k v).val‖ < 1 :=
      (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr fun i => by
        change ‖v.val i / radius k i‖ < 1
        rw [Real.norm_eq_abs,abs_div,abs_of_pos (radius_pos k i),div_lt_one (radius_pos k i)]
        exact lt_of_le_of_ne (v.property i) (fun hi => hb ⟨i,hi⟩)
    linarith
  · rintro ⟨i,hi⟩
    have hn := norm_le_pi_norm (sourceDiskHomeomorph k v).val i
    have he : ‖(sourceDiskHomeomorph k v).val i‖ = 1 := by
      change ‖v.val i / radius k i‖ = 1
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (radius_pos k i),hi]
      exact div_self (ne_of_gt (radius_pos k i))
    rw [he] at hn
    exact le_antisymm hle hn

theorem source_norm_le_four (k : Index) (v : Source k) : ‖v.val‖ ≤ 4 :=
  (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).mpr
    (fun i => (v.property i).trans (radius_le_four k i))

/-- Original embeddings of the same physical rectangular handle. -/
abbrev Emb (k : Index) := {e : C(Source k,Target k) // Injective e ∧
  (∀v,attaching k (e v).val ↔ attaching k v.val) ∧
  (∀v,attaching k v.val → e v = inclusion k v)}

def inclusionEmbedding (k : Index) : Emb k :=
  ⟨inclusion k,by
    refine ⟨?_,fun _ => Iff.rfl,fun _ _ => rfl⟩
    intro x y he
    exact Subtype.ext (congrArg (fun z : Target k => z.val) he)⟩

theorem isClosedEmbedding_embedding (k : Index) (e : Emb k) : IsClosedEmbedding e.val :=
  e.val.continuous.isClosedEmbedding e.property.1

/-- Literal coordinate projections, keeping the attaching and free real
coordinates of the SAME four-space. -/
def sideProjection (k : Index) : E4 →L[ℝ] E4 :=
  ContinuousLinearMap.pi fun i => if side k i then ContinuousLinearMap.proj i else 0

def freeProjection (k : Index) : E4 →L[ℝ] E4 :=
  ContinuousLinearMap.pi fun i => if side k i then 0 else ContinuousLinearMap.proj i

def sideSize (k : Index) (v : E4) : ℝ := ‖sideProjection k v‖
def freeSize (k : Index) (v : E4) : ℝ := ‖freeProjection k v‖

theorem continuous_sideSize (k : Index) : Continuous (sideSize k) := (sideProjection k).continuous.norm
theorem continuous_freeSize (k : Index) : Continuous (freeSize k) := (freeProjection k).continuous.norm

theorem mem_targetSet_iff_sideSize (k : Index) (v : E4) :
    v ∈ targetSet k ↔ sideSize k v ≤ 1 := by
  rw [sideSize,pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · intro hv i
    by_cases hi : side k i
    · simpa [sideProjection,hi] using hv i hi
    · simp [sideProjection,hi]
  · intro hv i hi
    simpa [sideProjection,hi] using hv i

theorem mem_sourceSet_iff_sizes (k : Index) (v : E4) :
    v ∈ sourceSet k ↔ sideSize k v ≤ 1 ∧ freeSize k v ≤ 4 := by
  rw [← mem_targetSet_iff_sideSize,freeSize,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  constructor
  · intro hv
    constructor
    · intro i hi
      simpa only [radius,ite_eq_left hi] using hv i
    · intro i
      by_cases hi : side k i
      · simp [freeProjection,hi]
      · simpa [freeProjection,radius,hi] using hv i
  · rintro ⟨hs,hf⟩ i
    by_cases hi : side k i
    · simpa only [radius,ite_eq_left hi] using hs i hi
    · have h := hf i
      simpa [freeProjection,radius,hi] using h

theorem mem_core_iff_freeSize (k : Index) (v : Source k) :
    v ∈ core k ↔ freeSize k v.val ≤ 1 := by
  rw [freeSize,pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · intro hv i
    by_cases hi : side k i
    · simp [freeProjection,hi]
    · simpa [freeProjection,hi] using hv i hi
  · intro hv i hi
    simpa [freeProjection,hi] using hv i

theorem convex_sideInterior (k : Index) :
    Convex ℝ {v : E4 | sideSize k v < 1 ∧ freeSize k v ≤ 4} := by
  have hs := (convex_ball (0 : E4) 1).linear_preimage (sideProjection k).toLinearMap
  have hf := (convex_closedBall (0 : E4) 4).linear_preimage (freeProjection k).toLinearMap
  convert hs.inter hf using 1
  ext v
  simp [sideSize,freeSize,Metric.mem_ball,Metric.mem_closedBall,dist_zero_right]

theorem norm_sideProjection_le (k : Index) (v : E4) : ‖sideProjection k v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  by_cases hi : side k i
  · simpa [sideProjection,hi] using norm_le_pi_norm v i
  · simp [sideProjection,hi]

theorem norm_freeProjection_le (k : Index) (v : E4) : ‖freeProjection k v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  by_cases hi : side k i
  · simp [freeProjection,hi]
  · simpa [freeProjection,hi] using norm_le_pi_norm v i

theorem attaching_iff_sideSize (k : Index) (v : E4) (hv : v ∈ targetSet k) :
    attaching k v ↔ sideSize k v = 1 := by
  have hle := (mem_targetSet_iff_sideSize k v).mp hv
  constructor
  · rintro ⟨i,hi,he⟩
    have hn := norm_le_pi_norm (sideProjection k v) i
    have hc : ‖sideProjection k v i‖ = 1 := by simpa [sideProjection,hi] using he
    rw [hc] at hn
    exact le_antisymm hle hn
  · intro he
    by_contra ha
    have hlt : sideSize k v < 1 := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr fun i => by
      by_cases hi : side k i
      · have hh : |v i| < 1 := lt_of_le_of_ne (hv i hi) (fun h => ha ⟨i,hi,h⟩)
        simpa [sideProjection,hi] using hh
      · simp [sideProjection,hi]
    linarith

theorem sourceBoundary_iff_sizes (k : Index) (v : Source k) :
    v ∈ sourceBoundary k ↔ sideSize k v.val = 1 ∨ freeSize k v.val = 4 := by
  have hs := (mem_sourceSet_iff_sizes k v.val).mp v.property
  constructor
  · rintro ⟨i,hi⟩
    by_cases hside : side k i
    · have hh : |v.val i| = 1 := by simpa only [radius,ite_eq_left hside] using hi
      have hv : v.val ∈ targetSet k := (mem_targetSet_iff_sideSize k v.val).mpr hs.1
      exact Or.inl ((attaching_iff_sideSize k v.val hv).mp ⟨i,hside,hh⟩)
    · have hh : |v.val i| = 4 := by simpa only [radius,ite_eq_right hside] using hi
      have hn := norm_le_pi_norm (freeProjection k v.val) i
      have hc : ‖freeProjection k v.val i‖ = 4 := by simpa [freeProjection,hside] using hh
      rw [hc] at hn
      exact Or.inr (le_antisymm hs.2 hn)
  · rintro (ha | hf)
    · obtain ⟨i,hi,he⟩ := (attaching_iff_sideSize k v.val
        ((mem_targetSet_iff_sideSize k v.val).mpr hs.1)).mpr ha
      exact ⟨i,by simpa only [radius,ite_eq_left hi] using he⟩
    · by_contra hb
      have hlt : freeSize k v.val < 4 := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 4)).mpr fun i => by
        by_cases hi : side k i
        · simp [freeProjection,hi]
        · have hh : |v.val i| < 4 := lt_of_le_of_ne
            (by simpa only [radius,ite_eq_right hi] using v.property i)
            (fun he => hb ⟨i,by simpa only [radius,ite_eq_right hi] using he⟩)
          simpa [freeProjection,hi] using hh
      linarith

def physicalInterior (k : Index) : Set E4 := {v | sideSize k v < 1 ∧ freeSize k v < 4}
theorem physicalInterior_open (k : Index) : IsOpen (physicalInterior k) :=
  (isOpen_lt (continuous_sideSize k) continuous_const).inter
    (isOpen_lt (continuous_freeSize k) continuous_const)

theorem source_not_boundary_iff (k : Index) (v : Source k) :
    v ∉ sourceBoundary k ↔ v.val ∈ physicalInterior k := by
  rw [sourceBoundary_iff_sizes]
  have hs := (mem_sourceSet_iff_sizes k v.val).mp v.property
  exact ⟨fun h => ⟨lt_of_le_of_ne hs.1 (fun he => h (Or.inl he)),
    lt_of_le_of_ne hs.2 (fun he => h (Or.inr he))⟩,
    fun h => not_or.mpr ⟨h.1.ne,h.2.ne⟩⟩

theorem norm_eq_max_sizes (k : Index) (v : E4) : ‖v‖ = max (sideSize k v) (freeSize k v) := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg
      ((norm_nonneg (sideProjection k v)).trans (le_max_left _ _))).mpr
    intro i
    by_cases hi : side k i
    · have h := norm_le_pi_norm (sideProjection k v) i
      have he : ‖sideProjection k v i‖ = ‖v i‖ := by simp [sideProjection,hi]
      rw [he] at h
      exact h.trans (le_max_left _ _)
    · have h := norm_le_pi_norm (freeProjection k v) i
      have he : ‖freeProjection k v i‖ = ‖v i‖ := by simp [freeProjection,hi]
      rw [he] at h
      exact h.trans (le_max_right _ _)
  · exact max_le (norm_sideProjection_le k v) (norm_freeProjection_le k v)

end EdwardsKirbyUniformHandle
