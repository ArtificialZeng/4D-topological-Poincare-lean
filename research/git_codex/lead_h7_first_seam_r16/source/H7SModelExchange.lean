import H7SModelChain

/-! A nonempty full-dimensional model transfer moves the left seam from 1/4 to 1/2.
Its carrier equations use the same closure and successor-transfer formula as H6. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H7S.Model

open Section10Skeleton Section10H6
open Section10H6.Sanity (pt pt_eta continuous_pt)

def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
theorem zero_quarter : (0 : unitInterval) < quarter := by
  change (0 : ℝ) < 1 / 4
  norm_num
theorem quarter_half : quarter < half := by
  change (1 / 4 : ℝ) < 1 / 2
  norm_num

def before0 : Set Ambient := (band continuous_inl Sum.inl_injective zero_quarter).carrier

theorem mem_before0 (x : Ambient) :
    x ∈ before0 ↔ x.val.1 ∈ range left ∧ x.val.2 ≤ quarter := by
  have h : (0 : unitInterval) ≤ x.val.2 := x.val.2.property.1
  simpa [before0, h] using (mem_band_carrier continuous_inl Sum.inl_injective zero_quarter x)

def before1 : Set Ambient := {x |
  (x.val.1 ∈ range left ∧ quarter ≤ x.val.2) ∨ (x.val.1 ∈ range right ∧ half ≤ x.val.2)}

def transfer1 : Set Ambient := {x | x.val.1 ∈ range left ∧ quarter ≤ x.val.2 ∧ x.val.2 ≤ half}

theorem transfer1_has_interior : (interior transfer1).Nonempty := by
  let region : Set Ambient := {x |
    x.val.1 ∈ range left ∧ (quarter : ℝ) < (x.val.2 : ℝ) ∧ (x.val.2 : ℝ) < (half : ℝ)}
  have h₁ : Continuous (fun x : Ambient => x.val.1) := continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun x : Ambient => (x.val.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hq : Continuous (fun _ : Ambient => (quarter : ℝ)) := continuous_const
  have hh : Continuous (fun _ : Ambient => (half : ℝ)) := continuous_const
  have hopen : IsOpen region :=
    (isOpen_range_inl.preimage h₁).inter ((isOpen_lt hq h₂).inter (isOpen_lt h₂ hh))
  let t : unitInterval := ⟨3 / 8, by constructor <;> norm_num⟩
  refine ⟨pt Base (left spherePoint) t, (interior_maximal ?_ hopen) ?_⟩
  · rintro _ ⟨hg, h₀, h₁⟩
    exact ⟨hg, h₀.le, h₁.le⟩
  · exact ⟨mem_range_self _, by change (1 / 4 : ℝ) < 3 / 8; norm_num,
      by change (3 / 8 : ℝ) < 1 / 2; norm_num⟩

theorem exchange0 : (rawTriad 0).carrier = exchangedCarrier before0 ∅ transfer1 := by
  rw [exchangedCarrier, sdiff_empty]
  rw [show closure before0 = before0 from
    (band continuous_inl Sum.inl_injective zero_quarter).compact.isClosed.closure_eq]
  ext x
  rw [carrier0, mem_union, mem_before0]
  constructor
  · rintro ⟨hL, ht⟩
    rcases le_total x.val.2 quarter with h | h
    · exact Or.inl ⟨hL, h⟩
    · exact Or.inr ⟨hL, h, ht⟩
  · rintro (⟨hL, ht⟩ | ⟨hL, _, ht⟩)
    · exact ⟨hL, ht.trans quarter_half.le⟩
    · exact ⟨hL, ht⟩

private theorem seam_in_donor_closure {p : Base} (hp : p ∈ range left) :
    pt Base p half ∈ closure (before1 \ transfer1) := by
  let line (t : unitInterval) : Ambient := pt Base p (affineTime half 1 t)
  have hline : Continuous line :=
    (continuous_pt Base).comp (continuous_const.prodMk
      (continuous_affineTime continuous_const continuous_const continuous_id))
  have hc : closure ({(0 : unitInterval)}ᶜ : Set unitInterval) ⊆
      line ⁻¹' closure (before1 \ transfer1) := by
    apply closure_minimal _ (isClosed_closure.preimage hline)
    intro t ht
    have hp0 : (0 : ℝ) < t :=
      lt_of_le_of_ne t.property.1 fun he => ht (mem_singleton_iff.mpr (Subtype.ext he.symm))
    have htime : half < (line t).val.2 := by
      change (1 / 2 : ℝ) < (1 - (t : ℝ)) * (1 / 2 : ℝ) + (t : ℝ) * 1
      linarith
    apply subset_closure
    exact ⟨Or.inl ⟨hp, quarter_half.le.trans htime.le⟩, fun h => htime.not_ge h.2.2⟩
  have hd : Dense ({(0 : unitInterval)}ᶜ : Set unitInterval) := dense_compl_singleton _
  have h := hc (hd 0)
  change pt Base p (affineTime half 1 0) ∈ closure (before1 \ transfer1) at h
  rwa [affineTime_zero] at h

theorem exchange1 : (rawTriad 1).carrier = exchangedCarrier before1 transfer1 ∅ := by
  rw [exchangedCarrier, union_empty]
  apply Subset.antisymm
  · intro x hx
    have ht := (carrier1 x).mp hx
    generalize hp : x.val.1 = p
    cases p with
    | inr p =>
      apply subset_closure
      have hr : x.val.1 ∈ range right := ⟨p, hp.symm⟩
      exact ⟨Or.inr ⟨hr, ht⟩, fun h => disjoint_branches h.1 hr⟩
    | inl p =>
      have hl : x.val.1 ∈ range left := ⟨p, hp.symm⟩
      rcases lt_or_eq_of_le ht with hlt | he
      · exact subset_closure
          ⟨Or.inl ⟨hl, quarter_half.le.trans ht⟩, fun h => hlt.not_ge h.2.2⟩
      · have hx' : pt Base x.val.1 half = x := by rw [he, pt_eta]
        exact hx' ▸ seam_in_donor_closure hl
  · apply closure_minimal _ (rawTriad 1).compact.isClosed
    rintro x ⟨h₀, h₁⟩
    apply (carrier1 x).mpr
    rcases h₀ with ⟨hL, ht⟩ | ⟨_, ht⟩
    · exact le_of_not_ge fun hh => h₁ ⟨hL, ht, hh⟩
    · exact ht

def modelPre (i : ℕ) : Set Ambient :=
  if i = 0 then before0 else if i = 1 then before1 else (rawTriad i).carrier

def modelRemoved (i : ℕ) : Set Ambient := if i = 1 then transfer1 else ∅

theorem modelExchange (i : ℕ) : (rawTriad i).carrier =
    exchangedCarrier (modelPre i) (modelRemoved i) (modelRemoved (i + 1)) := by
  rcases i with _ | i
  · exact exchange0
  rcases i with _ | i
  · exact exchange1
  simp [modelPre, modelRemoved, exchangedCarrier,
    (rawTriad i.succ.succ).compact.isClosed.closure_eq]

theorem exchangedChain_nonvacuous :
    ExchangedSeamIncidence rawSystem.Z ∧
    (∀ i < 3, (rawSystem.Z i).carrier.Nonempty) ∧
    ((rawSystem.Z 0).lower ∩ (rawSystem.Z 1).lower).Nonempty ∧
    ((rawSystem.Z 2).lower ∩ (rawSystem.Z 1).lower).Nonempty ∧
    (interior (modelRemoved 1)).Nonempty ∧
    (∀ i, (rawSystem.Z i).carrier =
      exchangedCarrier (modelPre i) (modelRemoved i) (modelRemoved (i + 1))) := by
  obtain ⟨⟨x, hx₀, hx₁⟩, ⟨y, hy₂, _⟩⟩ := both_model_seams
  refine ⟨modelIncidence, ?_, both_model_seams.1, both_model_seams.2,
    transfer1_has_interior, modelExchange⟩
  intro i hi
  interval_cases i
  · exact ⟨x, (rawTriad 0).lower_in hx₀⟩
  · exact ⟨x, (rawTriad 1).lower_in hx₁⟩
  · exact ⟨y, (rawTriad 2).lower_in hy₂⟩

/-- With the stored handle marks, the first genuine crossing refutes the
unoriented faces clause. Both directed flow reads survive the reversal. -/
theorem rawFaces_fail_on_model : ¬ FaceIncidence (rawTriad 0) (rawTriad 1) := by
  intro h
  obtain ⟨x, hx₀, hx₁⟩ := both_model_seams.1
  rcases h ⟨(rawTriad 0).lower_in hx₀, (rawTriad 1).lower_in hx₁⟩ with
    (⟨hu, _⟩ | ⟨_, hu⟩) | ⟨hs, _⟩
  · exact Disjoint.notMem_of_mem_left (rawCert 0).ends_disjoint hx₀ hu
  · exact Disjoint.notMem_of_mem_left (rawCert 1).ends_disjoint hx₁ hu
  · exact hs

theorem both_flow_seams :
    (((flowSystem rawSystem).Z 0).upper ∩ ((flowSystem rawSystem).Z 1).lower).Nonempty ∧
      (((flowSystem rawSystem).Z 2).upper ∩ ((flowSystem rawSystem).Z 1).lower).Nonempty :=
  both_model_seams

end Poincare4D.H7S.Model
