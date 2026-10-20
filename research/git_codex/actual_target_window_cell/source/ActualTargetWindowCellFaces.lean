import ActualTargetWindowCell

/-! Exact outer product face and a genuine off-plane band witness. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.BingShrinking.Whitehead

def outerArc (a b : Bool) : Set ℂ :=
  {q | ‖q‖ = 8 ∧ 0 ≤ sgn a * q.re ∧ 0 ≤ sgn b * q.im}

def outerFaceHomeomorph (s a b : Bool) :
    (outerArc a b × unitInterval) ≃ₜ outerFace s a b where
  toFun p := ⟨(thF' + (p.2 : ℝ) / 2, p.1.val), by
    have ht := p.2.property
    have hθ : thF' + (p.2 : ℝ) / 2 ∈ windowInterval := by
      change thF' ≤ _ ∧ _ ≤ 2 * Real.pi + 1 / 4
      unfold thF'; constructor <;> linarith [ht.1, ht.2]
    exact ⟨⟨outer_mem_targetWindowCoord s hθ p.1.property.1,
      p.1.property.2⟩, p.1.property.1⟩⟩
  invFun x := (⟨x.val.2, x.property.2, x.property.1.2⟩,
    ⟨2 * (x.val.1 - thF'), by
      have hθ := x.property.1.1.1
      change thF' ≤ x.val.1 ∧ x.val.1 ≤ 2 * Real.pi + 1 / 4 at hθ
      constructor
      · linarith [hθ.1]
      · unfold thF' at *; linarith [hθ.2]⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; dsimp; ring
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp; ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem outerFaceHomeomorph_apply (s a b : Bool)
    (p : outerArc a b × unitInterval) :
    (outerFaceHomeomorph s a b p : ℝ × ℂ) =
      (thF' + (p.2 : ℝ) / 2, p.1.val) := rfl

theorem floor_outer_inter (s a b : Bool) :
    floorFace s a b ∩ outerFace s a b =
      {x | x.1 = thF' ∧ x.2 ∈ outerArc a b} := by
  ext x
  constructor
  · rintro ⟨hf, ho⟩
    exact ⟨floorSurf_outer_level (xor s true) ⟨x, hf.2⟩ ho.2,
      ho.2, ho.1.2⟩
  · rintro ⟨hθ, hq, hsign⟩
    have hp : x ∈ floorSurf (xor s true) := by
      left
      exact ⟨hθ, mem_floorPage_of_ring (by rw [hq]; norm_num) hq.le⟩
    have hc : x ∈ cell s a b := ⟨floorSurf_subset_targetWindowCoord s hp, hsign⟩
    exact ⟨⟨hc, hp⟩, hc, hq⟩

theorem ceiling_outer_inter (s a b : Bool) :
    ceilingFace s a b ∩ outerFace s a b =
      {x | x.1 = 2 * Real.pi + 1 / 4 ∧ x.2 ∈ outerArc a b} := by
  ext x
  constructor
  · rintro ⟨⟨hc, f, hf, hfx⟩, ho⟩
    have hn : ‖f.2‖ = 8 := by
      have he := congrArg (fun y : ℝ × ℂ => ‖y.2‖) hfx
      simpa only [windowR, norm_bconj_I_mul] using he.trans ho.2
    have hθ := floorSurf_outer_level (xor s true) ⟨f, hf⟩ hn
    refine ⟨?_, ho.2, hc.2⟩
    have he := congrArg Prod.fst hfx
    dsimp [windowR] at he
    unfold thF' at hθ
    linarith
  · rintro ⟨hθ, hq, hsign⟩
    let q' := -(bconj (xor s true) I) * x.2
    have hn : ‖q'‖ = 8 := by
      dsimp [q']; rw [neg_mul, norm_neg, norm_bconj_I_mul, hq]
    have hf : (thF', q') ∈ floorSurf (xor s true) :=
      Or.inl ⟨rfl, mem_floorPage_of_ring (by rw [hn]; norm_num) hn.le⟩
    have he : windowR s (thF', q') = x := by
      apply Prod.ext
      · dsimp [windowR]; unfold thF'; linarith
      · dsimp [windowR, q']
        rw [neg_mul, mul_neg, ← mul_assoc, bconj_I_sq]
        ring
    have hw := ceilingSurf_subset_targetWindowCoord s ⟨(thF', q'), hf⟩
    rw [he] at hw
    have hc : x ∈ cell s a b := ⟨hw, hsign⟩
    exact ⟨⟨hc, (thF', q'), hf, he⟩, hc, hq⟩

theorem floor_ceiling_outer_disjoint (s a b : Bool) :
    Disjoint (floorFace s a b ∩ outerFace s a b)
      (ceilingFace s a b ∩ outerFace s a b) := by
  rw [floor_outer_inter, ceiling_outer_inter, Set.disjoint_left]
  intro x hf hc
  have h1 := hf.1
  have h2 := hc.1
  unfold thF' at h1
  linarith

theorem outerArc_nonempty (a b : Bool) : (outerArc a b).Nonempty := by
  refine ⟨((8 * sgn a : ℝ) : ℂ), ?_⟩
  cases a <;> cases b <;> norm_num [outerArc, sgn]

theorem outerFace_nonempty (s a b : Bool) : (outerFace s a b).Nonempty := by
  obtain ⟨q, hq⟩ := outerArc_nonempty a b
  exact ⟨_, (outerFaceHomeomorph s a b (⟨q, hq⟩, 0)).property⟩

/-- The actual A-band apex on the real cross-section rim. -/
def bandApex : ℝ × ℂ := (2 * Real.pi + 513 / 4096, 0)

theorem cA_mem_Bpar : (cA, (2 : ℂ)) ∈ Bpar := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [cA_eq]; unfold sI; linarith [Real.two_le_pi]
  · rw [cA_eq]; unfold sIII; linarith [Real.two_le_pi]

theorem bandPt_apex (c : Bool) : bandPt c (cA, (2 : ℂ)) = bandApex := by
  have h1 : sW1 < cA := by unfold cA; linarith [LH_pos]
  have h2 : cA ≤ sW2 := by rw [sW2_eq]; linarith [LH_pos]
  have ht := tubeChart_hookA h1.le h2 (2 : ℂ)
  norm_num [φA] at ht
  apply Prod.ext
  · dsimp [bandPt, bandApex, bandLev]
    rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]
    norm_num [φA, θA, wtε, wtr]
    ring
  · change 4 * bconj c (tubeChart ((cA : Real.Angle), (2 : ℂ))).2 = 0
    rw [ht]
    cases c <;> norm_num [bconj]

theorem bandApex_mem_floor (c : Bool) : bandApex ∈ floorSurf c :=
  Or.inr ⟨(cA, 2), cA_mem_Bpar, bandPt_apex c⟩

theorem bandApex_mem_all_cells (s a b : Bool) : bandApex ∈ floorFace s a b := by
  have hf := bandApex_mem_floor (xor s true)
  exact ⟨⟨floorSurf_subset_targetWindowCoord s hf, by simp [quadrant, bandApex]⟩, hf⟩

theorem bandApex_not_on_flat_floor : bandApex.1 ≠ thF' := by
  dsimp [bandApex, thF']; linarith

end Poincare4D.ActualBoundaryPsi.TargetWindowCell
