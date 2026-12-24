import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_TubeShrinkingAndTransversality5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Uniform radial control of tube shrinking

Radius displacement of the shrink operation follows from the closed-block pasting
formula, not from any differential estimates. The full radius-two extended tubes
must themselves be controlled; the radius bound on the model handles alone is
not used as a substitute.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

private lemma blockPasteHomeo_symm_radius_displacement
    {W ι : Type*} [TopologicalSpace W]
    {K U : ι → Set W}
    {hK_cl : ∀ i, IsClosed (K i)} {hU_op : ∀ i, IsOpen (U i)}
    {hUK : ∀ i, U i ⊆ K i}
    {hK_lf : LocallyFinite K} {hK_disj : Pairwise (Disjoint on K)}
    {eBlock : ∀ i, K i ≃ₜ K i}
    {hmaps : ∀ i (x : K i), x.1 ∈ U i ↔ (eBlock i x).1 ∈ U i}
    {hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (Homeomorph.refl ((⋃ j, U j)ᶜ : Set W) ⟨x, hxOut⟩).1}
    (rad : W → ℝ) (center : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ i x, x ∈ K i → |rad x - center i| ≤ L) (y : W) :
    |rad ((blockPasteHomeo K U K U hK_cl hK_cl hU_op hU_op hUK hUK hK_lf hK_lf
      hK_disj hK_disj (Homeomorph.refl _) eBlock hmaps hagree).symm y) - rad y| ≤ 2 * L := by
  classical
  by_cases hmem : ∃ i, y ∈ K i
  · obtain ⟨i, hi⟩ := hmem
    rw [blockPasteHomeo_symm_apply_L hi]
    have h₁ := hbound i (((eBlock i).symm ⟨y, hi⟩).1) (((eBlock i).symm ⟨y, hi⟩).2)
    have h₂ := hbound i y hi
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  · have hout : y ∈ (⋃ j, U j)ᶜ := by
      intro hm
      obtain ⟨i, hi⟩ := mem_iUnion.mp hm
      exact hmem ⟨i, hUK i hi⟩
    rw [blockPasteHomeo_symm_apply_out hout]
    change |rad y - rad y| ≤ 2 * L
    rw [sub_self, abs_zero]
    linarith

section Upper

variable {W_hi M_mid M₁ κ : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

set_option maxHeartbeats 2400000 in
/-- If every active compact L5 block lies within a radius window of width 2L,
the upper shrink changes the radius of any old handle-chart or collar point
by at most 2L. -/
theorem shrinkUpperHalf_5d_radius_displacement
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    (rad : W_hi → ℝ) (center : κ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hzone : ∀ j ∈ S_idx, ∀ p : L5,
      |rad (embL5UpperHalf H j (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p) - center j| ≤ L) :
    (∀ j (q : ModelH3),
      |rad (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.h3Chart j).symm q).1 -
        rad ((H.hi.h3Chart j).symm q).1| ≤ 2 * L) ∧
    (∀ (m : M₁) (s : unitInterval),
      |rad (((shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm (m, s)).1) -
        rad (H.hi.collarHiHomeo.symm (m, s)).1| ≤ 2 * L) := by
  constructor
  · intro j q
    unfold shrinkUpperHalf_5d pullbackUpperHalf_5d
    dsimp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
    refine blockPasteHomeo_symm_radius_displacement rad (fun k : S_idx => center k.1) hL ?_ _
    rintro k _ ⟨p, rfl⟩
    exact hzone k.1 k.2 p
  · intro m s
    unfold shrinkUpperHalf_5d pullbackUpperHalf_5d
    dsimp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
    refine blockPasteHomeo_symm_radius_displacement rad (fun k : S_idx => center k.1) hL ?_ _
    rintro k _ ⟨p, rfl⟩
    exact hzone k.1 k.2 p

/-- Bound the radius of each top-slice point: the inner part comes from the
handle belt, the outer part is the actual exterior flow of the full tube. -/
theorem topSliceUpperHalf_radius_bound
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (rad : W_hi → ℝ) (center : κ → ℝ) {K₃ K_T : ℝ}
    (j : κ)
    (hH3 : ∀ q : ModelH3, |rad ((H.hi.h3Chart j).symm q).1 - center j| ≤ K₃)
    (hTube : ∀ q, |rad (H.hi.botEmb (H.hiTube j q)) - center j| ≤ K_T)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) :
    |rad (H.hi.collarHiHomeo.symm (topSliceUpperHalf H j p, 0)).1 - center j| ≤ max K₃ K_T := by
  by_cases hx : ‖p.1.1‖ ≤ 1
  · rw [topSliceUpperHalf_le_one H j p hx, hiBelt3DiskCap_collar]
    exact (hH3 _).trans (le_max_left _ _)
  · rw [topSliceUpperHalf_ge_one H j p (le_of_lt (lt_of_not_ge hx)), H.hiFlow_collar]
    exact (hTube _).trans (le_max_right _ _)

/-- The actual five-dimensional shrink blocks inherit control from the old
handles, the complete extended tubes, and the old collar tracks. -/
theorem embL5UpperHalf_radius_bound
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (rad : W_hi → ℝ) (center : κ → ℝ) {K₃ K_T K_C : ℝ} (hKC : 0 ≤ K_C)
    (j : κ)
    (hH3 : ∀ q : ModelH3, |rad ((H.hi.h3Chart j).symm q).1 - center j| ≤ K₃)
    (hTube : ∀ q, |rad (H.hi.botEmb (H.hiTube j q)) - center j| ≤ K_T)
    (hCol : ∀ (m : M₁) (s : unitInterval),
      |rad (H.hi.collarHiHomeo.symm (m, s)).1 -
        rad (H.hi.collarHiHomeo.symm (m, 0)).1| ≤ K_C)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) (p : L5) :
    |rad (embL5UpperHalf H j hs₀0 hs₀1 p) - center j| ≤ max K₃ K_T + K_C := by
  by_cases hp : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
  · rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1 p hp]
    exact (hH3 _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hKC))
  · have hy : 1 ≤ ‖p.1.2‖ := by
      rcases p.2.2.2 with hx | hy
      · by_contra h
        exact hp ⟨hx, le_of_lt (lt_of_not_ge h)⟩
      · exact hy
    have hcoltop (q : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) (s : unitInterval) :
        |rad (H.hi.collarHiHomeo.symm (topSliceUpperHalf H j q, s)).1 - center j| ≤ max K₃ K_T + K_C := by
      have hc := hCol (topSliceUpperHalf H j q) s
      have ht := topSliceUpperHalf_radius_bound H rad center j hH3 hTube q
      rw [abs_le] at hc ht ⊢
      constructor <;> linarith
    rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1 p hy]
    exact hcoltop _ _

end Upper

section Regular23

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M_mid M₁ : Type}
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {c₂ c₃ : ℕ → ℕ}

set_option maxHeartbeats 2400000 in
/-- Transfer actual slab control under upper tube shrinking, conditional only
on a uniform radius bound for the complete extended tubes of the active handles. -/
def regular23SlabControl_shrinkUpper3Handles_5d
    {R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid M₁
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n))}
    (ctrl : Regular23SlabControl5D Wctrl R)
    (S_idx : Set (Σ n : ℕ, Fin (c₃ n)))
    (ρ : (Σ n : ℕ, Fin (c₃ n)) → ℝ)
    (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    (K_T : ℕ)
    (hTube : ∀ j ∈ S_idx, ∀ q,
      |(Wctrl.r (R.hi.botEmb (R.hiTube j q)).1).1 - (j.1 : ℝ)| ≤ (K_T : ℝ)) :
    Regular23SlabControl5D Wctrl (shrinkUpper3Handles_5d R S_idx ρ hρ0 hρ1) := by
  let L : ℕ := max ctrl.K K_T + ctrl.K
  let K' : ℕ := ctrl.K + 4 * L
  let rad : R.C.upper → ℝ := fun w => (Wctrl.r w.1).1
  let center : (Σ n : ℕ, Fin (c₃ n)) → ℝ := fun j => (j.1 : ℝ)
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hzone : ∀ j ∈ S_idx, ∀ p : L5,
      |rad (embL5UpperHalf R.toUpperHalf j (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p) -
        center j| ≤ (L : ℝ) := by
    intro j hj p
    have hh := embL5UpperHalf_radius_bound R.toUpperHalf rad center
      (show 0 ≤ (ctrl.K : ℝ) from Nat.cast_nonneg _) j
      (ctrl.h3_ctrl j) (hTube j hj) ctrl.collarHi_ctrl
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) p
    simpa only [L, Nat.cast_add, Nat.cast_max] using hh
  obtain ⟨hshift3, hshiftC⟩ :=
    shrinkUpperHalf_5d_radius_displacement R.toUpperHalf S_idx ρ hρ0 hρ1 rad center hL hzone
  have hKle : (ctrl.K : ℝ) ≤ (K' : ℝ) := by
    dsimp only [K']; push_cast; linarith
  refine
    { K := K'
      bot_eq := ctrl.bot_eq
      collarLo_ctrl := fun x t => (ctrl.collarLo_ctrl x t).trans hKle
      h2_ctrl := fun i q => (ctrl.h2_ctrl i q).trans hKle
      collarMid_ctrl := fun m t => (ctrl.collarMid_ctrl m t).trans hKle
      h3_ctrl := ?_
      collarHi_ctrl := ?_ }
  · intro j q
    have hs := hshift3 j q
    have hb := ctrl.h3_ctrl j q
    change |rad (((shrinkUpperHalf_5d R.toUpperHalf S_idx ρ hρ0 hρ1).hi.h3Chart j).symm q).1 -
      rad ((R.hi.h3Chart j).symm q).1| ≤ 2 * (L : ℝ) at hs
    change |rad (((shrinkUpperHalf_5d R.toUpperHalf S_idx ρ hρ0 hρ1).hi.h3Chart j).symm q).1 -
      center j| ≤ (K' : ℝ)
    change |rad ((R.hi.h3Chart j).symm q).1 - center j| ≤ (ctrl.K : ℝ) at hb
    rw [abs_le] at hs hb ⊢
    dsimp only [K']; push_cast
    constructor <;> linarith
  · intro m s
    have hs := hshiftC m s
    have hzero := hshiftC m 0
    have hb := ctrl.collarHi_ctrl m s
    change |rad (((shrinkUpperHalf_5d R.toUpperHalf S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm (m, s)).1) -
      rad (R.hi.collarHiHomeo.symm (m, s)).1| ≤ 2 * (L : ℝ) at hs
    change |rad (((shrinkUpperHalf_5d R.toUpperHalf S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm (m, 0)).1) -
      rad (R.hi.collarHiHomeo.symm (m, 0)).1| ≤ 2 * (L : ℝ) at hzero
    change |rad (((shrinkUpperHalf_5d R.toUpperHalf S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm (m, s)).1) -
      rad (((shrinkUpperHalf_5d R.toUpperHalf S_idx ρ hρ0 hρ1).hi.collarHiHomeo.symm (m, 0)).1)| ≤ (K' : ℝ)
    change |rad (R.hi.collarHiHomeo.symm (m, s)).1 - rad (R.hi.collarHiHomeo.symm (m, 0)).1| ≤ (ctrl.K : ℝ) at hb
    rw [abs_le] at hs hzero hb ⊢
    dsimp only [K']; push_cast
    constructor <;> linarith

end Regular23

#print axioms shrinkUpperHalf_5d_radius_displacement
#print axioms topSliceUpperHalf_radius_bound
#print axioms embL5UpperHalf_radius_bound
#print axioms regular23SlabControl_shrinkUpper3Handles_5d

end Poincare4DModern.Outer
