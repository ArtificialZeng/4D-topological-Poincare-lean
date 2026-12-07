-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05G_PreparedBounds.lean (sha256 1d93164354125ef1ea6b50aee4ebe733475c8c42aa26d7f6237ee6d3da2ceeeb), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05G_RegularTransits
import Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalSphereTransits5D

/-! Compact slab and critical-height inputs of the directed cancellation engine. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

/-- A continuous edit confined to an original compact-height band
retains compact radial slabs even if its support is not globally compact. -/
theorem w2_swarm_compact_radial_slabs_of_band_edit
    {M : Type} [TopologicalSpace M] {F g r : M → ℝ}
    (hg : Continuous g) (hr : Continuous r)
    {l u : ℝ} (hK : ∀ s, IsCompact {x | l ≤ F x ∧ F x ≤ u ∧ r x ≤ s})
    (hout : ∀ x, F x < l ∨ u < F x → g x = F x) :
    ∀ a b s : ℝ, l ≤ a → b ≤ u →
      IsCompact {x | a ≤ g x ∧ g x ≤ b ∧ r x ≤ s} := by
  intro a b s ha hb
  have hcl : IsClosed {x | a ≤ g x ∧ g x ≤ b ∧ r x ≤ s} :=
    (isClosed_le continuous_const hg).inter ((isClosed_le hg continuous_const).inter (isClosed_le hr continuous_const))
  apply (hK s).of_isClosed_subset hcl
  intro x hx
  refine ⟨?_,?_,hx.2.2⟩
  · by_contra! hn
    have he := hout x (Or.inl hn)
    linarith [hx.1]
  · by_contra! hn
    have he := hout x (Or.inr hn)
    linarith [hx.2.1]

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}

omit [SecondCountableTopology P] in
/-- Both directed slab compactness hypotheses of 04B hold on the
same middle-band edited source. -/
theorem w2_swarm_both_compact_cancellation_slabs_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {g : CappedInterior U → ℝ} (hg : Continuous g)
    (hout : ∀ x, S.F_self x.1 < 0.25 ∨ 4.75 < S.F_self x.1 → g x = S.F_self x.1) :
    (∀ a b s : ℝ, (0.25:ℝ) ≤ a → b ≤ 2.75 →
      IsCompact {x : CappedInterior U | a ≤ g x ∧ g x ≤ b ∧ S.r_sm x.1 ≤ s}) ∧
    (∀ a b s : ℝ, (0.25:ℝ) ≤ a → b ≤ 2.75 →
      IsCompact {x : CappedInterior U | a ≤ 5-g x ∧ 5-g x ≤ b ∧ S.r_sm x.1 ≤ s}) := by
  let F : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
  let r : CappedInterior U → ℝ := S.r_sm ∘ Subtype.val
  have hK : ∀ s, IsCompact {x | (0.25:ℝ) ≤ F x ∧ F x ≤ 4.75 ∧ r x ≤ s} := by
    intro s
    convert S.toBoundedSpread.compact_int_band_sublevel s 0.25 4.75 (by norm_num) (by norm_num) using 1
    ext x
    simp only [Set.mem_ofPred_eq,F,r,Function.comp_apply]
    tauto
  have h := w2_swarm_compact_radial_slabs_of_band_edit (F := F) (r := r) hg
    (S.r_sm_continuous.comp continuous_subtype_val) hK hout
  constructor
  · intro a b s ha hb
    exact h a b s ha (by linarith)
  · intro a b s ha hb
    have hh := h (5-b) (5-a) s (by linarith) (by linarith)
    convert hh using 1
    ext x
    simp only [Set.mem_ofPred_eq,r,Function.comp_apply]
    constructor <;> intro hx <;> exact ⟨by linarith [hx.2.1],by linarith [hx.1],hx.2.2⟩

omit [SecondCountableTopology P] in
/-- Every old non-extremal critical other than the full directed
index-one family is at least at height two in directed coordinates. -/
theorem w2_swarm_old_other_directed_critical_height_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hSame : W2SameLevel S.toBoundedSpread) (hNo : W2No05 S.toBoundedSpread)
    (x : CappedInterior U) (hx : IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) :
    ((S.critIdx x).1 ≠ 1 → 2 ≤ S.F_self x.1) ∧
    ((S.critIdx x).1 ≠ 4 → 2 ≤ 5-S.F_self x.1) := by
  have hs := hSame x hx
  have hn := hNo x hx
  change S.F_self x.1 = ((S.critIdx x).1:ℝ) at hs
  change (S.critIdx x).1 ≠ 0 ∧ (S.critIdx x).1 ≠ 5 at hn
  constructor
  · intro h
    have hi : 2 ≤ (S.critIdx x).1 := by omega
    rw [hs]
    exact_mod_cast hi
  · intro h
    have hlt := (S.critIdx x).isLt
    have hi : (S.critIdx x).1 ≤ 3 := by omega
    have he : ((S.critIdx x).1:ℝ) ≤ 3 := by exact_mod_cast hi
    linarith

/-- Each born partner family is injective, and the two families are disjoint. -/
theorem w2_swarm_born_partner_window_injective_5d
    {M ι : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M}
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hWpw : Pairwise (Disjoint on W))
    (hborn : ∀ i, (B.e_box i).symm (localBirth23_p2 (B.δ i)) ∈ B.K_box i ∧
      (B.e_box i).symm (localBirth23_p3 (B.δ i)) ∈ B.K_box i) :
    Function.Injective (fun i => (B.e_box i).symm (localBirth23_p2 (B.δ i))) ∧
    Function.Injective (fun i => (B.e_box i).symm (localBirth23_p3 (B.δ i))) ∧
    (∀ i j, (B.e_box i).symm (localBirth23_p2 (B.δ i)) ≠
      (B.e_box j).symm (localBirth23_p3 (B.δ j))) := by
  constructor
  · intro i j hij
    dsimp at hij
    by_contra hne
    exact Set.disjoint_left.mp (hWpw hne) ((B.hK_cpt i).2 (hborn i).1)
      (hij.symm ▸ (B.hK_cpt j).2 (hborn j).1)
  constructor
  · intro i j hij
    dsimp at hij
    by_contra hne
    exact Set.disjoint_left.mp (hWpw hne) ((B.hK_cpt i).2 (hborn i).2)
      (hij.symm ▸ (B.hK_cpt j).2 (hborn j).2)
  · intro i j hij
    by_cases h : i = j
    · subst j
      have hlt := (B.hvals i).2.1
      rw [hij] at hlt
      exact lt_irrefl _ hlt
    · exact Set.disjoint_left.mp (hWpw h) ((B.hK_cpt i).2 (hborn i).1)
        (hij.symm ▸ (B.hK_cpt j).2 (hborn j).2)

/-- Shrinking the belt chart radius to (11/5)*d retains the
crossing arc while obtaining the precise 04B height box. -/
theorem w2_swarm_shrunk_belt_chart_height_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S)
    (p : CappedInterior U) (B : W2SwarmBeltCircleData5D S Dg p) :
    let R := (11/5:ℝ)*B.d_arc
    0 < R ∧ R ≤ B.R_ball ∧
    (∀ y ∈ Metric.closedBall (0 : Euc5) R,
      (0.45:ℝ) < Dg.F_self (B.φ.symm y).1 ∧ Dg.F_self (B.φ.symm y).1 < 1.55 ∧
      |S.r_sm (B.φ.symm y).1-S.r_sm p.1| < 1) := by
  intro R
  have hR : 0 < R := by dsimp [R]; positivity [B.hd_pos]
  have hb : R ≤ B.R_ball := by dsimp [R]; linarith [B.hdR,B.hd_pos]
  have hbpos : 0 < B.R_ball := hR.trans_le hb
  have hsq : B.R_ball^2 < 1.5 := by linarith [B.ha_gt,B.hR_a]
  have hsq' : R^2 < 0.55 := by
    have hle : R ≤ (11/20:ℝ)*B.R_ball := by dsimp [R]; linarith [B.hdR]
    have hm := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (11/20:ℝ)*B.R_ball+R by positivity)
    nlinarith
  refine ⟨hR,hb,?_⟩
  intro y hy
  have hy' := Metric.closedBall_subset_closedBall hb hy
  have hnorm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall,dist_zero_right] using hy
  have hq := w2_abs_morseQuad_le_norm_sq 1 y
  have hqq : ‖y‖^2 ≤ R^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hnorm) (show 0 ≤ R+‖y‖ by positivity)]
  rw [abs_le] at hq
  rw [B.hR_F y hy']
  exact ⟨by linarith [hq.1],by linarith [hq.2],B.hR_rad y hy'⟩

#print axioms w2_swarm_both_compact_cancellation_slabs_5d
#print axioms w2_swarm_old_other_directed_critical_height_5d
#print axioms w2_swarm_born_partner_window_injective_5d
#print axioms w2_swarm_shrunk_belt_chart_height_5d
end Poincare4DModern.Outer.Close6
