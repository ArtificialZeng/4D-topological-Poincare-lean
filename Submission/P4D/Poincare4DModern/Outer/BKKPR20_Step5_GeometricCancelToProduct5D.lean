import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.TopologicalHandleCancel5D
import Submission.P4D.Poincare4DModern.Outer.UnconditionalCappedCylinderProduct5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelOneConnectedAndCollar5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 20 Step 5 — Purely Topological 5D Geometric 2/3-Handle Cancellation to Product
(`OuterB4Att ≃ₜ Q4`, Surgered Top 4-Ball Collar Gluing, Locally Finite Simultaneous Normal-Tube
Shrinking, Local Transverse Straightening, & `Topological23HandleCobordism5D` Builder)

This module closes **Step 5** of BKKPR Theorem 20.1 / Freedman–Quinn §7.3.1 unconditionally on
ANY purely topological 5D 2/3-handle cobordism `W = W_lo ∪ W_hi` (**ZERO smooth structure on `W`**!):

1. **Part 1 — Exact Outer-Collar 4-Ball Model (`OuterB4Att ≃ₜ Q4`) & Top 4-Ball Gluing**:
   - Models the unshrunk 2-handle attaching tube `OuterA2` (`S¹ × [-2, 2]² × [-11/3, 1/3]`) glued to
     the unshrunk northern 3-handle hemisphere `OuterA3` (`D²_+ × [-2, 2]²`) as `OuterB4Att`, with
     explicit closed-form homeomorphism **`gOuterAttHomeo : OuterB4Att ≃ₜ Q4`** restricting on
     `B4Att ⊂ OuterB4Att` literally to `scaleHalfQ4 ∘ gAttHomeo`!
   - Automatically glues ANY inner top 4-ball `B1_in ≃ₜ B4Top` with ANY outer collar
     `C_out ≃ₜ {w : Q4 | 1/2 ≤ supNorm4 w.1}` matching along the equator `B4Att ∩ B4Top` (via
     `TopologicalHandleCancel5D.gTopAligned_eq_gAtt_on_inter`) into a closed 4-ball homeomorphism
     **`glueInnerB4TopWithOuterCollar : (B1_in ∪ C_out) ≃ₜ Q4`** with open interior!

2. **Part 2 — Purely Topological 5D Geometric Cancellation Builder**:
   - Packages the minimal aligned geometric data (`GeometricCancelling23PairData W M₀ M_mid M₁ ι κ`)
     after the topological Whitney isotopy and normal-tube shrinking, **automatically constructs**
     `B`, `chartB`, `isOpen_intB`, `B1`, `chartB1`, `isOpen_intB1`, `extBaseIso`, `extBaseIso_on_bdry`,
     and ALL 14 compatibility & seam-exclusivity fields of `Topological23HandleCobordism5D`, and
     invokes `topological_cancelling_2_3_handles_product_5d` to prove:
     **`∃ e : W ≃ₜ M₀ × unitInterval, ∀ m : M₀, e (Lo.collarLoHomeo.symm (m, 0)).1.1 = (m, 0)`**!

3. **Part 3 — Simultaneous Locally Finite Normal-Tube Shrinking & Transverse Straightening**:
   - `exists_simultaneous_normal_tube_shrink_isotopy`: upgrades `shrink_attaching_tube_normal_radius`
     to ANY locally finite, pairwise disjoint family of framed 2-spheres `β : κ → S² × D² → M`!
   - `exists_local_transverse_graph_straighten_isotopy`: compactly supported ambient isotopy of
     `Euc 2 × Euc 2` fixing `([-1, 1]² × [-1, 1]²)ᶜ` and `{0} × Euc 2` pointwise while flattening a
     transverse local graph `{(x, g x) | supNorm x ≤ 1/2}` identically onto `[-1/2, 1/2]² × {0}`!

4. **Part 4 — Concrete Non-Vacuity Witnesses** (nontrivial `Unit`-indexed cancelling cobordism over
   `Euc 4`, infinite `ℕ`-indexed simultaneous normal-tube shrinking in `Euc 4`, and curved quadratic
   transverse graph straightening in `Euc 2 × Euc 2`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped NNReal Topology BigOperators

/-! ## Part 1 — Exact Outer-Collar 4-Ball Model (`OuterB4Att ≃ₜ Q4`) & Top 4-Ball Gluing -/

section Part1OuterCollar4BallModel

/-- Unshrunk 2-handle attaching tube `S¹ × [-2, 2]² × [-11/3, 1/3]` enclosing `ModelA2`. -/
def OuterA2 : Set P5 :=
  {q : P5 | supNorm q.1 = 1 ∧ supNorm q.2.1 ≤ 2 ∧ -(11 / 3 : ℝ) ≤ q.2.2 ∧ q.2.2 ≤ 1 / 3}

/-- Unshrunk northern 3-handle attaching hemisphere `D²_+ × [-2, 2]²` enclosing `ModelA3`. -/
def OuterA3 : Set P5 :=
  {q : P5 | supNorm q.1 ≤ 1 ∧ supNorm q.2.1 ≤ 2 ∧ 1 / 3 ≤ q.2.2 ∧ q.2.2 ≤ 1 ∧
    (supNorm q.1 = 1 ∨ q.2.2 = 1)}

/-- Combined outer-collar 4-ball model `OuterB4Att = OuterA2 ∪ OuterA3 ≃ₜ Q4`. -/
def OuterB4Att : Set P5 := OuterA2 ∪ OuterA3

/-- Open interior of `OuterB4Att` corresponding to `Q4Int = {supNorm4 w < 1}`. -/
def OuterB4AttInt : Set P5 :=
  {q : P5 | q ∈ OuterB4Att ∧ supNorm q.2.1 < 2 ∧ (supNorm q.1 = 1 → -(11 / 3 : ℝ) < q.2.2)}

lemma mem_OuterB4Att_iff {q : P5} :
    q ∈ OuterB4Att ↔
      supNorm q.1 ≤ 1 ∧ supNorm q.2.1 ≤ 2 ∧ -(11 / 3 : ℝ) ≤ q.2.2 ∧ q.2.2 ≤ 1 ∧
      (supNorm q.1 = 1 ∨ q.2.2 = 1) := by
  simp only [OuterB4Att, OuterA2, OuterA3, mem_union, mem_ofPred_eq]
  constructor
  · rintro (⟨hx1, hy, hz1, hz2⟩ | ⟨hx, hy, hz1, hz2, hbd⟩)
    · exact ⟨le_of_eq hx1, hy, hz1, by linarith, Or.inl hx1⟩
    · exact ⟨hx, hy, by linarith, hz2, hbd⟩
  · rintro ⟨hx, hy, hz1, hz2, hbd⟩
    by_cases h : q.2.2 ≤ 1 / 3
    · left
      have hx1 : supNorm q.1 = 1 := hbd.resolve_right (by linarith)
      exact ⟨hx1, hy, hz1, h⟩
    · right
      exact ⟨hx, hy, le_of_not_ge h, hz2, hbd⟩

lemma isClosed_OuterB4Att : IsClosed OuterB4Att := by
  have hEq : OuterB4Att =
      {q : P5 | supNorm q.1 ≤ 1} ∩ {q : P5 | supNorm q.2.1 ≤ 2} ∩
      {q : P5 | -(11 / 3 : ℝ) ≤ q.2.2} ∩ {q : P5 | q.2.2 ≤ 1} ∩
      ({q : P5 | supNorm q.1 = 1} ∪ {q : P5 | q.2.2 = 1}) := by
    ext q; simp only [mem_OuterB4Att_iff, mem_inter_iff, mem_union, mem_ofPred_eq]; tauto
  rw [hEq]
  refine ((((isClosed_le (continuous_supNorm.comp continuous_fst) continuous_const).inter
    (isClosed_le (continuous_supNorm.comp (continuous_fst.comp continuous_snd)) continuous_const)).inter
    (isClosed_le continuous_const (continuous_snd.comp continuous_snd))).inter
    (isClosed_le (continuous_snd.comp continuous_snd) continuous_const)).inter
    ((isClosed_eq (continuous_supNorm.comp continuous_fst) continuous_const).union
      (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const))

lemma isCompact_OuterB4Att : IsCompact OuterB4Att := by
  let Box : Set P5 :=
    unitCube 2 ×ˢ (((fun y : Euc 2 => (2 : ℝ) • y) '' unitCube 2) ×ˢ Icc (-(11 / 3 : ℝ)) 1)
  have hBox : IsCompact Box :=
    (isCompact_unitCube 2).prod
      (((isCompact_unitCube 2).image (continuous_id.const_smul (2 : ℝ))).prod isCompact_Icc)
  refine IsCompact.of_isClosed_subset hBox isClosed_OuterB4Att fun q hq => ?_
  have h := mem_OuterB4Att_iff.mp hq
  refine ⟨h.1, ⟨(1 / 2 : ℝ) • q.2.1, ?_, by dsimp only; rw [smul_smul]; norm_num⟩, h.2.2.1, h.2.2.2.1⟩
  change supNorm ((1 / 2 : ℝ) • q.2.1) ≤ 1
  rw [supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [h.2.1]

instance : CompactSpace OuterB4Att := isCompact_iff_compactSpace.mp isCompact_OuterB4Att

lemma B4Att_subset_OuterB4Att : B4Att ⊆ OuterB4Att := fun q hq => by
  have hq5 := mem_Q5_iff.mp hq.1
  exact mem_OuterB4Att_iff.mpr ⟨hq5.1, by linarith [hq5.2.1], by linarith [hq5.2.2.1], hq5.2.2.2, hq.2⟩

lemma ModelA2_subset_OuterA2 : ModelA2 ⊆ OuterA2 := fun _ hq =>
  ⟨hq.2, by linarith [hq.1.2.1], by linarith [hq.1.2.2.1], hq.1.2.2.2⟩

lemma ModelA3_subset_OuterA3 : ModelA3 ⊆ OuterA3 := fun _ hq =>
  ⟨hq.1.1, by linarith [hq.1.2.1], hq.1.2.2.1, hq.1.2.2.2, hq.2⟩

/-- Closed-form flattening map `OuterB4Att → Q4`:
`(x, y, z) ↦ (((5 - 3 * z) / 16) • x, (1 / 2) • y)`.
Restricts on `B4Att` literally to `scaleHalfQ4 ∘ gAttHomeo`! -/
def gOuterAttFun (q : P5) : Euc 2 × Euc 2 :=
  (((5 - 3 * q.2.2) / 16) • q.1, (1 / 2 : ℝ) • q.2.1)

/-- Closed-form inverse `Q4 → OuterB4Att`. -/
def gOuterAttInv (p : Euc 2 × Euc 2) : P5 :=
  if supNorm p.1 ≤ 1 / 8 then ((8 : ℝ) • p.1, (2 : ℝ) • p.2, 1)
  else ((1 / supNorm p.1) • p.1, (2 : ℝ) • p.2, (5 - 16 * supNorm p.1) / 3)

lemma gOuterAttFun_eq_scaleHalf_gAttFun (q : P5) :
    gOuterAttFun q = (1 / 2 : ℝ) • gAttFun q := by
  unfold gOuterAttFun gAttFun
  apply Prod.ext
  · change ((5 - 3 * q.2.2) / 16) • q.1 = (1 / 2 : ℝ) • (((5 - 3 * q.2.2) / 8) • q.1)
    rw [smul_smul]; congr 1; ring
  · rfl

/-- Explicit homeomorphism `gOuterAttHomeo : OuterB4Att ≃ₜ Q4` sending `B4Att` identically onto
`scaleHalfQ4 '' Q4` (`{supNorm4 w ≤ 1/2}`) and `OuterB4AttInt` onto `Q4Int`! -/
def gOuterAttHomeo : OuterB4Att ≃ₜ Q4 := by
  have hcont_inv : ContinuousOn gOuterAttInv Q4 := by
    let S₁ : Set (Euc 2 × Euc 2) := {p | supNorm p.1 ≤ 1 / 8}
    let S₂ : Set (Euc 2 × Euc 2) := {p | 1 / 8 ≤ supNorm p.1}
    have hS₁_cl : IsClosed S₁ := isClosed_le (continuous_supNorm.comp continuous_fst) continuous_const
    have hS₂_cl : IsClosed S₂ := isClosed_le continuous_const (continuous_supNorm.comp continuous_fst)
    have hcov : Q4 ⊆ S₁ ∪ S₂ := fun p _ => le_total (supNorm p.1) (1 / 8)
    have hc1 : ContinuousOn gOuterAttInv S₁ := by
      have hf : Continuous (fun p : Euc 2 × Euc 2 => ((8 : ℝ) • p.1, (2 : ℝ) • p.2, (1 : ℝ))) :=
        (continuous_fst.const_smul (8 : ℝ)).prodMk
          ((continuous_snd.const_smul (2 : ℝ)).prodMk continuous_const)
      refine hf.continuousOn.congr fun p hp => ?_
      change supNorm p.1 ≤ 1 / 8 at hp
      change gOuterAttInv p = ((8 : ℝ) • p.1, (2 : ℝ) • p.2, (1 : ℝ))
      unfold gOuterAttInv; rw [ite_eq_left hp]
    have hc2 : ContinuousOn gOuterAttInv S₂ := by
      have hf : ContinuousOn
          (fun p : Euc 2 × Euc 2 =>
            ((1 / supNorm p.1) • p.1, (2 : ℝ) • p.2, (5 - 16 * supNorm p.1) / 3)) S₂ := by
        refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk (continuous_snd.const_smul (2 : ℝ)).continuousOn ?_)
        · exact (continuousOn_const.div (continuous_supNorm.comp continuous_fst).continuousOn
            fun p hp => by
              change (1 / 8 : ℝ) ≤ supNorm p.1 at hp
              change supNorm p.1 ≠ 0; linarith).smul continuousOn_fst
        · exact (continuousOn_const.sub
            (continuousOn_const.mul (continuous_supNorm.comp continuous_fst).continuousOn)).div_const 3
      refine hf.congr fun p hp => ?_
      change gOuterAttInv p = ((1 / supNorm p.1) • p.1, (2 : ℝ) • p.2, (5 - 16 * supNorm p.1) / 3)
      unfold gOuterAttInv
      by_cases hle : supNorm p.1 ≤ 1 / 8
      · have heq : supNorm p.1 = 1 / 8 := le_antisymm hle hp
        rw [ite_eq_left hle, heq]
        apply Prod.ext
        · norm_num
        · apply Prod.ext; rfl; norm_num
      · rw [ite_eq_right hle]
    exact (hc1.union_of_isClosed hc2 hS₁_cl hS₂_cl).mono hcov
  exact
    { toFun := fun q => ⟨gOuterAttFun q.1, by
        have hq := mem_OuterB4Att_iff.mp q.2
        change max (supNorm (((5 - 3 * q.1.2.2) / 16) • q.1.1)) (supNorm ((1 / 2 : ℝ) • q.1.2.1)) ≤ 1
        rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.2.1]),
          supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact max_le (by nlinarith [hq.1, hq.2.2.1, supNorm_nonneg q.1.1]) (by linarith [hq.2.1])⟩
      invFun := fun p => ⟨gOuterAttInv p.1, by
        have hp : supNorm p.1.1 ≤ 1 ∧ supNorm p.1.2 ≤ 1 := max_le_iff.mp p.2
        have hy2 : supNorm ((2 : ℝ) • p.1.2) ≤ 2 := by
          rw [supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        unfold gOuterAttInv
        by_cases h : supNorm p.1.1 ≤ 1 / 8
        · rw [ite_eq_left h]
          refine mem_OuterB4Att_iff.mpr ⟨?_, hy2, by norm_num, le_rfl, Or.inr rfl⟩
          rw [supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        · rw [ite_eq_right h]
          have hpos : 0 < supNorm p.1.1 := by linarith [not_le.mp h]
          have hsn1 : supNorm ((1 / supNorm p.1.1) • p.1.1) = 1 := by
            rw [supNorm_smul, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel (ne_of_gt hpos)]
          exact mem_OuterB4Att_iff.mpr
            ⟨le_of_eq hsn1, hy2, by linarith [hp.1], by linarith [not_le.mp h], Or.inl hsn1⟩⟩
      left_inv := fun q => by
        apply Subtype.ext
        have hq := mem_OuterB4Att_iff.mp q.2
        change gOuterAttInv (gOuterAttFun q.1) = q.1
        unfold gOuterAttInv gOuterAttFun
        have hsn_u : supNorm (((5 - 3 * q.1.2.2) / 16) • q.1.1) =
            (5 - 3 * q.1.2.2) / 16 * supNorm q.1.1 := by
          rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.2.1])]
        have hy_back : (2 : ℝ) • ((1 / 2 : ℝ) • q.1.2.1) = q.1.2.1 := by
          rw [smul_smul]; norm_num
        by_cases hz : q.1.2.2 = 1
        · have hle : supNorm (((5 - 3 * q.1.2.2) / 16) • q.1.1) ≤ 1 / 8 := by
            rw [hsn_u, hz]; linarith [hq.1]
          rw [ite_eq_left hle]
          apply Prod.ext
          · change (8 : ℝ) • (((5 - 3 * q.1.2.2) / 16) • q.1.1) = q.1.1
            rw [hz, smul_smul]; norm_num
          · apply Prod.ext
            · exact hy_back
            · exact hz.symm
        · have hx1 : supNorm q.1.1 = 1 := hq.2.2.2.2.resolve_right hz
          have hgt : ¬ supNorm (((5 - 3 * q.1.2.2) / 16) • q.1.1) ≤ 1 / 8 := by
            rw [hsn_u, hx1, mul_one]
            have hzlt : q.1.2.2 < 1 := lt_of_le_of_ne hq.2.2.2.1 hz
            linarith
          rw [ite_eq_right hgt, hsn_u, hx1, mul_one]
          have hc : (5 - 3 * q.1.2.2) / 16 ≠ 0 := by linarith [hq.2.2.2.1]
          apply Prod.ext
          · change (1 / ((5 - 3 * q.1.2.2) / 16)) • (((5 - 3 * q.1.2.2) / 16) • q.1.1) = q.1.1
            rw [smul_smul, one_div_mul_cancel hc, one_smul]
          · apply Prod.ext
            · exact hy_back
            · ring
      right_inv := fun p => by
        apply Subtype.ext
        change gOuterAttFun (gOuterAttInv p.1) = p.1
        unfold gOuterAttInv gOuterAttFun
        have hy_back : (1 / 2 : ℝ) • ((2 : ℝ) • p.1.2) = p.1.2 := by
          rw [smul_smul]; norm_num
        by_cases h : supNorm p.1.1 ≤ 1 / 8
        · rw [ite_eq_left h]
          apply Prod.ext
          · rw [smul_smul]; norm_num
          · exact hy_back
        · rw [ite_eq_right h]
          have hpos : 0 < supNorm p.1.1 := by linarith [not_le.mp h]
          apply Prod.ext
          · rw [smul_smul]
            have hm : (5 - 3 * ((5 - 16 * supNorm p.1.1) / 3)) / 16 * (1 / supNorm p.1.1) = 1 := by
              field_simp [ne_of_gt hpos]; ring
            rw [hm, one_smul]
          · exact hy_back
      continuous_toFun := continuous_induced_rng.mpr <|
        (((continuous_const.sub (continuous_const.mul
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).div_const 16).smul
          (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).const_smul (1 / 2 : ℝ))
      continuous_invFun := continuous_induced_rng.mpr
        (continuousOn_iff_continuous_domRestrict.mp hcont_inv) }

lemma gOuterAttHomeo_on_B4Att {q : P5} (hAtt : q ∈ B4Att) :
    gOuterAttHomeo ⟨q, B4Att_subset_OuterB4Att hAtt⟩ = scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩) :=
  Subtype.ext (gOuterAttFun_eq_scaleHalf_gAttFun q)

lemma gOuterAttHomeo_mem_half_iff (q : OuterB4Att) :
    supNorm4 (gOuterAttHomeo q).1 ≤ 1 / 2 ↔ q.1 ∈ B4Att := by
  have hq := mem_OuterB4Att_iff.mp q.2
  change max (supNorm (((5 - 3 * q.1.2.2) / 16) • q.1.1)) (supNorm ((1 / 2 : ℝ) • q.1.2.1)) ≤ 1 / 2 ↔
    q.1 ∈ B4Att
  rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.2.1]),
    supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), max_le_iff]
  constructor
  · rintro ⟨hu, hv⟩
    have hy1 : supNorm q.1.2.1 ≤ 1 := by linarith
    have hzm1 : -1 ≤ q.1.2.2 := by
      rcases hq.2.2.2.2 with hx1 | hz1
      · rw [hx1, mul_one] at hu; linarith
      · linarith
    exact ⟨mem_Q5_iff.mpr ⟨hq.1, hy1, hzm1, hq.2.2.2.1⟩, hq.2.2.2.2⟩
  · intro hAtt
    have hq5 := mem_Q5_iff.mp hAtt.1
    exact ⟨by nlinarith [hq5.1, hq5.2.2.1, supNorm_nonneg q.1.1], by linarith [hq5.2.1]⟩

lemma gOuterAttHomeo_lt_half_iff (q : OuterB4Att) :
    supNorm4 (gOuterAttHomeo q).1 < 1 / 2 ↔ q.1 ∈ B4Att ∧ q.1 ∉ B4Top := by
  have hq := mem_OuterB4Att_iff.mp q.2
  change max (supNorm (((5 - 3 * q.1.2.2) / 16) • q.1.1)) (supNorm ((1 / 2 : ℝ) • q.1.2.1)) < 1 / 2 ↔
    q.1 ∈ B4Att ∧ q.1 ∉ B4Top
  rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.2.1]),
    supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), max_lt_iff]
  constructor
  · rintro ⟨hu, hv⟩
    have hAtt : q.1 ∈ B4Att := (gOuterAttHomeo_mem_half_iff q).mp
      (by
        change max (supNorm (((5 - 3 * q.1.2.2) / 16) • q.1.1)) (supNorm ((1 / 2 : ℝ) • q.1.2.1)) ≤ 1 / 2
        rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.2.1]),
          supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact max_le (le_of_lt hu) (le_of_lt hv))
    refine ⟨hAtt, fun hTop => ?_⟩
    rcases hTop.2 with hy1 | hzm1
    · linarith
    · have hx1 : supNorm q.1.1 = 1 := hAtt.2.resolve_right (by linarith)
      rw [hzm1, hx1] at hu; norm_num at hu
  · rintro ⟨hAtt, hNotTop⟩
    have hq5 := mem_Q5_iff.mp hAtt.1
    have hy_lt : supNorm q.1.2.1 < 1 := lt_of_le_of_ne hq5.2.1 fun hy1 => hNotTop ⟨hAtt.1, Or.inl hy1⟩
    have hz_gt : -1 < q.1.2.2 := lt_of_le_of_ne hq5.2.2.1 fun hzm1 => hNotTop ⟨hAtt.1, Or.inr hzm1.symm⟩
    refine ⟨?_, by linarith⟩
    rcases hAtt.2 with hx1 | hz1
    · rw [hx1, mul_one]; linarith
    · rw [hz1]; nlinarith [hq5.1, supNorm_nonneg q.1.1]

lemma gOuterAttHomeo_eq_half_iff (q : OuterB4Att) :
    supNorm4 (gOuterAttHomeo q).1 = 1 / 2 ↔ q.1 ∈ B4Att ∧ q.1 ∈ B4Top := by
  constructor
  · intro heq
    have hAtt : q.1 ∈ B4Att := (gOuterAttHomeo_mem_half_iff q).mp (le_of_eq heq)
    have hTop : q.1 ∈ B4Top := by
      by_contra hNotTop
      have hlt := (gOuterAttHomeo_lt_half_iff q).mpr ⟨hAtt, hNotTop⟩
      linarith
    exact ⟨hAtt, hTop⟩
  · rintro ⟨hAtt, hTop⟩
    have hle := (gOuterAttHomeo_mem_half_iff q).mpr hAtt
    have hge : ¬ supNorm4 (gOuterAttHomeo q).1 < 1 / 2 := fun hlt =>
      ((gOuterAttHomeo_lt_half_iff q).mp hlt).2 hTop
    linarith

lemma gOuterAttHomeo_mem_Q4Int_iff (q : OuterB4Att) :
    (gOuterAttHomeo q).1 ∈ Q4Int ↔ q.1 ∈ OuterB4AttInt := by
  have hq := mem_OuterB4Att_iff.mp q.2
  change max (supNorm (((5 - 3 * q.1.2.2) / 16) • q.1.1)) (supNorm ((1 / 2 : ℝ) • q.1.2.1)) < 1 ↔
    q.1 ∈ OuterB4Att ∧ supNorm q.1.2.1 < 2 ∧ (supNorm q.1.1 = 1 → -(11 / 3 : ℝ) < q.1.2.2)
  rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.2.1]),
    supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), max_lt_iff]
  constructor
  · rintro ⟨hu, hv⟩
    refine ⟨q.2, by linarith, fun hx1 => ?_⟩
    rw [hx1, mul_one] at hu; linarith
  · rintro ⟨_, hy, hz⟩
    refine ⟨?_, by linarith⟩
    rcases hq.2.2.2.2 with hx1 | hz1
    · rw [hx1, mul_one]; linarith [hz hx1]
    · rw [hz1]; nlinarith [hq.1, supNorm_nonneg q.1.1]

/-- Outer annulus `{w : Q4 | 1/2 ≤ supNorm4 w.1}` inside `Q4`. -/
abbrev Q4OuterAnnulus : Set Q4 := {w : Q4 | 1 / 2 ≤ supNorm4 w.1}

/-- Inner half-cube `{w : Q4 | supNorm4 w.1 ≤ 1/2}` inside `Q4`. -/
abbrev Q4InnerHalf : Set Q4 := {w : Q4 | supNorm4 w.1 ≤ 1 / 2}

lemma isClosed_Q4OuterAnnulus : IsClosed Q4OuterAnnulus :=
  isClosed_le continuous_const (continuous_supNorm4.comp continuous_subtype_val)

lemma isClosed_Q4InnerHalf : IsClosed Q4InnerHalf :=
  isClosed_le (continuous_supNorm4.comp continuous_subtype_val) continuous_const

/-- Exact homeomorphism `Q4 ≃ₜ Q4InnerHalf` via `scaleHalfQ4`. -/
def scaleHalfQ4Homeo : Q4 ≃ₜ Q4InnerHalf where
  toFun w := ⟨scaleHalfQ4 w, by
    change supNorm4 ((1 / 2 : ℝ) • w.1) ≤ 1 / 2
    rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [show supNorm4 w.1 ≤ 1 from w.2]⟩
  invFun u := ⟨(2 : ℝ) • u.1.1, by
    change supNorm4 ((2 : ℝ) • u.1.1) ≤ 1
    rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [show supNorm4 u.1.1 ≤ 1 / 2 from u.2]⟩
  left_inv w := Subtype.ext (by
    change (2 : ℝ) • ((1 / 2 : ℝ) • w.1) = w.1
    rw [smul_smul]; norm_num)
  right_inv u := Subtype.ext (Subtype.ext (by
    change (1 / 2 : ℝ) • ((2 : ℝ) • u.1.1) = u.1.1
    rw [smul_smul]; norm_num))
  continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
    ((continuous_subtype_val).const_smul (1 / 2 : ℝ)))
  continuous_invFun := continuous_induced_rng.mpr
    ((continuous_subtype_val.comp continuous_subtype_val).const_smul (2 : ℝ))

/-- **Gluing an Inner Top 4-Ball (`B1_in ≃ₜ B4Top`) With an Outer Collar (`C_out ≃ₜ Q4OuterAnnulus`)
Along the Equator `B4Att ∩ B4Top` Into a Closed 4-Ball `B1 := B1_in ∪ C_out ≃ₜ Q4`**:
Uses `gTopAligned_eq_gAtt_on_inter` so that the glued homeomorphism matches `scaleHalfQ4 ∘ gTopAligned`
on `B1_in` and `eCol.symm` on `C_out` identically! -/
def glueInnerB4TopWithOuterCollar
    {M₁ : Type*} [TopologicalSpace M₁]
    (B1_in C_out : Set M₁) (hIn_cl : IsClosed B1_in) (hOut_cl : IsClosed C_out)
    (eTop : B4Top ≃ₜ B1_in) (eCol : Q4OuterAnnulus ≃ₜ C_out)
    (hInter : ∀ (m : M₁) (hIn : m ∈ B1_in) (hOut : m ∈ C_out),
      ∃ hAtt : (eTop.symm ⟨m, hIn⟩).1 ∈ B4Att,
        (eCol.symm ⟨m, hOut⟩).1 = scaleHalfQ4 (gAttHomeo ⟨(eTop.symm ⟨m, hIn⟩).1, hAtt⟩))
    (hSeam : ∀ (q : P5) (hAtt : q ∈ B4Att) (hTop : q ∈ B4Top),
      (eTop ⟨q, hTop⟩).1 =
        (eCol ⟨scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩), by
          change 1 / 2 ≤ supNorm4 ((1 / 2 : ℝ) • (gAttHomeo ⟨q, hAtt⟩).1)
          have hbd : supNorm4 (gAttHomeo ⟨q, hAtt⟩).1 = 1 := gAttFun_mem_Q4Bdry_of_inter hAtt hTop
          rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), hbd]
          norm_num⟩).1) :
    (B1_in ∪ C_out : Set M₁) ≃ₜ Q4 := by
  classical
  let fwd : (B1_in ∪ C_out : Set M₁) → Q4 := fun m =>
    if hIn : m.1 ∈ B1_in then scaleHalfQ4 (gTopAligned (eTop.symm ⟨m.1, hIn⟩))
    else (eCol.symm ⟨m.1, m.2.resolve_left hIn⟩).1
  let bwd : Q4 → (B1_in ∪ C_out : Set M₁) := fun w =>
    if hle : supNorm4 w.1 ≤ 1 / 2 then
      ⟨(eTop (gTopAligned.symm (scaleHalfQ4Homeo.symm ⟨w, hle⟩))).1,
        Or.inl (eTop _).2⟩
    else
      ⟨(eCol ⟨w, le_of_not_ge hle⟩).1, Or.inr (eCol _).2⟩
  have hfwd_on_C_out : ∀ (m : (B1_in ∪ C_out : Set M₁)) (hOut : m.1 ∈ C_out),
      fwd m = (eCol.symm ⟨m.1, hOut⟩).1 := by
    intro m hOut
    dsimp only [fwd]
    by_cases hIn : m.1 ∈ B1_in
    · rw [dite_eq_left hIn]
      obtain ⟨hAtt, hEq⟩ := hInter m.1 hIn hOut
      rw [hEq]
      apply Subtype.ext
      change (1 / 2 : ℝ) • (gTopAligned (eTop.symm ⟨m.1, hIn⟩)).1 =
        (1 / 2 : ℝ) • (gAttHomeo ⟨(eTop.symm ⟨m.1, hIn⟩).1, hAtt⟩).1
      rw [gTopAligned_eq_gAtt_on_inter hAtt (eTop.symm ⟨m.1, hIn⟩).2]
    · rw [dite_eq_right hIn]
  have hbwd_on_outer : ∀ (w : Q4) (hge : 1 / 2 ≤ supNorm4 w.1),
      bwd w = ⟨(eCol ⟨w, hge⟩).1, Or.inr (eCol ⟨w, hge⟩).2⟩ := by
    intro w hge
    dsimp only [bwd]
    by_cases hle : supNorm4 w.1 ≤ 1 / 2
    · rw [dite_eq_left hle]
      have hhalf : supNorm4 w.1 = 1 / 2 := le_antisymm hle hge
      set u : Q4 := scaleHalfQ4Homeo.symm ⟨w, hle⟩
      have hu_bdry : supNorm4 u.1 = 1 := by
        change supNorm4 ((2 : ℝ) • w.1) = 1
        rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 2), hhalf]; norm_num
      set q : B4Top := gTopAligned.symm u
      have hq_att : q.1 ∈ B4Att := by
        have htop_bdry : (gTopHomeo q).1 ∈ Q4Bdry := by
          have hu_eq : (hMuHomeo (gTopHomeo q)).1 = u.1 := by
            change (gTopAligned (gTopAligned.symm u)).1 = u.1
            rw [gTopAligned.apply_symm_apply]
          have hnorm_eq : supNorm4 (hMuHomeo (gTopHomeo q)).1 = supNorm4 (gTopHomeo q).1 :=
            radialExtendHomeo_norm supNorm4 supNorm4 continuous_supNorm4 continuous_supNorm4
              supNorm4_nonneg supNorm4_nonneg (fun _ => supNorm4_eq_zero) (fun _ => supNorm4_eq_zero)
              (fun hc => supNorm4_smul hc) (fun hc => supNorm4_smul hc)
              2 2 norm_le_two_mul_supNorm4 norm_le_two_mul_supNorm4 hMuBdryHomeo (gTopHomeo q)
          change supNorm4 (gTopHomeo q).1 = 1
          rw [← hnorm_eq, hu_eq, hu_bdry]
        have hq5 := mem_Q5_iff.mp q.2.1
        change max (supNorm q.1.1) (supNorm (((5 + 3 * q.1.2.2) / 8) • q.1.2.1)) = 1 at htop_bdry
        rw [supNorm_smul, abs_of_nonneg (by linarith [hq5.2.2.1])] at htop_bdry
        rcases max_choice (supNorm q.1.1) ((5 + 3 * q.1.2.2) / 8 * supNorm q.1.2.1) with hm | hm
        · rw [hm] at htop_bdry; exact ⟨q.2.1, Or.inl htop_bdry⟩
        · rw [hm] at htop_bdry
          have hz1 : q.1.2.2 = 1 := by nlinarith [hq5.2.1, hq5.2.2.2, supNorm_nonneg q.1.2.1]
          exact ⟨q.2.1, Or.inr hz1⟩
      have hscale : scaleHalfQ4 (gAttHomeo ⟨q.1, hq_att⟩) = w := by
        apply Subtype.ext
        change (1 / 2 : ℝ) • (gAttHomeo ⟨q.1, hq_att⟩).1 = w.1
        rw [← gTopAligned_eq_gAtt_on_inter hq_att q.2]
        have huq : (gTopAligned q).1 = u.1 := congrArg Subtype.val (gTopAligned.apply_symm_apply u)
        rw [huq]
        change (1 / 2 : ℝ) • ((2 : ℝ) • w.1) = w.1
        rw [smul_smul]; norm_num
      apply Subtype.ext
      have hs := hSeam q.1 hq_att q.2
      have hbd_q : supNorm4 (gAttHomeo ⟨q.1, hq_att⟩).1 = 1 := gAttFun_mem_Q4Bdry_of_inter hq_att q.2
      have hsub : (⟨scaleHalfQ4 (gAttHomeo ⟨q.1, hq_att⟩), by
          change 1 / 2 ≤ supNorm4 ((1 / 2 : ℝ) • (gAttHomeo ⟨q.1, hq_att⟩).1)
          rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), hbd_q]
          norm_num⟩ : Q4OuterAnnulus) = ⟨w, hge⟩ := Subtype.ext hscale
      rw [hsub] at hs
      exact hs
    · rw [dite_eq_right hle]
  have hleft : ∀ m : (B1_in ∪ C_out : Set M₁), bwd (fwd m) = m := by
    intro m
    by_cases hIn : m.1 ∈ B1_in
    · dsimp only [fwd]; rw [dite_eq_left hIn]
      have hle : supNorm4 (scaleHalfQ4 (gTopAligned (eTop.symm ⟨m.1, hIn⟩))).1 ≤ 1 / 2 :=
        (scaleHalfQ4Homeo (gTopAligned (eTop.symm ⟨m.1, hIn⟩))).2
      dsimp only [bwd]; rw [dite_eq_left hle]
      apply Subtype.ext
      have hs : scaleHalfQ4Homeo.symm ⟨scaleHalfQ4 (gTopAligned (eTop.symm ⟨m.1, hIn⟩)), hle⟩ =
          gTopAligned (eTop.symm ⟨m.1, hIn⟩) :=
        scaleHalfQ4Homeo.symm_apply_apply _
      change (eTop (gTopAligned.symm (scaleHalfQ4Homeo.symm _))).1 = m.1
      rw [hs, gTopAligned.symm_apply_apply]
      exact congrArg Subtype.val (eTop.apply_symm_apply ⟨m.1, hIn⟩)
    · have hOut : m.1 ∈ C_out := m.2.resolve_left hIn
      rw [hfwd_on_C_out m hOut, hbwd_on_outer _ (eCol.symm ⟨m.1, hOut⟩).2]
      apply Subtype.ext
      change (eCol (eCol.symm ⟨m.1, hOut⟩)).1 = m.1
      exact congrArg Subtype.val (eCol.apply_symm_apply ⟨m.1, hOut⟩)
  have hright : ∀ w : Q4, fwd (bwd w) = w := by
    intro w
    by_cases hle : supNorm4 w.1 ≤ 1 / 2
    · dsimp only [bwd]; rw [dite_eq_left hle]
      have hIn : (eTop (gTopAligned.symm (scaleHalfQ4Homeo.symm ⟨w, hle⟩))).1 ∈ B1_in := (eTop _).2
      dsimp only [fwd]; rw [dite_eq_left hIn]
      have he : eTop.symm ⟨(eTop (gTopAligned.symm (scaleHalfQ4Homeo.symm ⟨w, hle⟩))).1, hIn⟩ =
          gTopAligned.symm (scaleHalfQ4Homeo.symm ⟨w, hle⟩) := eTop.symm_apply_apply _
      rw [he, gTopAligned.apply_symm_apply]
      exact congrArg Subtype.val (scaleHalfQ4Homeo.apply_symm_apply ⟨w, hle⟩)
    · have hge : 1 / 2 ≤ supNorm4 w.1 := le_of_not_ge hle
      rw [hbwd_on_outer w hge, hfwd_on_C_out _ (eCol ⟨w, hge⟩).2]
      exact congrArg Subtype.val (eCol.symm_apply_apply ⟨w, hge⟩)
  have hcont_fwd : Continuous fwd := by
    let A₁ : Set (B1_in ∪ C_out : Set M₁) := {m | m.1 ∈ B1_in}
    let A₂ : Set (B1_in ∪ C_out : Set M₁) := {m | m.1 ∈ C_out}
    have hA₁ : IsClosed A₁ := hIn_cl.preimage continuous_subtype_val
    have hA₂ : IsClosed A₂ := hOut_cl.preimage continuous_subtype_val
    have hcov : A₁ ∪ A₂ = Set.univ := by
      ext m; simp only [mem_union, mem_univ, iff_true, A₁, A₂, mem_ofPred_eq]; exact m.2
    have hc1 : ContinuousOn fwd A₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : A₁.domRestrict fwd = fun m : A₁ =>
          (scaleHalfQ4Homeo (gTopAligned (eTop.symm ⟨m.1.1, m.2⟩))).1 := by
        apply funext; intro m
        have hm1 : m.1.1 ∈ B1_in := m.2
        change (if hIn : m.1.1 ∈ B1_in then _ else _) = _
        rw [dite_eq_left hm1]; rfl
      rw [heq]
      exact continuous_subtype_val.comp (scaleHalfQ4Homeo.continuous.comp (gTopAligned.continuous.comp
        (eTop.symm.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun m => m.2)))))
    have hc2 : ContinuousOn fwd A₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : A₂.domRestrict fwd = fun m : A₂ => (eCol.symm ⟨m.1.1, m.2⟩).1 := by
        apply funext; intro m; change fwd m.1 = _; exact hfwd_on_C_out m.1 m.2
      rw [heq]
      exact continuous_subtype_val.comp (eCol.symm.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun m => m.2)))
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : fwd ⁻¹' S = (A₁ ∩ fwd ⁻¹' S) ∪ (A₂ ∩ fwd ⁻¹' S) := by
      ext m
      have hm : m ∈ A₁ ∪ A₂ := hcov.symm ▸ mem_univ m
      simp only [mem_union, mem_inter_iff, mem_preimage]; rcases hm with h | h <;> tauto
    rw [hEq]
    exact (hc1.preimage_isClosed_of_isClosed hA₁ hS).union (hc2.preimage_isClosed_of_isClosed hA₂ hS)
  have hcont_bwd : Continuous bwd := by
    have hcov : Q4InnerHalf ∪ Q4OuterAnnulus = Set.univ := by
      ext w; simp only [mem_union, mem_univ, iff_true, Q4InnerHalf, Q4OuterAnnulus, mem_ofPred_eq]
      exact le_total _ _
    have hc1 : ContinuousOn bwd Q4InnerHalf := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : Q4InnerHalf.domRestrict bwd = fun u : Q4InnerHalf =>
          (⟨(eTop (gTopAligned.symm (scaleHalfQ4Homeo.symm u))).1, Or.inl (eTop _).2⟩ :
            (B1_in ∪ C_out : Set M₁)) := by
        apply funext; intro u
        have hu1 : supNorm4 u.1.1 ≤ 1 / 2 := u.2
        change (if hle : supNorm4 u.1.1 ≤ 1 / 2 then _ else _) = _
        rw [dite_eq_left hu1]
      rw [heq]
      exact Continuous.subtype_mk (continuous_subtype_val.comp (eTop.continuous.comp
        (gTopAligned.symm.continuous.comp scaleHalfQ4Homeo.symm.continuous))) _
    have hc2 : ContinuousOn bwd Q4OuterAnnulus := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : Q4OuterAnnulus.domRestrict bwd = fun u : Q4OuterAnnulus =>
          (⟨(eCol u).1, Or.inr (eCol u).2⟩ : (B1_in ∪ C_out : Set M₁)) := by
        apply funext; intro u; change bwd u.1 = _; exact hbwd_on_outer u.1 u.2
      rw [heq]
      exact Continuous.subtype_mk (continuous_subtype_val.comp eCol.continuous) _
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : bwd ⁻¹' S = (Q4InnerHalf ∩ bwd ⁻¹' S) ∪ (Q4OuterAnnulus ∩ bwd ⁻¹' S) := by
      ext w
      have hw : w ∈ Q4InnerHalf ∪ Q4OuterAnnulus := hcov.symm ▸ mem_univ w
      simp only [mem_union, mem_inter_iff, mem_preimage]; rcases hw with h | h <;> tauto
    rw [hEq]
    exact (hc1.preimage_isClosed_of_isClosed isClosed_Q4InnerHalf hS).union
      (hc2.preimage_isClosed_of_isClosed isClosed_Q4OuterAnnulus hS)
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_bwd }

end Part1OuterCollar4BallModel

/-! ## Part 2 — Purely Topological 5D Geometric Cancellation Builder (`Topological23HandleCobordism5D`) -/

section Part2TopologicalGeometricCancelBuilder

/-- **Minimal Aligned 5D Geometric 2/3-Handle Cancellation Package
(`GeometricCancelling23PairData W M₀ M_mid M₁ ι κ`)**:
Captures the exact purely topological geometry on `W = W_lo ∪ W_hi` (**ZERO smooth structure on `W`**)
after the middle-level Whitney isotopy `F` (absorbed in-place) and normal-tube shrinking have paired
every 2-handle `H2 i` with a unique cancelling 3-handle `H3 (perm i)` along the northern belt cap
`ModelH2 ∩ ModelH3` (`z = 1/3`), with outer attaching collar `outerAtt i : OuterB4Att → M₀` and
exterior base-to-top through-identification `ψ_ext` outside the inner 4-balls `B_in i`!
Automatically builds `B`, `chartB`, `B1`, `chartB1`, `extBaseIso`, and ALL 14 compatibility &
seam-exclusivity fields of `Topological23HandleCobordism5D`! -/
structure GeometricCancelling23PairData
    (W M₀ M_mid M₁ ι κ : Type*)
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [TopologicalSpace M_mid] [TopologicalSpace M₁] [T2Space M₁] where
  W_lo : Set W
  W_hi : Set W
  isClosed_W_lo : IsClosed W_lo
  isClosed_W_hi : IsClosed W_hi
  cover_W : W_lo ∪ W_hi = Set.univ
  lo : Lower2HandleCobordism5D W_lo M₀ M_mid ι
  hi : Upper3HandleCobordism5D W_hi M_mid M₁ κ
  mid_agree : ∀ m : M_mid, (lo.topEmb m).1 = (hi.botEmb m).1
  perm : ι ≃ κ
  /-- Outer attaching 4-ball embeddings `outerAtt i : OuterB4Att → M₀` (extending `lo.attach2 i` on
  `ModelA2` and `hi.attach3 (perm i)` on `ModelA3`). -/
  outerAtt : ι → OuterB4Att → M₀
  continuous_outerAtt : ∀ i, Continuous (outerAtt i)
  injective_outerAtt : ∀ i, Function.Injective (outerAtt i)
  disjoint_outerAtt : Pairwise (Disjoint on fun i => Set.range (outerAtt i))
  locallyFinite_outerAtt : LocallyFinite (fun i => Set.range (outerAtt i))
  isOpen_outerAttInt : ∀ i, IsOpen (outerAtt i '' {q : OuterB4Att | q.1 ∈ OuterB4AttInt})
  /-- Inner top 4-ball embeddings `innerTop i : B4Top → M₁` (surgered roof of `H2 i ∪ H3 (perm i)`). -/
  innerTop : ι → B4Top → M₁
  continuous_innerTop : ∀ i, Continuous (innerTop i)
  injective_innerTop : ∀ i, Function.Injective (innerTop i)
  disjoint_innerTop : Pairwise (Disjoint on fun i => Set.range (innerTop i))
  locallyFinite_innerTop : LocallyFinite (fun i => Set.range (innerTop i))
  /-- Exterior identification `ψ_ext` of `M₀ \ ⋃ i, int(B_in i)` with `M₁ \ ⋃ i, int(B1_in i)`
  given by the direct flow `collarLo(m, 1/3) = collarHi(m₁, 0)` outside the cancelling handles. -/
  extHalfIso :
    ((⋃ i, outerAtt i '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀) ≃ₜ
    ((⋃ i, innerTop i '' {q : B4Top | q.1 ∉ B4Att})ᶜ : Set M₁)
  /-- Openness of the interior of each glued top 4-ball `B1 i` in `M₁` (guaranteed automatically on
  any topological 4-manifold by 4D Invariance of Domain, or directly from smooth/model charts). -/
  isOpen_B1_int : ∀ i,
    IsOpen (innerTop i '' {q : B4Top | q.1 ∉ B4Att} ∪
      (Subtype.val : ((⋃ k, innerTop k '' {q : B4Top | q.1 ∉ B4Att})ᶜ : Set M₁) → M₁) ''
        (extHalfIso '' {m : ((⋃ k, outerAtt k '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀) |
          ∃ q : OuterB4Att, q.1 ∈ OuterB4AttInt ∧ outerAtt i q = m.1}))
  /-- `extHalfIso` agrees with `innerTop i ∘ outerAtt i⁻¹` along the equator `B4Att ∩ B4Top`. -/
  extHalfIso_equator : ∀ (i : ι) (q : P5) (hAtt : q ∈ B4Att) (hTop : q ∈ B4Top)
      (hm : outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩ ∈
        ((⋃ k, outerAtt k '' {r : OuterB4Att | r.1 ∈ B4Att ∧ r.1 ∉ B4Top})ᶜ : Set M₀)),
    (extHalfIso ⟨outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, hm⟩).1 = (innerTop i ⟨q, hTop⟩)
  /-- `outerAtt i` extends `lo.attach2 i` on `ModelA2`. -/
  attach2_eq_outerAtt : ∀ (i : ι) (q : ModelA2) (hAtt : q.1 ∈ B4Att),
    (lo.attach2 i q).1 = outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩
  /-- `H2 i` and `H3 (perm i)` meet along `ModelH2 ∩ ModelH3` (`z = 1/3`). -/
  attach3_south_on_belt2 : ∀ (i : ι) (q : P5) (h2 : q ∈ ModelH2) (h3 : q ∈ ModelH3),
    ((lo.h2Chart i).symm ⟨q, h2⟩).1.1 = ((hi.h3Chart (perm i)).symm ⟨q, h3⟩).1.1
  /-- `H3 (perm i)` attaches to `collarLo(·, 1/3)` along `outerAtt i` on `B4Att ∩ ModelH3`. -/
  attach3_north_on_lower : ∀ (i : ι) (q : P5) (h3 : q ∈ ModelH3) (hAtt : q ∈ B4Att),
    ((hi.h3Chart (perm i)).symm ⟨q, h3⟩).1.1 =
      (lo.collarLoHomeo.symm
        (outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1
  /-- Unattached belt of `H2 i` (`ModelH2 ∩ B4Top`) meets `collarHi(·, 0)` along `innerTop i`. -/
  belt2_south_on_upper : ∀ (i : ι) (q : P5) (h2 : q ∈ ModelH2) (hTop : q ∈ B4Top),
    ((lo.h2Chart i).symm ⟨q, h2⟩).1.1 =
      (hi.collarHiHomeo.symm (innerTop i ⟨q, hTop⟩, 0)).1.1
  /-- Belt of `H3 (perm i)` (`ModelH3 ∩ B4Top`) meets `collarHi(·, 0)` along `innerTop i`. -/
  belt3_on_upper : ∀ (i : ι) (q : P5) (h3 : q ∈ ModelH3) (hTop : q ∈ B4Top),
    ((hi.h3Chart (perm i)).symm ⟨q, h3⟩).1.1 =
      (hi.collarHiHomeo.symm (innerTop i ⟨q, hTop⟩, 0)).1.1
  /-- Outside `⋃ i, int(B_in i)`, `collarHi(·, 0)` meets `collarLo(·, 1/3)` via `extHalfIso`. -/
  collar_glue_extHalf :
    ∀ (m : ((⋃ i, outerAtt i '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀)),
      (hi.collarHiHomeo.symm ((extHalfIso m).1, 0)).1.1 =
        (lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1
  /-- Exact 6 seam-exclusivity properties in `W`: -/
  inter_lower_H2 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH2),
    (lo.collarLoHomeo.symm (m, t)).1.1 = ((lo.h2Chart i).symm q).1.1 →
      ∃ hAtt : q.1 ∈ B4Att, t.1 = 1 / 3 ∧ m = outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩
  inter_lower_H3 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH3),
    (lo.collarLoHomeo.symm (m, t)).1.1 = ((hi.h3Chart (perm i)).symm q).1.1 →
      ∃ hAtt : q.1 ∈ B4Att, t.1 = 1 / 3 ∧ m = outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hAtt⟩
  inter_H2_H3 : ∀ (i k : ι) (q₂ : ModelH2) (q₃ : ModelH3),
    ((lo.h2Chart i).symm q₂).1.1 = ((hi.h3Chart (perm k)).symm q₃).1.1 → i = k ∧ q₂.1 = q₃.1
  inter_upper_H2 : ∀ (i : ι) (m₁ : M₁) (s : unitInterval) (q : ModelH2),
    (hi.collarHiHomeo.symm (m₁, s)).1.1 = ((lo.h2Chart i).symm q).1.1 →
      ∃ hTop : q.1 ∈ B4Top, s = 0 ∧ m₁ = innerTop i ⟨q.1, hTop⟩
  inter_upper_H3 : ∀ (i : ι) (m₁ : M₁) (s : unitInterval) (q : ModelH3),
    (hi.collarHiHomeo.symm (m₁, s)).1.1 = ((hi.h3Chart (perm i)).symm q).1.1 →
      ∃ hTop : q.1 ∈ B4Top, s = 0 ∧ m₁ = innerTop i ⟨q.1, hTop⟩
  inter_lower_upper : ∀ (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (m₁ : M₁) (s : unitInterval),
    (lo.collarLoHomeo.symm (m, t)).1.1 = (hi.collarHiHomeo.symm (m₁, s)).1.1 →
      t.1 = 1 / 3 ∧ s = 0 ∧
      ∃ (hm : m ∈ ((⋃ i, outerAtt i '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ : Set M₀)),
        m₁ = (extHalfIso ⟨m, hm⟩).1

namespace GeometricCancelling23PairData

variable {W M₀ M_mid M₁ ι κ : Type*}
variable [TopologicalSpace W] [T2Space W]
variable [TopologicalSpace M₀] [T2Space M₀]
variable [TopologicalSpace M_mid]
variable [TopologicalSpace M₁] [T2Space M₁]

/-- Closed base 4-ball `B i = Set.range (outerAtt i) ⊆ M₀`. -/
abbrev B (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) : Set M₀ :=
  Set.range (D.outerAtt i)

lemma isClosed_B (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) :
    IsClosed (D.B i) :=
  (isCompact_range (D.continuous_outerAtt i)).isClosed

/-- Base 4-ball chart `chartB i : B i ≃ₜ Q4` built directly from `outerAtt i` and `gOuterAttHomeo`! -/
def chartB (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) : D.B i ≃ₜ Q4 := by
  let e : OuterB4Att ≃ₜ D.B i :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective (D.outerAtt i) (D.injective_outerAtt i))
      (continuous_induced_rng.mpr (D.continuous_outerAtt i))
  exact e.symm.trans gOuterAttHomeo

lemma chartB_symm_apply (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) (w : Q4) :
    ((D.chartB i).symm w).1 = D.outerAtt i (gOuterAttHomeo.symm w) := rfl

lemma outerAtt_eq_chartB_symm (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (i : ι) (q : OuterB4Att) :
    D.outerAtt i q = ((D.chartB i).symm (gOuterAttHomeo q)).1 := by
  rw [chartB_symm_apply, gOuterAttHomeo.symm_apply_apply]

lemma isOpen_intB (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) :
    IsOpen {m : M₀ | ∃ h : m ∈ D.B i, (D.chartB i ⟨m, h⟩).1 ∈ Q4Int} := by
  have hEq : {m : M₀ | ∃ h : m ∈ D.B i, (D.chartB i ⟨m, h⟩).1 ∈ Q4Int} =
      D.outerAtt i '' {q : OuterB4Att | q.1 ∈ OuterB4AttInt} := by
    ext m
    constructor
    · rintro ⟨hm, hInt⟩
      set w := D.chartB i ⟨m, hm⟩
      set q := gOuterAttHomeo.symm w
      have hmq : D.outerAtt i q = m := by
        have h1 := D.chartB_symm_apply i w
        change ((D.chartB i).symm (D.chartB i ⟨m, hm⟩)).1 = D.outerAtt i q at h1
        rw [(D.chartB i).symm_apply_apply] at h1
        exact h1.symm
      refine ⟨q, ?_, hmq⟩
      change q.1 ∈ OuterB4AttInt
      rw [← gOuterAttHomeo_mem_Q4Int_iff q, gOuterAttHomeo.apply_symm_apply]
      exact hInt
    · rintro ⟨q, hqInt, rfl⟩
      refine ⟨⟨q, rfl⟩, ?_⟩
      have hchart : D.chartB i ⟨D.outerAtt i q, ⟨q, rfl⟩⟩ = gOuterAttHomeo q := by
        apply (D.chartB i).symm.injective
        rw [(D.chartB i).symm_apply_apply]
        exact Subtype.ext (D.outerAtt_eq_chartB_symm i q)
      rw [hchart]
      exact (gOuterAttHomeo_mem_Q4Int_iff q).mpr hqInt
  rw [hEq]
  exact D.isOpen_outerAttInt i

/-- Exterior half-domain `M₀ \ ⋃ i, int(B_in i)`. -/
abbrev ExtHalfM0 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) : Set M₀ :=
  (⋃ i, D.outerAtt i '' {q : OuterB4Att | q.1 ∈ B4Att ∧ q.1 ∉ B4Top})ᶜ

/-- Exterior half-codomain `M₁ \ ⋃ i, int(B1_in i)`. -/
abbrev ExtHalfM1 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) : Set M₁ :=
  (⋃ i, D.innerTop i '' {q : B4Top | q.1 ∉ B4Att})ᶜ

lemma chartB_symm_mem_ExtHalfM0 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (i : ι) (w : Q4OuterAnnulus) :
    ((D.chartB i).symm w.1).1 ∈ D.ExtHalfM0 := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨k, q, hq, hEq⟩
  have hik : k = i := by
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint_outerAtt hne) ⟨q, rfl⟩
      ⟨gOuterAttHomeo.symm w.1, hEq.symm⟩
  subst hik
  have hq_eq : q = gOuterAttHomeo.symm w.1 := D.injective_outerAtt k hEq
  have hlt : supNorm4 (gOuterAttHomeo q).1 < 1 / 2 := (gOuterAttHomeo_lt_half_iff q).mpr hq
  rw [hq_eq, gOuterAttHomeo.apply_symm_apply] at hlt
  linarith [show (1 / 2 : ℝ) ≤ supNorm4 w.1.1 from w.2]

/-- Outer collar subset `C1 i ⊆ M₁` transported from `B i \ int(B_in i)` via `extHalfIso`. -/
abbrev C1 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) : Set M₁ :=
  Set.range (fun w : Q4OuterAnnulus =>
    (D.extHalfIso ⟨((D.chartB i).symm w.1).1, D.chartB_symm_mem_ExtHalfM0 i w⟩).1)

/-- Inner surgered top 4-ball `B1_in i = Set.range (innerTop i) ⊆ M₁`. -/
abbrev B1_in (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) : Set M₁ :=
  Set.range (D.innerTop i)

/-- Glued top 4-ball `B1 i = B1_in i ∪ C1 i ⊆ M₁`. -/
abbrev B1 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) : Set M₁ :=
  D.B1_in i ∪ D.C1 i

lemma isCompact_Q5_step5 : IsCompact Q5 := by
  rw [Q5_eq_ModelH2_union_ModelH3]
  exact isCompact_ModelH2.union isCompact_ModelH3

lemma isCompact_B4Top : IsCompact B4Top := by
  have hcl : IsClosed B4Top :=
    isCompact_Q5_step5.isClosed.inter
      ((isClosed_eq (continuous_supNorm.comp (continuous_fst.comp continuous_snd)) continuous_const).union
        (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const))
  exact IsCompact.of_isClosed_subset isCompact_Q5_step5 hcl (fun _ h => h.1)

lemma isCompact_Q4OuterAnnulus : IsCompact Q4OuterAnnulus :=
  isClosed_Q4OuterAnnulus.isCompact

lemma isClosed_B1_in (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) :
    IsClosed (D.B1_in i) := by
  have _ : CompactSpace B4Top := isCompact_iff_compactSpace.mp isCompact_B4Top
  exact (isCompact_range (D.continuous_innerTop i)).isClosed

lemma isClosed_C1 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) :
    IsClosed (D.C1 i) := by
  have _ : CompactSpace Q4OuterAnnulus := isCompact_iff_compactSpace.mp isCompact_Q4OuterAnnulus
  have hc : Continuous (fun w : Q4OuterAnnulus =>
      (D.extHalfIso ⟨((D.chartB i).symm w.1).1, D.chartB_symm_mem_ExtHalfM0 i w⟩).1) :=
    continuous_subtype_val.comp (D.extHalfIso.continuous.comp
      (Continuous.subtype_mk
        (continuous_subtype_val.comp ((D.chartB i).symm.continuous.comp continuous_subtype_val)) _))
  exact (isCompact_range hc).isClosed

lemma isClosed_B1 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) :
    IsClosed (D.B1 i) :=
  (D.isClosed_B1_in i).union (D.isClosed_C1 i)

/-- Homeomorphism `eTop i : B4Top ≃ₜ B1_in i`. -/
def eTop (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) : B4Top ≃ₜ D.B1_in i := by
  have _ : CompactSpace B4Top := isCompact_iff_compactSpace.mp isCompact_B4Top
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective (D.innerTop i) (D.injective_innerTop i))
    (continuous_induced_rng.mpr (D.continuous_innerTop i))

/-- Homeomorphism `eCol i : Q4OuterAnnulus ≃ₜ C1 i`. -/
def eCol (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) :
    Q4OuterAnnulus ≃ₜ D.C1 i := by
  have _ : CompactSpace Q4OuterAnnulus := isCompact_iff_compactSpace.mp isCompact_Q4OuterAnnulus
  let f : Q4OuterAnnulus → M₁ := fun w =>
    (D.extHalfIso ⟨((D.chartB i).symm w.1).1, D.chartB_symm_mem_ExtHalfM0 i w⟩).1
  have hf_cont : Continuous f :=
    continuous_subtype_val.comp (D.extHalfIso.continuous.comp
      (Continuous.subtype_mk
        (continuous_subtype_val.comp ((D.chartB i).symm.continuous.comp continuous_subtype_val)) _))
  have hf_inj : Function.Injective f := fun w₁ w₂ hEq => by
    have h1 := D.extHalfIso.injective (Subtype.ext hEq)
    have h1' : ((D.chartB i).symm w₁.1).1 = ((D.chartB i).symm w₂.1).1 :=
      congrArg (fun x : D.ExtHalfM0 => x.1) h1
    have h2 := (D.chartB i).symm.injective (Subtype.ext h1')
    exact Subtype.ext h2
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective f hf_inj)
    (continuous_induced_rng.mpr hf_cont)

lemma B1_in_inter_C1_eq (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (i : ι) (m : M₁) (hIn : m ∈ D.B1_in i) (hOut : m ∈ D.C1 i) :
    ∃ hAtt : ((D.eTop i).symm ⟨m, hIn⟩).1 ∈ B4Att,
      ((D.eCol i).symm ⟨m, hOut⟩).1 =
        scaleHalfQ4 (gAttHomeo ⟨((D.eTop i).symm ⟨m, hIn⟩).1, hAtt⟩) := by
  set q : B4Top := (D.eTop i).symm ⟨m, hIn⟩
  set w : Q4OuterAnnulus := (D.eCol i).symm ⟨m, hOut⟩
  have hmq : D.innerTop i q = m := congrArg Subtype.val ((D.eTop i).apply_symm_apply ⟨m, hIn⟩)
  have hmw : (D.extHalfIso ⟨((D.chartB i).symm w.1).1, D.chartB_symm_mem_ExtHalfM0 i w⟩).1 = m :=
    congrArg Subtype.val ((D.eCol i).apply_symm_apply ⟨m, hOut⟩)
  have hq_att : q.1 ∈ B4Att := by
    by_contra hNotAtt
    have hnot_ext : m ∉ D.ExtHalfM1 := fun hmem =>
      hmem (mem_iUnion.mpr ⟨i, q, hNotAtt, hmq⟩)
    exact hnot_ext (hmw ▸ (D.extHalfIso _).2)
  refine ⟨hq_att, ?_⟩
  have hmem_q : D.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hq_att⟩ ∈ D.ExtHalfM0 := by
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨k, r, hr, hEq⟩
    have hki : k = i := by
      by_contra hne
      exact Set.disjoint_left.mp (D.disjoint_outerAtt hne) ⟨r, rfl⟩ ⟨_, hEq.symm⟩
    subst hki
    have hrq : r = ⟨q.1, B4Att_subset_OuterB4Att hq_att⟩ := D.injective_outerAtt k hEq
    exact hr.2 (hrq ▸ q.2)
  have heq_ext : D.extHalfIso ⟨D.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hq_att⟩, hmem_q⟩ =
      D.extHalfIso ⟨((D.chartB i).symm w.1).1, D.chartB_symm_mem_ExtHalfM0 i w⟩ := by
    apply Subtype.ext
    rw [D.extHalfIso_equator i q.1 hq_att q.2 hmem_q, hmq, hmw]
  have hm0_eq : D.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hq_att⟩ = ((D.chartB i).symm w.1).1 :=
    congrArg Subtype.val (D.extHalfIso.injective heq_ext)
  rw [D.outerAtt_eq_chartB_symm i ⟨q.1, B4Att_subset_OuterB4Att hq_att⟩] at hm0_eq
  have hw_eq := (D.chartB i).symm.injective (Subtype.ext hm0_eq)
  rw [← hw_eq, gOuterAttHomeo_on_B4Att hq_att]

lemma B1_seam (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (i : ι) (q : P5) (hAtt : q ∈ B4Att) (hTop : q ∈ B4Top) :
    ((D.eTop i) ⟨q, hTop⟩).1 =
      ((D.eCol i) ⟨scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩), by
        change 1 / 2 ≤ supNorm4 ((1 / 2 : ℝ) • (gAttHomeo ⟨q, hAtt⟩).1)
        have hbd : supNorm4 (gAttHomeo ⟨q, hAtt⟩).1 = 1 := gAttFun_mem_Q4Bdry_of_inter hAtt hTop
        rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), hbd]
        norm_num⟩).1 := by
  have hbd : supNorm4 (gAttHomeo ⟨q, hAtt⟩).1 = 1 := gAttFun_mem_Q4Bdry_of_inter hAtt hTop
  let w : Q4OuterAnnulus := ⟨scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩), by
    change 1 / 2 ≤ supNorm4 ((1 / 2 : ℝ) • (gAttHomeo ⟨q, hAtt⟩).1)
    rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2), hbd]
    norm_num⟩
  have hpt : ((D.chartB i).symm w.1).1 = D.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩ := by
    rw [D.chartB_symm_apply]
    congr 1
    apply gOuterAttHomeo.injective
    rw [gOuterAttHomeo.apply_symm_apply, gOuterAttHomeo_on_B4Att hAtt]
  have hmem : D.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩ ∈ D.ExtHalfM0 :=
    hpt ▸ D.chartB_symm_mem_ExtHalfM0 i w
  change D.innerTop i ⟨q, hTop⟩ =
    (D.extHalfIso ⟨((D.chartB i).symm w.1).1, D.chartB_symm_mem_ExtHalfM0 i w⟩).1
  have hsub : (⟨((D.chartB i).symm w.1).1, D.chartB_symm_mem_ExtHalfM0 i w⟩ : D.ExtHalfM0) =
      ⟨D.outerAtt i ⟨q, B4Att_subset_OuterB4Att hAtt⟩, hmem⟩ := Subtype.ext hpt
  rw [hsub, D.extHalfIso_equator i q hAtt hTop hmem]

/-- Automatically glued surgered top 4-ball chart `chartB1 i : B1 i ≃ₜ Q4`! -/
def chartB1 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) : D.B1 i ≃ₜ Q4 :=
  glueInnerB4TopWithOuterCollar (D.B1_in i) (D.C1 i) (D.isClosed_B1_in i) (D.isClosed_C1 i)
    (D.eTop i) (D.eCol i) (D.B1_in_inter_C1_eq i) (D.B1_seam i)

lemma chartB1_apply_of_in (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (i : ι) (m : M₁) (hIn : m ∈ D.B1_in i) (hm : m ∈ D.B1 i) :
    D.chartB1 i ⟨m, hm⟩ = scaleHalfQ4 (gTopAligned ((D.eTop i).symm ⟨m, hIn⟩)) := by
  classical
  change (if h : m ∈ D.B1_in i then _ else _) = _
  rw [dite_eq_left hIn]

lemma chartB1_apply_of_not_in (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (i : ι) (m : M₁) (hNotIn : m ∉ D.B1_in i) (hOut : m ∈ D.C1 i) (hm : m ∈ D.B1 i) :
    D.chartB1 i ⟨m, hm⟩ = ((D.eCol i).symm ⟨m, hOut⟩).1 := by
  classical
  change (if h : m ∈ D.B1_in i then _ else _) = _
  rw [dite_eq_right hNotIn]

lemma chartB1_symm_of_ge_half (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (i : ι) (w : Q4) (hw : 1 / 2 ≤ supNorm4 w.1) :
    ((D.chartB1 i).symm w).1 =
      (D.extHalfIso ⟨((D.chartB i).symm w).1, D.chartB_symm_mem_ExtHalfM0 i ⟨w, hw⟩⟩).1 := by
  have hm : ((D.eCol i) ⟨w, hw⟩).1 ∈ D.B1 i := Set.mem_union_right _ ((D.eCol i) ⟨w, hw⟩).2
  have hfwd : D.chartB1 i ⟨((D.eCol i) ⟨w, hw⟩).1, hm⟩ = w := by
    by_cases hIn : ((D.eCol i) ⟨w, hw⟩).1 ∈ D.B1_in i
    · rw [D.chartB1_apply_of_in i _ hIn hm]
      obtain ⟨hAtt, hEq⟩ := D.B1_in_inter_C1_eq i _ hIn ((D.eCol i) ⟨w, hw⟩).2
      have hback : ((D.eCol i).symm ⟨((D.eCol i) ⟨w, hw⟩).1, ((D.eCol i) ⟨w, hw⟩).2⟩).1 = w :=
        congrArg Subtype.val ((D.eCol i).symm_apply_apply ⟨w, hw⟩)
      rw [hback] at hEq
      apply Subtype.ext
      change (1 / 2 : ℝ) • (gTopAligned ((D.eTop i).symm _)).1 = w.1
      rw [gTopAligned_eq_gAtt_on_inter hAtt ((D.eTop i).symm _).2]
      exact (congrArg Subtype.val hEq).symm
    · rw [D.chartB1_apply_of_not_in i _ hIn ((D.eCol i) ⟨w, hw⟩).2 hm]
      exact congrArg Subtype.val ((D.eCol i).symm_apply_apply ⟨w, hw⟩)
  have hsub := congrArg (D.chartB1 i).symm hfwd
  rw [(D.chartB1 i).symm_apply_apply] at hsub
  exact (congrArg Subtype.val hsub).symm

lemma chartB1_symm_scaleHalf_gTop (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (i : ι) (q : P5) (hTop : q ∈ B4Top) :
    ((D.chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩))).1 = D.innerTop i ⟨q, hTop⟩ := by
  have hIn : D.innerTop i ⟨q, hTop⟩ ∈ D.B1_in i := ⟨⟨q, hTop⟩, rfl⟩
  have hm : D.innerTop i ⟨q, hTop⟩ ∈ D.B1 i := Set.mem_union_left _ hIn
  have hfwd : D.chartB1 i ⟨D.innerTop i ⟨q, hTop⟩, hm⟩ =
      scaleHalfQ4 (gTopAligned ⟨q, hTop⟩) := by
    rw [D.chartB1_apply_of_in i _ hIn hm]
    congr 2
    exact (D.eTop i).symm_apply_apply ⟨q, hTop⟩
  have hsub := congrArg (D.chartB1 i).symm hfwd
  rw [(D.chartB1 i).symm_apply_apply] at hsub
  exact (congrArg Subtype.val hsub).symm

lemma disjoint_B1 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) :
    Pairwise (Disjoint on D.B1) := by
  intro i j hij
  change Disjoint (D.B1 i) (D.B1 j)
  rw [Set.disjoint_left]
  intro m hmi hmj
  rcases hmi with hmi_in | ⟨wi, hwi⟩
  · rcases hmj with hmj_in | ⟨wj, hwj⟩
    · exact Set.disjoint_left.mp (D.disjoint_innerTop hij) hmi_in hmj_in
    · rcases hmi_in with ⟨q, rfl⟩
      dsimp only at hwj
      have hq_att : q.1 ∈ B4Att := by
        by_contra hNotAtt
        have hmem_u : D.innerTop i q ∈ ⋃ k, D.innerTop k '' {r : B4Top | r.1 ∉ B4Att} :=
          mem_iUnion.mpr ⟨i, q, hNotAtt, rfl⟩
        exact (D.extHalfIso ⟨((D.chartB j).symm wj.1).1, D.chartB_symm_mem_ExtHalfM0 j wj⟩).2
          (hwj.symm ▸ hmem_u)
      have hmem_q : D.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hq_att⟩ ∈ D.ExtHalfM0 := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨k, r, hr, hEq⟩
        have hki : k = i := by
          by_contra hne
          exact Set.disjoint_left.mp (D.disjoint_outerAtt hne) ⟨r, rfl⟩ ⟨_, hEq.symm⟩
        subst hki
        exact hr.2 ((D.injective_outerAtt k hEq) ▸ q.2)
      have heq_ext : D.extHalfIso ⟨D.outerAtt i ⟨q.1, B4Att_subset_OuterB4Att hq_att⟩, hmem_q⟩ =
          D.extHalfIso ⟨((D.chartB j).symm wj.1).1, D.chartB_symm_mem_ExtHalfM0 j wj⟩ := by
        apply Subtype.ext; rw [D.extHalfIso_equator i q.1 hq_att q.2 hmem_q, hwj]
      have hm0 := congrArg Subtype.val (D.extHalfIso.injective heq_ext)
      exact Set.disjoint_left.mp (D.disjoint_outerAtt hij) ⟨_, rfl⟩
        ⟨gOuterAttHomeo.symm wj.1, hm0.symm⟩
  · dsimp only at hwi
    rcases hmj with hmj_in | ⟨wj, hwj⟩
    · rcases hmj_in with ⟨q, rfl⟩
      have hq_att : q.1 ∈ B4Att := by
        by_contra hNotAtt
        have hmem_u : D.innerTop j q ∈ ⋃ k, D.innerTop k '' {r : B4Top | r.1 ∉ B4Att} :=
          mem_iUnion.mpr ⟨j, q, hNotAtt, rfl⟩
        exact (D.extHalfIso ⟨((D.chartB i).symm wi.1).1, D.chartB_symm_mem_ExtHalfM0 i wi⟩).2
          (hwi.symm ▸ hmem_u)
      have hmem_q : D.outerAtt j ⟨q.1, B4Att_subset_OuterB4Att hq_att⟩ ∈ D.ExtHalfM0 := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨k, r, hr, hEq⟩
        have hkj : k = j := by
          by_contra hne
          exact Set.disjoint_left.mp (D.disjoint_outerAtt hne) ⟨r, rfl⟩ ⟨_, hEq.symm⟩
        subst hkj
        exact hr.2 ((D.injective_outerAtt k hEq) ▸ q.2)
      have heq_ext : D.extHalfIso ⟨D.outerAtt j ⟨q.1, B4Att_subset_OuterB4Att hq_att⟩, hmem_q⟩ =
          D.extHalfIso ⟨((D.chartB i).symm wi.1).1, D.chartB_symm_mem_ExtHalfM0 i wi⟩ := by
        apply Subtype.ext; rw [D.extHalfIso_equator j q.1 hq_att q.2 hmem_q, hwi]
      have hm0 := congrArg Subtype.val (D.extHalfIso.injective heq_ext)
      exact Set.disjoint_left.mp (D.disjoint_outerAtt hij.symm) ⟨_, rfl⟩
        ⟨gOuterAttHomeo.symm wi.1, hm0.symm⟩
    · dsimp only at hwj
      have heq_ext : D.extHalfIso ⟨((D.chartB i).symm wi.1).1, D.chartB_symm_mem_ExtHalfM0 i wi⟩ =
          D.extHalfIso ⟨((D.chartB j).symm wj.1).1, D.chartB_symm_mem_ExtHalfM0 j wj⟩ :=
        Subtype.ext (hwi.trans hwj.symm)
      have hm0 := congrArg Subtype.val (D.extHalfIso.injective heq_ext)
      exact Set.disjoint_left.mp (D.disjoint_outerAtt hij)
        ⟨gOuterAttHomeo.symm wi.1, rfl⟩ ⟨gOuterAttHomeo.symm wj.1, hm0.symm⟩

lemma locallyFinite_B1 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) :
    LocallyFinite D.B1 := by
  intro m
  by_cases hm : m ∈ D.ExtHalfM1
  · set m₀ := D.extHalfIso.symm ⟨m, hm⟩
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := D.locallyFinite_outerAtt m₀.1
    obtain ⟨V₁, hV₁_nhds, hV₁_fin⟩ := D.locallyFinite_innerTop m
    have hpre_nhds : (Subtype.val ⁻¹' U₀ : Set D.ExtHalfM0) ∈ 𝓝 m₀ :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hU₀_nhds
    have hV_ext_nhds : D.extHalfIso.symm ⁻¹' (Subtype.val ⁻¹' U₀) ∈ 𝓝 (⟨m, hm⟩ : D.ExtHalfM1) :=
      D.extHalfIso.symm.continuous.continuousAt.preimage_mem_nhds hpre_nhds
    rw [nhds_subtype_eq_comap] at hV_ext_nhds
    obtain ⟨W₁, hW₁_nhds, hW₁_sub⟩ := Filter.mem_comap.mp hV_ext_nhds
    refine ⟨V₁ ∩ W₁, Filter.inter_mem hV₁_nhds hW₁_nhds, (hV₁_fin.union hU₀_fin).subset fun i hi => ?_⟩
    rcases hi with ⟨x, hxi | ⟨w, rfl⟩, hxV, hxW⟩
    · exact Or.inl ⟨x, hxi, hxV⟩
    · right
      have hx_mem : D.extHalfIso ⟨((D.chartB i).symm w.1).1, D.chartB_symm_mem_ExtHalfM0 i w⟩ ∈
          D.extHalfIso.symm ⁻¹' (Subtype.val ⁻¹' U₀) := hW₁_sub hxW
      change (D.extHalfIso.symm (D.extHalfIso ⟨((D.chartB i).symm w.1).1, _⟩)).1 ∈ U₀ at hx_mem
      rw [D.extHalfIso.symm_apply_apply] at hx_mem
      exact ⟨((D.chartB i).symm w.1).1, ⟨gOuterAttHomeo.symm w.1, rfl⟩, hx_mem⟩
  · -- `m` lies in the open interior `innerTop i '' {q | q ∉ B4Att}` of some `B1_in i`!
    have hnot : m ∈ ⋃ i, D.innerTop i '' {q : B4Top | q.1 ∉ B4Att} := by
      by_contra h; exact hm h
    rcases mem_iUnion.mp hnot with ⟨i₀, q₀, hq₀, rfl⟩
    let O : Set M₁ := D.innerTop i₀ '' {q : B4Top | q.1 ∉ B4Att} ∪
      (Subtype.val : D.ExtHalfM1 → M₁) ''
        (D.extHalfIso '' {x : D.ExtHalfM0 | ∃ q : OuterB4Att, q.1 ∈ OuterB4AttInt ∧ D.outerAtt i₀ q = x.1})
    have hO_open : IsOpen O := D.isOpen_B1_int i₀
    have hm_O : D.innerTop i₀ q₀ ∈ O := Or.inl ⟨q₀, hq₀, rfl⟩
    refine ⟨O, hO_open.mem_nhds hm_O, (Set.finite_singleton i₀).subset fun j hj => ?_⟩
    rcases hj with ⟨x, hxB1, hxO⟩
    have hxB1_i0 : x ∈ D.B1 i₀ := by
      rcases hxO with ⟨q, _, rfl⟩ | ⟨y, ⟨z, ⟨q, _, hqz⟩, rfl⟩, rfl⟩
      · exact Or.inl ⟨q, rfl⟩
      · right
        have hw_ge : 1 / 2 ≤ supNorm4 (gOuterAttHomeo q).1 := by
          by_contra hlt
          have hq_in := (gOuterAttHomeo_lt_half_iff q).mp (lt_of_not_ge hlt)
          exact z.2 (mem_iUnion.mpr ⟨i₀, q, hq_in, hqz⟩)
        refine ⟨⟨gOuterAttHomeo q, hw_ge⟩, ?_⟩
        change (D.extHalfIso _).1 = (D.extHalfIso z).1
        apply congrArg (fun u : D.ExtHalfM1 => u.1)
        apply congrArg D.extHalfIso
        apply Subtype.ext
        change ((D.chartB i₀).symm (gOuterAttHomeo q)).1 = z.1
        rw [D.chartB_symm_apply, gOuterAttHomeo.symm_apply_apply, hqz]
    by_contra hne
    exact Set.disjoint_left.mp (D.disjoint_B1 hne) hxB1 hxB1_i0

lemma intB1_eq_open (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) :
    {m : M₁ | ∃ h : m ∈ D.B1 i, (D.chartB1 i ⟨m, h⟩).1 ∈ Q4Int} =
      D.innerTop i '' {q : B4Top | q.1 ∉ B4Att} ∪
        (Subtype.val : D.ExtHalfM1 → M₁) ''
          (D.extHalfIso '' {x : D.ExtHalfM0 | ∃ q : OuterB4Att, q.1 ∈ OuterB4AttInt ∧ D.outerAtt i q = x.1}) := by
  ext m
  constructor
  · rintro ⟨hm, hInt⟩
    set w := D.chartB1 i ⟨m, hm⟩
    by_cases hle : supNorm4 w.1 < 1 / 2
    · left
      have hm_in : m ∈ D.B1_in i := by
        by_contra hNotIn
        have hm_out : m ∈ D.C1 i := hm.resolve_left hNotIn
        have hw_ge : 1 / 2 ≤ supNorm4 w.1 := by
          have hw_eq : w = ((D.eCol i).symm ⟨m, hm_out⟩).1 :=
            D.chartB1_apply_of_not_in i m hNotIn hm_out hm
          rw [hw_eq]; exact ((D.eCol i).symm ⟨m, hm_out⟩).2
        linarith
      set q := (D.eTop i).symm ⟨m, hm_in⟩
      refine ⟨q, ?_, congrArg Subtype.val ((D.eTop i).apply_symm_apply ⟨m, hm_in⟩)⟩
      intro hAtt
      have hw_eq : w = scaleHalfQ4 (gTopAligned q) := D.chartB1_apply_of_in i m hm_in hm
      have hbd : supNorm4 (gAttHomeo ⟨q.1, hAtt⟩).1 = 1 := gAttFun_mem_Q4Bdry_of_inter hAtt q.2
      have hsn : supNorm4 w.1 = 1 / 2 := by
        rw [hw_eq]
        change supNorm4 ((1 / 2 : ℝ) • (gTopAligned q).1) = 1 / 2
        rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          gTopAligned_eq_gAtt_on_inter hAtt q.2, hbd]
        norm_num
      linarith
    · right
      have hge : 1 / 2 ≤ supNorm4 w.1 := le_of_not_gt hle
      have hmw : m = (D.extHalfIso ⟨((D.chartB i).symm w).1, D.chartB_symm_mem_ExtHalfM0 i ⟨w, hge⟩⟩).1 := by
        have h1 := D.chartB1_symm_of_ge_half i w hge
        have h2 : ((D.chartB1 i).symm w).1 = m := congrArg Subtype.val ((D.chartB1 i).symm_apply_apply ⟨m, hm⟩)
        rw [← h2]; exact h1
      refine ⟨D.extHalfIso ⟨((D.chartB i).symm w).1, D.chartB_symm_mem_ExtHalfM0 i ⟨w, hge⟩⟩,
        ⟨⟨((D.chartB i).symm w).1, D.chartB_symm_mem_ExtHalfM0 i ⟨w, hge⟩⟩,
          ⟨gOuterAttHomeo.symm w, (gOuterAttHomeo_mem_Q4Int_iff _).mp (by simpa using hInt), rfl⟩, rfl⟩,
        hmw.symm⟩
  · rintro (⟨q, hNotAtt, rfl⟩ | ⟨y, ⟨z, ⟨q, hqInt, hqz⟩, rfl⟩, rfl⟩)
    · refine ⟨Or.inl ⟨q, rfl⟩, ?_⟩
      have hch : D.chartB1 i ⟨D.innerTop i q, Or.inl ⟨q, rfl⟩⟩ = scaleHalfQ4 (gTopAligned q) := by
        apply (D.chartB1 i).symm.injective
        rw [(D.chartB1 i).symm_apply_apply]
        exact Subtype.ext (D.chartB1_symm_scaleHalf_gTop i q.1 q.2).symm
      rw [hch]
      change supNorm4 ((1 / 2 : ℝ) • (gTopAligned q).1) < 1
      rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [show supNorm4 (gTopAligned q).1 ≤ 1 from (gTopAligned q).2]
    · have hw_ge : 1 / 2 ≤ supNorm4 (gOuterAttHomeo q).1 := by
        by_contra hlt
        exact z.2 (mem_iUnion.mpr ⟨i, q, (gOuterAttHomeo_lt_half_iff q).mp (lt_of_not_ge hlt), hqz⟩)
      have hz_eq : (⟨((D.chartB i).symm (gOuterAttHomeo q)).1,
          D.chartB_symm_mem_ExtHalfM0 i ⟨gOuterAttHomeo q, hw_ge⟩⟩ : D.ExtHalfM0) = z := by
        apply Subtype.ext; rw [D.chartB_symm_apply, gOuterAttHomeo.symm_apply_apply, hqz]
      have hm_eq : (D.extHalfIso z).1 = ((D.chartB1 i).symm (gOuterAttHomeo q)).1 := by
        rw [D.chartB1_symm_of_ge_half i (gOuterAttHomeo q) hw_ge, hz_eq]
      refine ⟨hm_eq.symm ▸ ((D.chartB1 i).symm (gOuterAttHomeo q)).2, ?_⟩
      have hch : D.chartB1 i ⟨(D.extHalfIso z).1, hm_eq.symm ▸ ((D.chartB1 i).symm (gOuterAttHomeo q)).2⟩ =
          gOuterAttHomeo q := by
        apply (D.chartB1 i).symm.injective
        rw [(D.chartB1 i).symm_apply_apply]
        exact Subtype.ext hm_eq
      rw [hch]
      exact (gOuterAttHomeo_mem_Q4Int_iff q).mpr hqInt

lemma isOpen_intB1 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) (i : ι) :
    IsOpen {m : M₁ | ∃ h : m ∈ D.B1 i, (D.chartB1 i ⟨m, h⟩).1 ∈ Q4Int} := by
  rw [D.intB1_eq_open i]; exact D.isOpen_B1_int i

lemma mem_ExtHalfM0_of_compl_intB (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    {m : M₀} (hm : m ∈ ((⋃ i, {m : M₀ | ∃ h : m ∈ D.B i, (D.chartB i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀)) :
    m ∈ D.ExtHalfM0 := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨i, q, hq, hqm⟩
  have hlt : supNorm4 (gOuterAttHomeo q).1 < 1 / 2 := (gOuterAttHomeo_lt_half_iff q).mpr hq
  have hint : (gOuterAttHomeo q).1 ∈ Q4Int := by
    change supNorm4 (gOuterAttHomeo q).1 < 1; linarith
  have hch : D.chartB i ⟨D.outerAtt i q, ⟨q, rfl⟩⟩ = gOuterAttHomeo q := by
    apply (D.chartB i).symm.injective; rw [(D.chartB i).symm_apply_apply]
    exact Subtype.ext (D.outerAtt_eq_chartB_symm i q)
  refine hm (mem_iUnion.mpr ⟨i, ⟨q, hqm⟩, ?_⟩)
  have hsub : (⟨m, ⟨q, hqm⟩⟩ : D.B i) = ⟨D.outerAtt i q, ⟨q, rfl⟩⟩ := Subtype.ext hqm.symm
  rw [hsub, hch]; exact hint

lemma mem_ExtHalfM1_of_compl_intB1 (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    {m₁ : M₁} (hm₁ : m₁ ∈ ((⋃ i, {m : M₁ | ∃ h : m ∈ D.B1 i, (D.chartB1 i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₁)) :
    m₁ ∈ D.ExtHalfM1 := fun hmem => by
  rcases mem_iUnion.mp hmem with ⟨i, q, hNotAtt, hEq⟩
  exact hm₁ (mem_iUnion.mpr ⟨i, by rw [D.intB1_eq_open i]; exact Or.inl ⟨q, hNotAtt, hEq⟩⟩)

lemma extBaseIso_fwd_mem (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (m : ((⋃ i, {m : M₀ | ∃ h : m ∈ D.B i, (D.chartB i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀)) :
    (D.extHalfIso ⟨m.1, D.mem_ExtHalfM0_of_compl_intB m.2⟩).1 ∈
      ((⋃ i, {m : M₁ | ∃ h : m ∈ D.B1 i, (D.chartB1 i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₁) := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨i, hi⟩
  rw [D.intB1_eq_open i] at hi
  rcases hi with ⟨q, hNotAtt, hEq⟩ | ⟨y, ⟨z, ⟨q, hqInt, hqz⟩, rfl⟩, hEq⟩
  · exact (D.extHalfIso ⟨m.1, D.mem_ExtHalfM0_of_compl_intB m.2⟩).2 (mem_iUnion.mpr ⟨i, q, hNotAtt, hEq⟩)
  · have hz : z = ⟨m.1, D.mem_ExtHalfM0_of_compl_intB m.2⟩ := D.extHalfIso.injective (Subtype.ext hEq)
    have hmq : D.outerAtt i q = m.1 := hqz.trans (congrArg Subtype.val hz)
    have hch : D.chartB i ⟨D.outerAtt i q, ⟨q, rfl⟩⟩ = gOuterAttHomeo q := by
      apply (D.chartB i).symm.injective; rw [(D.chartB i).symm_apply_apply]
      exact Subtype.ext (D.outerAtt_eq_chartB_symm i q)
    exact m.2 (mem_iUnion.mpr ⟨i, ⟨q, hmq⟩, by
      have hsub : (⟨m.1, ⟨q, hmq⟩⟩ : D.B i) = ⟨D.outerAtt i q, ⟨q, rfl⟩⟩ := Subtype.ext hmq.symm
      rw [hsub, hch]; exact (gOuterAttHomeo_mem_Q4Int_iff q).mpr hqInt⟩)

lemma extBaseIso_bwd_mem (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (m₁ : ((⋃ i, {m : M₁ | ∃ h : m ∈ D.B1 i, (D.chartB1 i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₁)) :
    (D.extHalfIso.symm ⟨m₁.1, D.mem_ExtHalfM1_of_compl_intB1 m₁.2⟩).1 ∈
      ((⋃ i, {m : M₀ | ∃ h : m ∈ D.B i, (D.chartB i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀) := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨i, hm, hInt⟩
  set w := D.chartB i ⟨(D.extHalfIso.symm ⟨m₁.1, D.mem_ExtHalfM1_of_compl_intB1 m₁.2⟩).1, hm⟩
  set q := gOuterAttHomeo.symm w
  have hqInt : q.1 ∈ OuterB4AttInt := (gOuterAttHomeo_mem_Q4Int_iff q).mp (by simpa [q] using hInt)
  have hqz : D.outerAtt i q = (D.extHalfIso.symm ⟨m₁.1, D.mem_ExtHalfM1_of_compl_intB1 m₁.2⟩).1 := by
    rw [← D.chartB_symm_apply i w]
    exact congrArg Subtype.val ((D.chartB i).symm_apply_apply _)
  exact m₁.2 (mem_iUnion.mpr ⟨i, by
    rw [D.intB1_eq_open i]
    exact Or.inr ⟨⟨m₁.1, D.mem_ExtHalfM1_of_compl_intB1 m₁.2⟩,
      ⟨D.extHalfIso.symm ⟨m₁.1, D.mem_ExtHalfM1_of_compl_intB1 m₁.2⟩,
        ⟨q, hqInt, hqz⟩, D.extHalfIso.apply_symm_apply _⟩,
      rfl⟩⟩)

/-- Exterior base identification `extBaseIso` obtained by restricting `extHalfIso` to `(⋃ i, intB i)ᶜ`! -/
def extBaseIso (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) :
    ((⋃ i, {m : M₀ | ∃ h : m ∈ D.B i, (D.chartB i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀) ≃ₜ
    ((⋃ i, {m : M₁ | ∃ h : m ∈ D.B1 i, (D.chartB1 i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₁) where
  toFun m := ⟨(D.extHalfIso ⟨m.1, D.mem_ExtHalfM0_of_compl_intB m.2⟩).1, D.extBaseIso_fwd_mem m⟩
  invFun m₁ := ⟨(D.extHalfIso.symm ⟨m₁.1, D.mem_ExtHalfM1_of_compl_intB1 m₁.2⟩).1, D.extBaseIso_bwd_mem m₁⟩
  left_inv m := Subtype.ext (by
    change (D.extHalfIso.symm (D.extHalfIso ⟨m.1, D.mem_ExtHalfM0_of_compl_intB m.2⟩)).1 = m.1
    rw [D.extHalfIso.symm_apply_apply])
  right_inv m₁ := Subtype.ext (by
    change (D.extHalfIso (D.extHalfIso.symm ⟨m₁.1, D.mem_ExtHalfM1_of_compl_intB1 m₁.2⟩)).1 = m₁.1
    rw [D.extHalfIso.apply_symm_apply])
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (D.extHalfIso.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (D.extHalfIso.symm.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))) _

lemma extBaseIso_apply (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ)
    (m : ((⋃ i, {m : M₀ | ∃ h : m ∈ D.B i, (D.chartB i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀)) :
    (D.extBaseIso m).1 = (D.extHalfIso ⟨m.1, D.mem_ExtHalfM0_of_compl_intB m.2⟩).1 := rfl

/-- **PART 2 MASTER BUILDER (`toTopological23HandleCobordism5D`)**:
Automatically constructs a COMPLETE `Topological23HandleCobordism5D W M₀ M_mid M₁ ι κ` from
`D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ` (ZERO smooth structure on `W`!)! -/
def toTopological23HandleCobordism5D
    (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) :
    Topological23HandleCobordism5D W M₀ M_mid M₁ ι κ where
  W_lo := D.W_lo
  W_hi := D.W_hi
  isClosed_W_lo := D.isClosed_W_lo
  isClosed_W_hi := D.isClosed_W_hi
  cover_W := D.cover_W
  lo := D.lo
  hi := D.hi
  mid_agree := D.mid_agree
  perm := D.perm
  B := D.B
  isClosed_B := D.isClosed_B
  disjoint_B := D.disjoint_outerAtt
  locallyFinite_B := D.locallyFinite_outerAtt
  chartB := D.chartB
  isOpen_intB := D.isOpen_intB
  B1 := D.B1
  isClosed_B1 := D.isClosed_B1
  disjoint_B1 := D.disjoint_B1
  locallyFinite_B1 := D.locallyFinite_B1
  chartB1 := D.chartB1
  isOpen_intB1 := D.isOpen_intB1
  extBaseIso := D.extBaseIso
  extBaseIso_on_bdry := fun i w hw hm => by
    have hge : 1 / 2 ≤ supNorm4 w.1 := by linarith
    rw [D.chartB1_symm_of_ge_half i w hge, D.extBaseIso_apply]
  attach2_in_B := fun i q hAtt => by
    rw [D.attach2_eq_outerAtt i q hAtt, D.outerAtt_eq_chartB_symm, gOuterAttHomeo_on_B4Att hAtt]
  attach3_south_on_belt2 := D.attach3_south_on_belt2
  attach3_north_on_lower := fun i q h3 hAtt => by
    rw [D.attach3_north_on_lower i q h3 hAtt, D.outerAtt_eq_chartB_symm, gOuterAttHomeo_on_B4Att hAtt]
  belt2_south_on_upper := fun i q h2 hTop => by
    rw [D.belt2_south_on_upper i q h2 hTop, D.chartB1_symm_scaleHalf_gTop i q hTop]
  belt3_on_upper := fun i q h3 hTop => by
    rw [D.belt3_on_upper i q h3 hTop, D.chartB1_symm_scaleHalf_gTop i q hTop]
  collar_glue_in_B := fun i w hw => by
    rw [D.chartB1_symm_of_ge_half i w hw]
    exact D.collar_glue_extHalf ⟨((D.chartB i).symm w).1, D.chartB_symm_mem_ExtHalfM0 i ⟨w, hw⟩⟩
  collar_glue_ext := fun m => by
    rw [D.extBaseIso_apply m]
    exact D.collar_glue_extHalf ⟨m.1, D.mem_ExtHalfM0_of_compl_intB m.2⟩
  inter_lower_H2 := fun i m t q hEq => by
    obtain ⟨hAtt, ht, hm⟩ := D.inter_lower_H2 i m t q hEq
    refine ⟨hAtt, ht, ?_⟩
    rw [hm, D.outerAtt_eq_chartB_symm, gOuterAttHomeo_on_B4Att hAtt]
  inter_lower_H3 := fun i m t q hEq => by
    obtain ⟨hAtt, ht, hm⟩ := D.inter_lower_H3 i m t q hEq
    refine ⟨hAtt, ht, ?_⟩
    rw [hm, D.outerAtt_eq_chartB_symm, gOuterAttHomeo_on_B4Att hAtt]
  inter_H2_H3 := D.inter_H2_H3
  inter_upper_H2 := fun i m₁ s q hEq => by
    obtain ⟨hTop, hs, hm₁⟩ := D.inter_upper_H2 i m₁ s q hEq
    refine ⟨hTop, hs, ?_⟩
    rw [hm₁, D.chartB1_symm_scaleHalf_gTop i q.1 hTop]
  inter_upper_H3 := fun i m₁ s q hEq => by
    obtain ⟨hTop, hs, hm₁⟩ := D.inter_upper_H3 i m₁ s q hEq
    refine ⟨hTop, hs, ?_⟩
    rw [hm₁, D.chartB1_symm_scaleHalf_gTop i q.1 hTop]
  inter_lower_upper := fun m t m₁ s hEq => by
    obtain ⟨ht, hs, hm_ext, hm₁_eq⟩ := D.inter_lower_upper m t m₁ s hEq
    refine ⟨ht, hs, ?_, ?_, ?_⟩
    · intro i hmB
      set w := D.chartB i ⟨m, hmB⟩
      have hge : 1 / 2 ≤ supNorm4 w.1 := by
        by_contra hlt
        set q := gOuterAttHomeo.symm w
        have hq : q.1 ∈ B4Att ∧ q.1 ∉ B4Top :=
          (gOuterAttHomeo_lt_half_iff q).mp (by simpa [q] using lt_of_not_ge hlt)
        have hmq : D.outerAtt i q = m := by
          rw [← D.chartB_symm_apply i w]
          exact congrArg Subtype.val ((D.chartB i).symm_apply_apply ⟨m, hmB⟩)
        exact hm_ext (mem_iUnion.mpr ⟨i, q, hq, hmq⟩)
      have hm_back : ((D.chartB i).symm w).1 = m :=
        congrArg Subtype.val ((D.chartB i).symm_apply_apply ⟨m, hmB⟩)
      have hm₁_w : m₁ = ((D.chartB1 i).symm w).1 := by
        rw [hm₁_eq, D.chartB1_symm_of_ge_half i w hge]
        congr 1; apply congrArg D.extHalfIso; exact Subtype.ext hm_back.symm
      refine ⟨hm₁_w.symm ▸ ((D.chartB1 i).symm w).2, ?_, hge⟩
      have hsub : (⟨m₁, hm₁_w.symm ▸ ((D.chartB1 i).symm w).2⟩ : D.B1 i) = (D.chartB1 i).symm w :=
        Subtype.ext hm₁_w
      rw [hsub, (D.chartB1 i).apply_symm_apply]
    · intro i hm₁B1
      set w := D.chartB1 i ⟨m₁, hm₁B1⟩
      have hge : 1 / 2 ≤ supNorm4 w.1 := by
        by_contra hlt
        have hm₁_in : m₁ ∈ D.B1_in i := by
          by_contra hNotIn
          have hOut : m₁ ∈ D.C1 i := hm₁B1.resolve_left hNotIn
          have hw_eq : w = ((D.eCol i).symm ⟨m₁, hOut⟩).1 :=
            D.chartB1_apply_of_not_in i m₁ hNotIn hOut hm₁B1
          have hge' : 1 / 2 ≤ supNorm4 w.1 := by
            rw [hw_eq]; exact ((D.eCol i).symm ⟨m₁, hOut⟩).2
          exact hlt hge'
        set q := (D.eTop i).symm ⟨m₁, hm₁_in⟩
        have hq_notAtt : q.1 ∉ B4Att := by
          intro hAtt
          have hw_eq : w = scaleHalfQ4 (gTopAligned q) := D.chartB1_apply_of_in i m₁ hm₁_in hm₁B1
          have hbd : supNorm4 (gAttHomeo ⟨q.1, hAtt⟩).1 = 1 := gAttFun_mem_Q4Bdry_of_inter hAtt q.2
          have hsn : supNorm4 w.1 = 1 / 2 := by
            rw [hw_eq]
            change supNorm4 ((1 / 2 : ℝ) • (gTopAligned q).1) = 1 / 2
            rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
              gTopAligned_eq_gAtt_on_inter hAtt q.2, hbd]
            norm_num
          exact hlt (le_of_eq hsn.symm)
        exact (D.extHalfIso ⟨m, hm_ext⟩).2 (hm₁_eq ▸ mem_iUnion.mpr
          ⟨i, q, hq_notAtt, congrArg Subtype.val ((D.eTop i).apply_symm_apply ⟨m₁, hm₁_in⟩)⟩)
      have hm₁_back : ((D.chartB1 i).symm w).1 = m₁ :=
        congrArg Subtype.val ((D.chartB1 i).symm_apply_apply ⟨m₁, hm₁B1⟩)
      have heq_ext : D.extHalfIso ⟨m, hm_ext⟩ =
          D.extHalfIso ⟨((D.chartB i).symm w).1, D.chartB_symm_mem_ExtHalfM0 i ⟨w, hge⟩⟩ := by
        apply Subtype.ext
        rw [← hm₁_eq, ← hm₁_back, D.chartB1_symm_of_ge_half i w hge]
      have hm_w : m = ((D.chartB i).symm w).1 := congrArg Subtype.val (D.extHalfIso.injective heq_ext)
      refine ⟨hm_w.symm ▸ ((D.chartB i).symm w).2, ?_, ?_⟩
      · have hsub : (⟨m, hm_w.symm ▸ ((D.chartB i).symm w).2⟩ : D.B i) = (D.chartB i).symm w :=
          Subtype.ext hm_w
        rw [hsub, (D.chartB i).apply_symm_apply]
      · have hsub : (⟨m, hm_w.symm ▸ ((D.chartB i).symm w).2⟩ : D.B i) = (D.chartB i).symm w :=
          Subtype.ext hm_w
        rw [hsub, (D.chartB i).apply_symm_apply]; exact hge
    · intro hm_out
      rw [hm₁_eq, D.extBaseIso_apply]

end GeometricCancelling23PairData

/-- **PART 2 HEADLINE THEOREM (`product_of_geometricCancelling23PairData_5d`)**:
Purely topological 5D 2/3-handle cancellation to a product homeomorphism `W ≃ₜ M₀ × unitInterval`
fixing the bottom boundary `M₀ × {0}` directly from `GeometricCancelling23PairData`
(**ZERO smooth structure on `W`**!). -/
theorem product_of_geometricCancelling23PairData_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀]
    [TopologicalSpace M_mid]
    [TopologicalSpace M₁] [T2Space M₁]
    (D : GeometricCancelling23PairData W M₀ M_mid M₁ ι κ) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (D.lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) :=
  topological_cancelling_2_3_handles_product_5d D.toTopological23HandleCobordism5D

end Part2TopologicalGeometricCancelBuilder

/-! ## Part 3 — Simultaneous Locally Finite Normal-Tube Shrinking & Local Transverse Straightening -/

section Part3NormalTubeShrinkAndStraighten

/-- **Simultaneous Locally Finite Normal-Tube Shrinking Isotopy on a 4-Manifold
(`exists_simultaneous_normal_tube_shrink_isotopy`)**:
Upgrades `TopologicalHandleCancel5D.shrink_attaching_tube_normal_radius` from a single tube to ANY
locally finite, pairwise disjoint family of framed 2-sphere tubes `β : κ → unitSphere 3 × unitDisk 2 → M`,
producing a SINGLE `G : GlobalIsotopy M` fixing outside `⋃ j, β j '' (S² × OpenD2)`, fixing EVERY
core 2-sphere `β j (S² × {0})` pointwise, and simultaneously shrinking EVERY `j`-th tube from radius
`r₁ j` to `r₂ j`! -/
theorem exists_simultaneous_normal_tube_shrink_isotopy
    {M κ : Type*} [TopologicalSpace M] [T2Space M]
    (β : κ → unitSphere 3 × unitDisk 2 → M)
    (hβ_cont : ∀ j, Continuous (β j))
    (hβ_inj : ∀ j, Function.Injective (β j))
    (hβ_open : ∀ j, IsOpen (β j '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1})))
    (hβ_disj : Pairwise (Disjoint on fun j => Set.range (β j)))
    (hβ_lf : LocallyFinite (fun j => Set.range (β j)))
    (r₁ r₂ : κ → ℝ)
    (hr₁0 : ∀ j, 0 < r₁ j) (hr₁1 : ∀ j, r₁ j < 1)
    (hr₂0 : ∀ j, 0 < r₂ j) (hr₂1 : ∀ j, r₂ j < 1) :
    ∃ G : GlobalIsotopy M,
      (∀ (t : unitInterval) (m : M),
        m ∉ (⋃ j, β j '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1})) → G.homeo t m = m) ∧
      (∀ (j : κ) (t : unitInterval) (θ : unitSphere 3),
        G.homeo t (β j (θ, ⟨0, by simp [unitDisk]⟩)) = β j (θ, ⟨0, by simp [unitDisk]⟩)) ∧
      (∀ j : κ,
        G.homeo 1 '' (β j '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ ≤ r₁ j})) =
          β j '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ ≤ r₂ j})) := by
  classical
  have hcomp_S2 : CompactSpace (unitSphere 3) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hcomp_D2 : CompactSpace (unitDisk 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hsingle : ∀ j : κ, ∃ Gj : GlobalIsotopy M,
      (∀ (t : unitInterval) (m : M),
        m ∉ β j '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1}) → Gj.homeo t m = m) ∧
      (∀ (t : unitInterval) (θ : unitSphere 3),
        Gj.homeo t (β j (θ, ⟨0, by simp [unitDisk]⟩)) = β j (θ, ⟨0, by simp [unitDisk]⟩)) ∧
      (Gj.homeo 1 '' (β j '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ ≤ r₁ j})) =
        β j '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ ≤ r₂ j})) :=
    fun j => shrink_attaching_tube_normal_radius (β j) (hβ_cont j) (hβ_inj j) (hβ_open j)
      (hr₁0 j) (hr₁1 j) (hr₂0 j) (hr₂1 j)
  choose Gj hGj_out hGj_core hGj_rad using hsingle
  let K : κ → Set M := fun j => Set.range (β j)
  let U : κ → Set M := fun j => β j '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1})
  have hK_cl : ∀ j, IsClosed (K j) := fun j => (isCompact_range (hβ_cont j)).isClosed
  have hUK : ∀ j, U j ⊆ K j := fun j _ ⟨p, _, hp⟩ => ⟨p, hp⟩
  have hGj_fix_complK : ∀ j t m, m ∉ K j → (Gj j).homeo t m = m := fun j t m hm =>
    hGj_out j t m (fun hU => hm (hUK j hU))
  have hGj_maps_K : ∀ j t m, m ∈ K j ↔ (Gj j).homeo t m ∈ K j := fun j t m => by
    constructor
    · intro hm
      by_contra hnot
      have hback : (Gj j).homeo t ((Gj j).homeo t m) = (Gj j).homeo t m :=
        hGj_fix_complK j t _ hnot
      have heq := ((Gj j).homeo t).injective hback
      exact hnot (heq.symm ▸ hm)
    · intro hm
      by_contra hnot
      rw [hGj_fix_complK j t m hnot] at hm
      exact hnot hm
  have hGj_symm_out : ∀ j t m, m ∉ U j → ((Gj j).homeo t).symm m = m := fun j t m hm => by
    apply ((Gj j).homeo t).injective
    rw [((Gj j).homeo t).apply_symm_apply, hGj_out j t m hm]
  let fwd : unitInterval × M → M := fun p =>
    if h : ∃ j : κ, p.2 ∈ K j then (Gj h.choose).homeo p.1 p.2 else p.2
  let bwd : unitInterval × M → M := fun p =>
    if h : ∃ j : κ, p.2 ∈ K j then ((Gj h.choose).homeo p.1).symm p.2 else p.2
  have hfwd_on_K : ∀ j t m, m ∈ K j → fwd (t, m) = (Gj j).homeo t m := fun j t m hm => by
    dsimp only [fwd]; rw [dite_eq_left ⟨j, hm⟩]
    have hEq : (⟨j, hm⟩ : ∃ k, m ∈ K k).choose = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hβ_disj hne) (⟨j, hm⟩ : ∃ k, m ∈ K k).choose_spec hm
    rw [hEq]
  have hbwd_on_K : ∀ j t m, m ∈ K j → bwd (t, m) = ((Gj j).homeo t).symm m := fun j t m hm => by
    dsimp only [bwd]; rw [dite_eq_left ⟨j, hm⟩]
    have hEq : (⟨j, hm⟩ : ∃ k, m ∈ K k).choose = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hβ_disj hne) (⟨j, hm⟩ : ∃ k, m ∈ K k).choose_spec hm
    rw [hEq]
  have hfwd_out : ∀ t m, m ∉ (⋃ j, U j) → fwd (t, m) = m := fun t m hm => by
    dsimp only [fwd]
    by_cases h : ∃ j, m ∈ K j
    · rw [dite_eq_left h]
      exact hGj_out h.choose t m (fun hU => hm (mem_iUnion.mpr ⟨h.choose, hU⟩))
    · rw [dite_eq_right h]
  have hbwd_out : ∀ t m, m ∉ (⋃ j, U j) → bwd (t, m) = m := fun t m hm => by
    dsimp only [bwd]
    by_cases h : ∃ j, m ∈ K j
    · rw [dite_eq_left h]
      exact hGj_symm_out h.choose t m (fun hU => hm (mem_iUnion.mpr ⟨h.choose, hU⟩))
    · rw [dite_eq_right h]
  have hleft : ∀ t m, bwd (t, fwd (t, m)) = m := fun t m => by
    by_cases h : ∃ j, m ∈ K j
    · rcases h with ⟨j, hm⟩
      rw [hfwd_on_K j t m hm, hbwd_on_K j t _ ((hGj_maps_K j t m).mp hm),
        ((Gj j).homeo t).symm_apply_apply]
    · have hnotU : m ∉ ⋃ j, U j := fun hu => by
        rcases mem_iUnion.mp hu with ⟨j, hj⟩; exact h ⟨j, hUK j hj⟩
      rw [hfwd_out t m hnotU, hbwd_out t m hnotU]
  have hright : ∀ t m, fwd (t, bwd (t, m)) = m := fun t m => by
    by_cases h : ∃ j, m ∈ K j
    · rcases h with ⟨j, hm⟩
      have hsymm_K : ((Gj j).homeo t).symm m ∈ K j := by
        rw [hGj_maps_K j t, ((Gj j).homeo t).apply_symm_apply]; exact hm
      rw [hbwd_on_K j t m hm, hfwd_on_K j t _ hsymm_K, ((Gj j).homeo t).apply_symm_apply]
    · have hnotU : m ∉ ⋃ j, U j := fun hu => by
        rcases mem_iUnion.mp hu with ⟨j, hj⟩; exact h ⟨j, hUK j hj⟩
      rw [hbwd_out t m hnotU, hfwd_out t m hnotU]
  have hcont_fwd : Continuous fwd := by
    let C₀ : Set (unitInterval × M) := Set.univ ×ˢ (⋃ j, U j)ᶜ
    let Cj : κ → Set (unitInterval × M) := fun j => Set.univ ×ˢ K j
    have hC₀_cl : IsClosed C₀ := isClosed_univ.prod (isOpen_iUnion hβ_open).isClosed_compl
    have hCj_cl : ∀ j, IsClosed (Cj j) := fun j => isClosed_univ.prod (hK_cl j)
    have hCj_lf : LocallyFinite Cj := fun p => by
      obtain ⟨V, hVnhds, hVfin⟩ := hβ_lf p.2
      refine ⟨Set.univ ×ˢ V, prod_mem_nhds Filter.univ_mem hVnhds, hVfin.subset fun j hj => ?_⟩
      rcases hj with ⟨q, ⟨_, hqK⟩, ⟨_, hqV⟩⟩
      exact ⟨q.2, hqK, hqV⟩
    have hcov : C₀ ∪ ⋃ j, Cj j = Set.univ := by
      ext ⟨t, m⟩
      simp only [mem_union, mem_iUnion, mem_univ, iff_true, C₀, Cj, mem_prod, true_and, mem_compl_iff]
      by_cases h : m ∈ ⋃ j, U j
      · rcases mem_iUnion.mp h with ⟨j, hj⟩; exact Or.inr ⟨j, hUK j hj⟩
      · exact Or.inl (by simpa [mem_iUnion] using h)
    have hc₀ : ContinuousOn fwd C₀ :=
      continuous_snd.continuousOn.congr fun p hp => hfwd_out p.1 p.2 hp.2
    have hcj : ∀ j, ContinuousOn fwd (Cj j) := fun j =>
      (Gj j).continuous_fwd.continuousOn.congr fun p hp => hfwd_on_K j p.1 p.2 hp.2
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : fwd ⁻¹' S = (C₀ ∩ fwd ⁻¹' S) ∪ ⋃ j, (Cj j ∩ fwd ⁻¹' S) := by
      ext p
      have hp : p ∈ C₀ ∪ ⋃ j, Cj j := hcov.symm ▸ mem_univ p
      simp only [mem_union, mem_iUnion, mem_inter_iff, mem_preimage]
      constructor
      · intro hs
        rcases hp with h | hp'
        · exact Or.inl ⟨h, hs⟩
        · rcases mem_iUnion.mp hp' with ⟨j, hj⟩
          exact Or.inr ⟨j, hj, hs⟩
      · rintro (⟨_, hs⟩ | ⟨_, _, hs⟩) <;> exact hs
    rw [hEq]
    exact (hc₀.preimage_isClosed_of_isClosed hC₀_cl hS).union
      ((hCj_lf.subset fun _ => inter_subset_left).isClosed_iUnion fun j =>
        (hcj j).preimage_isClosed_of_isClosed (hCj_cl j) hS)
  have hcont_bwd : Continuous bwd := by
    let C₀ : Set (unitInterval × M) := Set.univ ×ˢ (⋃ j, U j)ᶜ
    let Cj : κ → Set (unitInterval × M) := fun j => Set.univ ×ˢ K j
    have hC₀_cl : IsClosed C₀ := isClosed_univ.prod (isOpen_iUnion hβ_open).isClosed_compl
    have hCj_cl : ∀ j, IsClosed (Cj j) := fun j => isClosed_univ.prod (hK_cl j)
    have hCj_lf : LocallyFinite Cj := fun p => by
      obtain ⟨V, hVnhds, hVfin⟩ := hβ_lf p.2
      refine ⟨Set.univ ×ˢ V, prod_mem_nhds Filter.univ_mem hVnhds, hVfin.subset fun j hj => ?_⟩
      rcases hj with ⟨q, ⟨_, hqK⟩, ⟨_, hqV⟩⟩
      exact ⟨q.2, hqK, hqV⟩
    have hcov : C₀ ∪ ⋃ j, Cj j = Set.univ := by
      ext ⟨t, m⟩
      simp only [mem_union, mem_iUnion, mem_univ, iff_true, C₀, Cj, mem_prod, true_and, mem_compl_iff]
      by_cases h : m ∈ ⋃ j, U j
      · rcases mem_iUnion.mp h with ⟨j, hj⟩; exact Or.inr ⟨j, hUK j hj⟩
      · exact Or.inl (by simpa [mem_iUnion] using h)
    have hc₀ : ContinuousOn bwd C₀ :=
      continuous_snd.continuousOn.congr fun p hp => hbwd_out p.1 p.2 hp.2
    have hcj : ∀ j, ContinuousOn bwd (Cj j) := fun j =>
      (Gj j).continuous_bwd.continuousOn.congr fun p hp => hbwd_on_K j p.1 p.2 hp.2
    rw [continuous_iff_isClosed]
    intro S hS
    have hEq : bwd ⁻¹' S = (C₀ ∩ bwd ⁻¹' S) ∪ ⋃ j, (Cj j ∩ bwd ⁻¹' S) := by
      ext p
      have hp : p ∈ C₀ ∪ ⋃ j, Cj j := hcov.symm ▸ mem_univ p
      simp only [mem_union, mem_iUnion, mem_inter_iff, mem_preimage]
      constructor
      · intro hs
        rcases hp with h | hp'
        · exact Or.inl ⟨h, hs⟩
        · rcases mem_iUnion.mp hp' with ⟨j, hj⟩
          exact Or.inr ⟨j, hj, hs⟩
      · rintro (⟨_, hs⟩ | ⟨_, _, hs⟩) <;> exact hs
    rw [hEq]
    exact (hc₀.preimage_isClosed_of_isClosed hC₀_cl hS).union
      ((hCj_lf.subset fun _ => inter_subset_left).isClosed_iUnion fun j =>
        (hcj j).preimage_isClosed_of_isClosed (hCj_cl j) hS)
  let G : GlobalIsotopy M :=
    { homeo := fun t =>
        { toFun := fun m => fwd (t, m)
          invFun := fun m => bwd (t, m)
          left_inv := hleft t
          right_inv := hright t
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd
      homeo_zero := Homeomorph.ext fun m => by
        change fwd (0, m) = m
        by_cases h : ∃ j, m ∈ K j
        · rcases h with ⟨j, hm⟩
          rw [hfwd_on_K j 0 m hm, (Gj j).homeo_zero]; rfl
        · dsimp only [fwd]; rw [dite_eq_right h] }
  refine ⟨G, hfwd_out, fun j t θ => ?_, fun j => ?_⟩
  · change fwd (t, β j (θ, ⟨0, by simp [unitDisk]⟩)) = _
    rw [hfwd_on_K j t _ ⟨_, rfl⟩]
    exact hGj_core j t θ
  · have hEq : G.homeo 1 '' (β j '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ ≤ r₁ j})) =
        (Gj j).homeo 1 '' (β j '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ ≤ r₁ j})) := by
      ext m
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with ⟨p, hp, rfl⟩
        refine ⟨β j p, ⟨p, hp, rfl⟩, (hfwd_on_K j 1 _ ⟨p, rfl⟩).symm⟩
      · rintro ⟨x, hx, rfl⟩
        rcases hx with ⟨p, hp, rfl⟩
        refine ⟨β j p, ⟨p, hp, rfl⟩, hfwd_on_K j 1 _ ⟨p, rfl⟩⟩
    rw [hEq, hGj_rad j]

/-- Compactly supported cutoff function on `Euc 2`: equals `1` on `{supNorm x ≤ 1/2}` and `0` on
`{1 ≤ supNorm x}`! -/
def boxCutoff2 (x : Euc 2) : ℝ := max 0 (min 1 (2 - 2 * supNorm x))

lemma continuous_boxCutoff2 : Continuous boxCutoff2 :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_supNorm)))

lemma boxCutoff2_nonneg (x : Euc 2) : 0 ≤ boxCutoff2 x := le_max_left _ _

lemma boxCutoff2_le_one (x : Euc 2) : boxCutoff2 x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma boxCutoff2_eq_one {x : Euc 2} (hx : supNorm x ≤ 1 / 2) : boxCutoff2 x = 1 := by
  unfold boxCutoff2
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

lemma boxCutoff2_eq_zero {x : Euc 2} (hx : 1 ≤ supNorm x) : boxCutoff2 x = 0 := by
  unfold boxCutoff2
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Piecewise-linear 1D vertical shift `v ↦ v - s * (1 - |v|)` on `[-1, 1]` extended by the
identity outside `[-1, 1]`: for `|s| ≤ 1/2`, strictly increasing homeomorphism `ℝ ≃ₜ ℝ`! -/
def plVert1D (s v : ℝ) : ℝ :=
  if |v| ≤ 1 then v - s * (1 - |v|) else v

/-- Exact inverse of `plVert1D s` for `|s| ≤ 1/2`. -/
def plVert1DInv (s w : ℝ) : ℝ :=
  if |w| ≤ 1 then
    if w ≤ -s then (w + s) / (1 - s)
    else (w + s) / (1 + s)
  else w

lemma plVert1D_zero (v : ℝ) : plVert1D 0 v = v := by
  unfold plVert1D; split_ifs <;> ring

lemma plVert1D_of_abs_ge_one (s v : ℝ) (hv : 1 ≤ |v|) : plVert1D s v = v := by
  unfold plVert1D
  by_cases h : |v| ≤ 1
  · rw [ite_eq_left h, le_antisymm h hv]; ring
  · rw [ite_eq_right h]

lemma plVert1D_abs_le_one {s v : ℝ} (hs : |s| ≤ 1 / 2) (hv : |v| ≤ 1) :
    |plVert1D s v| ≤ 1 := by
  unfold plVert1D; rw [ite_eq_left hv]
  have hs1 : -(1 / 2 : ℝ) ≤ s ∧ s ≤ 1 / 2 := abs_le.mp hs
  have hv1 : -1 ≤ v ∧ v ≤ 1 := abs_le.mp hv
  rw [abs_le]
  by_cases hv0 : 0 ≤ v
  · rw [abs_of_nonneg hv0]; constructor <;> nlinarith
  · rw [abs_of_neg (lt_of_not_ge hv0)]; constructor <;> nlinarith

lemma plVert1DInv_plVert1D {s v : ℝ} (hs : |s| ≤ 1 / 2) :
    plVert1DInv s (plVert1D s v) = v := by
  have hs1 : -(1 / 2 : ℝ) ≤ s ∧ s ≤ 1 / 2 := abs_le.mp hs
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  by_cases hv : |v| ≤ 1
  · have hw : |plVert1D s v| ≤ 1 := plVert1D_abs_le_one hs hv
    unfold plVert1DInv; rw [ite_eq_left hw]
    unfold plVert1D; rw [ite_eq_left hv]
    by_cases hv0 : v ≤ 0
    · have habs : |v| = -v := abs_of_nonpos hv0
      have hle : v - s * (1 - |v|) ≤ -s := by rw [habs]; nlinarith
      rw [ite_eq_left hle, habs]; field_simp [h1m.ne']; ring
    · push Not at hv0
      have habs : |v| = v := abs_of_pos hv0
      have hgt : ¬ (v - s * (1 - |v|) ≤ -s) := by rw [habs]; nlinarith
      rw [ite_eq_right hgt, habs]; field_simp [h1p.ne']; ring
  · unfold plVert1D; rw [ite_eq_right hv]
    unfold plVert1DInv; rw [ite_eq_right hv]

lemma plVert1D_plVert1DInv {s w : ℝ} (hs : |s| ≤ 1 / 2) :
    plVert1D s (plVert1DInv s w) = w := by
  have hs1 : -(1 / 2 : ℝ) ≤ s ∧ s ≤ 1 / 2 := abs_le.mp hs
  have h1p : 0 < 1 + s := by linarith
  have h1m : 0 < 1 - s := by linarith
  by_cases hw : |w| ≤ 1
  · have hw1 : -1 ≤ w ∧ w ≤ 1 := abs_le.mp hw
    unfold plVert1DInv; rw [ite_eq_left hw]
    by_cases hle : w ≤ -s
    · rw [ite_eq_left hle]
      have hv0 : (w + s) / (1 - s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1m.le
      have hvm1 : -1 ≤ (w + s) / (1 - s) := by
        rw [le_div_iff₀ h1m]; linarith
      have hvabs : |(w + s) / (1 - s)| ≤ 1 := abs_le.mpr ⟨hvm1, by linarith⟩
      unfold plVert1D; rw [ite_eq_left hvabs, abs_of_nonpos hv0]
      field_simp [h1m.ne']; ring
    · push Not at hle
      rw [ite_eq_right (not_le.mpr hle)]
      have hv0 : 0 < (w + s) / (1 + s) := div_pos (by linarith) h1p
      have hv1 : (w + s) / (1 + s) ≤ 1 := by
        rw [div_le_iff₀ h1p]; linarith
      have hvabs : |(w + s) / (1 + s)| ≤ 1 := abs_le.mpr ⟨by linarith, hv1⟩
      unfold plVert1D; rw [ite_eq_left hvabs, abs_of_pos hv0]
      field_simp [h1p.ne']; ring
  · unfold plVert1DInv; rw [ite_eq_right hw]
    unfold plVert1D; rw [ite_eq_right hw]

lemma continuous_plVert1D : Continuous (fun p : ℝ × ℝ => plVert1D p.1 p.2) := by
  let S₁ : Set (ℝ × ℝ) := {p | |p.2| ≤ 1}
  let S₂ : Set (ℝ × ℝ) := {p | 1 ≤ |p.2|}
  have hS₁ : IsClosed S₁ := isClosed_le (continuous_abs.comp continuous_snd) continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const (continuous_abs.comp continuous_snd)
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext p; simp only [mem_union, mem_univ, iff_true, S₁, S₂, mem_ofPred_eq]; exact le_total _ _
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => plVert1D p.1 p.2) S₁ :=
    (continuous_snd.sub (continuous_fst.mul (continuous_const.sub (continuous_abs.comp continuous_snd)))).continuousOn.congr
      fun p hp => by
        have hp' : |p.2| ≤ 1 := hp
        change plVert1D p.1 p.2 = p.2 - p.1 * (1 - |p.2|)
        unfold plVert1D; rw [ite_eq_left hp']
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => plVert1D p.1 p.2) S₂ :=
    continuous_snd.continuousOn.congr fun p hp => plVert1D_of_abs_ge_one p.1 p.2 hp
  have h := hc1.union_of_isClosed hc2 hS₁ hS₂
  rw [hcov] at h; exact continuousOn_univ.mp h

lemma continuousOn_plVert1DInv :
    ContinuousOn (fun p : ℝ × ℝ => plVert1DInv p.1 p.2) {p : ℝ × ℝ | |p.1| ≤ 1 / 2} := by
  let D : Set (ℝ × ℝ) := {p | |p.1| ≤ 1 / 2}
  let A₁ : Set (ℝ × ℝ) := {p ∈ D | |p.2| ≤ 1 ∧ p.2 ≤ -p.1}
  let A₂ : Set (ℝ × ℝ) := {p ∈ D | |p.2| ≤ 1 ∧ -p.1 ≤ p.2}
  let A₃ : Set (ℝ × ℝ) := {p ∈ D | 1 ≤ |p.2|}
  have hD : IsClosed D := isClosed_le (continuous_abs.comp continuous_fst) continuous_const
  have hA₁ : IsClosed A₁ := hD.inter ((isClosed_le (continuous_abs.comp continuous_snd) continuous_const).inter
    (isClosed_le continuous_snd continuous_fst.neg))
  have hA₂ : IsClosed A₂ := hD.inter ((isClosed_le (continuous_abs.comp continuous_snd) continuous_const).inter
    (isClosed_le continuous_fst.neg continuous_snd))
  have hA₃ : IsClosed A₃ := hD.inter (isClosed_le continuous_const (continuous_abs.comp continuous_snd))
  have hcov : D ⊆ (A₁ ∪ A₂) ∪ A₃ := fun p hp => by
    by_cases h1 : |p.2| ≤ 1
    · rcases le_total p.2 (-p.1) with h2 | h2
      · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
      · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
    · exact Or.inr ⟨hp, le_of_not_ge h1⟩
  have hc1 : ContinuousOn (fun p : ℝ × ℝ => plVert1DInv p.1 p.2) A₁ := by
    refine ((continuousOn_snd.add continuousOn_fst).div
      ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_fst) fun p hp => by
        have h1 : |p.1| ≤ 1 / 2 := hp.1
        have := (abs_le.mp h1).2
        change (1 : ℝ) - p.1 ≠ 0; linarith).congr fun p hp => ?_
    change plVert1DInv p.1 p.2 = (p.2 + p.1) / (1 - p.1)
    unfold plVert1DInv; rw [ite_eq_left hp.2.1, ite_eq_left hp.2.2]
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => plVert1DInv p.1 p.2) A₂ := by
    refine ((continuousOn_snd.add continuousOn_fst).div
      ((continuousOn_const (c := (1 : ℝ))).add continuousOn_fst) fun p hp => by
        have h1 : |p.1| ≤ 1 / 2 := hp.1
        have := (abs_le.mp h1).1
        change (1 : ℝ) + p.1 ≠ 0; linarith).congr fun p hp => ?_
    change plVert1DInv p.1 p.2 = (p.2 + p.1) / (1 + p.1)
    unfold plVert1DInv; rw [ite_eq_left hp.2.1]
    by_cases hle : p.2 ≤ -p.1
    · rw [ite_eq_left hle]
      have h0 : p.2 + p.1 = 0 := by linarith [hp.2.2]
      rw [h0, zero_div, zero_div]
    · rw [ite_eq_right hle]
  have hc3 : ContinuousOn (fun p : ℝ × ℝ => plVert1DInv p.1 p.2) A₃ := by
    refine continuousOn_snd.congr fun p hp => ?_
    unfold plVert1DInv
    by_cases hle : |p.2| ≤ 1
    · rw [ite_eq_left hle]
      have habs : |p.2| = 1 := le_antisymm hle hp.2
      have h1 : |p.1| ≤ 1 / 2 := hp.1
      have hs := abs_le.mp h1
      rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
      · have hnot : ¬ (p.2 ≤ -p.1) := by linarith
        rw [ite_eq_right hnot, hpos]; field_simp [show (1 : ℝ) + p.1 ≠ 0 by linarith]
      · have hle' : p.2 ≤ -p.1 := by linarith
        rw [ite_eq_left hle', hneg]; field_simp [show (1 : ℝ) - p.1 ≠ 0 by linarith]; ring
    · rw [ite_eq_right hle]
  exact ((hc1.union_of_isClosed hc2 hA₁ hA₂).union_of_isClosed hc3 (hA₁.union hA₂) hA₃).mono hcov

/-- 1D compactly supported cutoff function: equals `1` on `|u| ≤ 1/2` and `0` on `1 ≤ |u|`. -/
def boxCutoff1 (u : ℝ) : ℝ := max 0 (min 1 (2 - 2 * |u|))

lemma continuous_boxCutoff1 : Continuous boxCutoff1 :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_abs)))

lemma boxCutoff1_nonneg (u : ℝ) : 0 ≤ boxCutoff1 u := le_max_left _ _

lemma boxCutoff1_le_one (u : ℝ) : boxCutoff1 u ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma boxCutoff1_eq_one {u : ℝ} (hu : |u| ≤ 1 / 2) : boxCutoff1 u = 1 := by
  unfold boxCutoff1
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

lemma boxCutoff1_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : boxCutoff1 u = 0 := by
  unfold boxCutoff1
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- **Local Transverse-Intersection Straightening Isotopy (`exists_local_transverse_graph_straighten_isotopy`)**:
Given ANY continuous graph `g : Euc 2 → Euc 2` with `g 0 = 0` and `∀ x, supNorm x ≤ 1 → supNorm (g x) ≤ 1/4`,
constructs a compactly supported `H : GlobalIsotopy (Euc 2 × Euc 2)` as a composition of two
triangular piecewise-linear shears (first in `y₀` gated by `boxCutoff1 y₁`, then in `y₁` gated by
`boxCutoff1 y₀'`) such that:
1. `H` fixes `{p | 1 ≤ supNorm p.1 ∨ 1 ≤ supNorm p.2}` pointwise for all `t`,
2. `H` fixes the vertical 2-plane `{0} × Euc 2` (the belt sphere!) pointwise for all `t`,
3. `H.homeo 1` carries `{(x, g x) | supNorm x ≤ 1/2}` **IDENTICALLY** onto `{(x, 0) | supNorm x ≤ 1/2}`! -/
theorem exists_local_transverse_graph_straighten_isotopy
    (g : Euc 2 → Euc 2) (hg_cont : Continuous g) (hg0 : g 0 = 0)
    (hg_bd : ∀ x : Euc 2, supNorm x ≤ 1 → supNorm (g x) ≤ 1 / 4) :
    ∃ H : GlobalIsotopy (Euc 2 × Euc 2),
      (∀ (t : unitInterval) (p : Euc 2 × Euc 2),
        (1 ≤ supNorm p.1 ∨ 1 ≤ supNorm p.2) → H.homeo t p = p) ∧
      (∀ (t : unitInterval) (y : Euc 2), H.homeo t (0, y) = (0, y)) ∧
      (∀ x : Euc 2, supNorm x ≤ 1 / 2 → H.homeo 1 (x, g x) = (x, 0)) := by
  let shiftAt : unitInterval → Euc 2 → ℝ → Fin 2 → ℝ := fun t x u i =>
    let val : ℝ := max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) (g x i))
    t.1 * boxCutoff2 x * boxCutoff1 u * (val / (1 - |val|))
  have hshift_bd : ∀ t x u i, |shiftAt t x u i| ≤ 1 / 2 := fun t x u i => by
    dsimp only [shiftAt]
    set val : ℝ := max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) (g x i))
    have hval_lo : -(1 / 4 : ℝ) ≤ val := le_max_left _ _
    have hval_hi : val ≤ 1 / 4 := max_le (by norm_num) (min_le_left _ _)
    have hval_abs : |val| ≤ 1 / 4 := abs_le.mpr ⟨hval_lo, hval_hi⟩
    have hq_abs : |val / (1 - |val|)| ≤ 1 / 3 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 - |val|), div_le_iff₀ (by linarith)]
      linarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg t.2.1, abs_of_nonneg (boxCutoff2_nonneg x),
      abs_of_nonneg (boxCutoff1_nonneg u)]
    have h1 : t.1 * boxCutoff2 x ≤ 1 := by nlinarith [t.2.1, t.2.2, boxCutoff2_nonneg x, boxCutoff2_le_one x]
    have h10 : 0 ≤ t.1 * boxCutoff2 x := mul_nonneg t.2.1 (boxCutoff2_nonneg x)
    have h2 : t.1 * boxCutoff2 x * boxCutoff1 u ≤ 1 := by
      nlinarith [boxCutoff1_nonneg u, boxCutoff1_le_one u]
    have h20 : 0 ≤ t.1 * boxCutoff2 x * boxCutoff1 u := mul_nonneg h10 (boxCutoff1_nonneg u)
    nlinarith [abs_nonneg (val / (1 - |val|))]
  have hshift_cont : ∀ i : Fin 2,
      Continuous (fun p : (unitInterval × Euc 2) × ℝ => shiftAt p.1.1 p.1.2 p.2 i) := fun i => by
    let valF : (unitInterval × Euc 2) × ℝ → ℝ := fun p =>
      max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) (g p.1.2 i))
    have hval_cont : Continuous valF :=
      continuous_const.max (continuous_const.min
        ((PiLp.continuous_apply 2 _ i).comp (hg_cont.comp (continuous_snd.comp continuous_fst))))
    exact (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_boxCutoff2.comp (continuous_snd.comp continuous_fst))).mul
      (continuous_boxCutoff1.comp continuous_snd)).mul
      (hval_cont.div (continuous_const.sub (continuous_abs.comp hval_cont)) fun p => by
        have hlo : -(1 / 4 : ℝ) ≤ valF p := le_max_left _ _
        have hhi : valF p ≤ 1 / 4 := max_le (by norm_num) (min_le_left _ _)
        have habs : |valF p| ≤ 1 / 4 := abs_le.mpr ⟨hlo, hhi⟩
        linarith)
  -- Shear 1 moves `y₀` fixing `y₁`; Shear 2 moves `y₁` fixing `y₀'`:
  let fwd : unitInterval × (Euc 2 × Euc 2) → Euc 2 × Euc 2 := fun p =>
    let y0' : ℝ := plVert1D (shiftAt p.1 p.2.1 (p.2.2 1) 0) (p.2.2 0)
    let y1' : ℝ := plVert1D (shiftAt p.1 p.2.1 y0' 1) (p.2.2 1)
    (p.2.1, WithLp.toLp 2 ![y0', y1'])
  let bwd : unitInterval × (Euc 2 × Euc 2) → Euc 2 × Euc 2 := fun p =>
    let y1 : ℝ := plVert1DInv (shiftAt p.1 p.2.1 (p.2.2 0) 1) (p.2.2 1)
    let y0 : ℝ := plVert1DInv (shiftAt p.1 p.2.1 y1 0) (p.2.2 0)
    (p.2.1, WithLp.toLp 2 ![y0, y1])
  have hy0'_cont : Continuous (fun p : unitInterval × (Euc 2 × Euc 2) =>
      plVert1D (shiftAt p.1 p.2.1 (p.2.2 1) 0) (p.2.2 0)) :=
    continuous_plVert1D.comp
      (((hshift_cont 0).comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          ((PiLp.continuous_apply 2 _ 1).comp (continuous_snd.comp continuous_snd)))).prodMk
        ((PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_snd)))
  have hy1'_cont : Continuous (fun p : unitInterval × (Euc 2 × Euc 2) =>
      plVert1D (shiftAt p.1 p.2.1 (plVert1D (shiftAt p.1 p.2.1 (p.2.2 1) 0) (p.2.2 0)) 1) (p.2.2 1)) :=
    continuous_plVert1D.comp
      (((hshift_cont 1).comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk hy0'_cont)).prodMk
        ((PiLp.continuous_apply 2 _ 1).comp (continuous_snd.comp continuous_snd)))
  have hcont_fwd : Continuous fwd := by
    refine (continuous_fst.comp continuous_snd).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact hy0'_cont
    · exact hy1'_cont
  have hy1_bwd_cont : Continuous (fun p : unitInterval × (Euc 2 × Euc 2) =>
      plVert1DInv (shiftAt p.1 p.2.1 (p.2.2 0) 1) (p.2.2 1)) :=
    continuousOn_plVert1DInv.comp_continuous
      (((hshift_cont 1).comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          ((PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_snd)))).prodMk
        ((PiLp.continuous_apply 2 _ 1).comp (continuous_snd.comp continuous_snd)))
      (fun p => hshift_bd p.1 p.2.1 (p.2.2 0) 1)
  have hy0_bwd_cont : Continuous (fun p : unitInterval × (Euc 2 × Euc 2) =>
      plVert1DInv (shiftAt p.1 p.2.1 (plVert1DInv (shiftAt p.1 p.2.1 (p.2.2 0) 1) (p.2.2 1)) 0) (p.2.2 0)) :=
    continuousOn_plVert1DInv.comp_continuous
      (((hshift_cont 0).comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk hy1_bwd_cont)).prodMk
        ((PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_snd)))
      (fun p => hshift_bd p.1 p.2.1 _ 0)
  have hcont_bwd : Continuous bwd := by
    refine (continuous_fst.comp continuous_snd).prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact hy0_bwd_cont
    · exact hy1_bwd_cont
  let H : GlobalIsotopy (Euc 2 × Euc 2) :=
    { homeo := fun t =>
        { toFun := fun p => fwd (t, p)
          invFun := fun p => bwd (t, p)
          left_inv := fun p => by
            refine Prod.ext rfl ?_
            set y0' : ℝ := plVert1D (shiftAt t p.1 (p.2 1) 0) (p.2 0)
            set y1' : ℝ := plVert1D (shiftAt t p.1 y0' 1) (p.2 1)
            have h1 : plVert1DInv (shiftAt t p.1 y0' 1) y1' = p.2 1 :=
              plVert1DInv_plVert1D (hshift_bd t p.1 y0' 1)
            have h0 : plVert1DInv (shiftAt t p.1 (p.2 1) 0) y0' = p.2 0 :=
              plVert1DInv_plVert1D (hshift_bd t p.1 (p.2 1) 0)
            ext i; fin_cases i
            · change plVert1DInv (shiftAt t p.1 (plVert1DInv (shiftAt t p.1 y0' 1) y1') 0) y0' = p.2 0
              rw [h1, h0]
            · change plVert1DInv (shiftAt t p.1 y0' 1) y1' = p.2 1
              exact h1
          right_inv := fun p => by
            refine Prod.ext rfl ?_
            set y1 : ℝ := plVert1DInv (shiftAt t p.1 (p.2 0) 1) (p.2 1)
            set y0 : ℝ := plVert1DInv (shiftAt t p.1 y1 0) (p.2 0)
            have h0 : plVert1D (shiftAt t p.1 y1 0) y0 = p.2 0 :=
              plVert1D_plVert1DInv (hshift_bd t p.1 y1 0)
            have h1 : plVert1D (shiftAt t p.1 (p.2 0) 1) y1 = p.2 1 :=
              plVert1D_plVert1DInv (hshift_bd t p.1 (p.2 0) 1)
            ext i; fin_cases i
            · change plVert1D (shiftAt t p.1 y1 0) y0 = p.2 0
              exact h0
            · change plVert1D (shiftAt t p.1 (plVert1D (shiftAt t p.1 y1 0) y0) 1) y1 = p.2 1
              rw [h0, h1]
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd
      homeo_zero := Homeomorph.ext fun p => Prod.ext rfl (by
        have hs0 : ∀ u i, shiftAt 0 p.1 u i = 0 := fun u i => by
          dsimp only [shiftAt]; change (0 : ℝ) * _ * _ * _ = 0; ring
        ext i; fin_cases i
        · change plVert1D (shiftAt 0 p.1 (p.2 1) 0) (p.2 0) = p.2 0
          rw [hs0, plVert1D_zero]
        · change plVert1D (shiftAt 0 p.1 _ 1) (p.2 1) = p.2 1
          rw [hs0, plVert1D_zero]) }
  refine ⟨H, fun t p hp => ?_, fun t y => ?_, fun x hx => ?_⟩
  · rcases hp with hx1 | hy1
    · have hs0 : ∀ u i, shiftAt t p.1 u i = 0 := fun u i => by
        dsimp only [shiftAt]; rw [boxCutoff2_eq_zero hx1]; ring
      refine Prod.ext rfl ?_
      ext i; fin_cases i
      · change plVert1D (shiftAt t p.1 (p.2 1) 0) (p.2 0) = p.2 0
        rw [hs0, plVert1D_zero]
      · change plVert1D (shiftAt t p.1 _ 1) (p.2 1) = p.2 1
        rw [hs0, plVert1D_zero]
    · have hcoord : 1 ≤ |p.2 0| ∨ 1 ≤ |p.2 1| := by
        by_contra hnot
        push Not at hnot
        have hlt : supNorm p.2 < 1 := by
          have hle : supNorm p.2 ≤ max |p.2 0| |p.2 1| := by
            rw [supNorm_le_iff (le_trans (abs_nonneg _) (le_max_left _ _))]
            intro i; fin_cases i
            · exact le_max_left _ _
            · exact le_max_right _ _
          exact lt_of_le_of_lt hle (max_lt hnot.1 hnot.2)
        linarith
      refine Prod.ext rfl ?_
      rcases hcoord with h0 | h1
      · have hy0' : plVert1D (shiftAt t p.1 (p.2 1) 0) (p.2 0) = p.2 0 :=
          plVert1D_of_abs_ge_one _ _ h0
        have hs1 : shiftAt t p.1 (p.2 0) 1 = 0 := by
          dsimp only [shiftAt]; rw [boxCutoff1_eq_zero h0]; ring
        ext i; fin_cases i
        · exact hy0'
        · change plVert1D (shiftAt t p.1 (plVert1D (shiftAt t p.1 (p.2 1) 0) (p.2 0)) 1) (p.2 1) = p.2 1
          rw [hy0', hs1, plVert1D_zero]
      · have hs0 : shiftAt t p.1 (p.2 1) 0 = 0 := by
          dsimp only [shiftAt]; rw [boxCutoff1_eq_zero h1]; ring
        have hy0' : plVert1D (shiftAt t p.1 (p.2 1) 0) (p.2 0) = p.2 0 := by
          rw [hs0, plVert1D_zero]
        ext i; fin_cases i
        · exact hy0'
        · change plVert1D (shiftAt t p.1 (plVert1D (shiftAt t p.1 (p.2 1) 0) (p.2 0)) 1) (p.2 1) = p.2 1
          exact plVert1D_of_abs_ge_one _ _ h1
  · have hs0 : ∀ u i, shiftAt t 0 u i = 0 := fun u i => by
      dsimp only [shiftAt]; rw [hg0]; norm_num
    refine Prod.ext rfl ?_
    ext i; fin_cases i
    · change plVert1D (shiftAt t 0 (y 1) 0) (y 0) = y 0
      rw [hs0, plVert1D_zero]
    · change plVert1D (shiftAt t 0 _ 1) (y 1) = y 1
      rw [hs0, plVert1D_zero]
  · refine Prod.ext rfl ?_
    have hgx : supNorm (g x) ≤ 1 / 4 := hg_bd x (by linarith)
    have h0 : |g x 0| ≤ 1 / 4 := (abs_apply_le_supNorm (g x) 0).trans hgx
    have h1 : |g x 1| ≤ 1 / 4 := (abs_apply_le_supNorm (g x) 1).trans hgx
    have h0b := abs_le.mp h0
    have h1b := abs_le.mp h1
    have hy0'_zero : plVert1D (shiftAt 1 x (g x 1) 0) (g x 0) = 0 := by
      have hval : max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) (g x 0)) = g x 0 := by
        rw [min_eq_right h0b.2, max_eq_right h0b.1]
      have hs : shiftAt 1 x (g x 1) 0 = g x 0 / (1 - |g x 0|) := by
        dsimp only [shiftAt]
        rw [boxCutoff2_eq_one hx, boxCutoff1_eq_one (by linarith), hval]; simp
      rw [hs]; unfold plVert1D; rw [ite_eq_left (by linarith)]
      rw [div_mul_cancel₀ _ (by linarith : 1 - |g x 0| ≠ 0), sub_self]
    have hy1'_zero : plVert1D (shiftAt 1 x 0 1) (g x 1) = 0 := by
      have hval : max (-(1 / 4 : ℝ)) (min (1 / 4 : ℝ) (g x 1)) = g x 1 := by
        rw [min_eq_right h1b.2, max_eq_right h1b.1]
      have hs : shiftAt 1 x 0 1 = g x 1 / (1 - |g x 1|) := by
        dsimp only [shiftAt]
        rw [boxCutoff2_eq_one hx, boxCutoff1_eq_one (by norm_num), hval]; simp
      rw [hs]; unfold plVert1D; rw [ite_eq_left (by linarith)]
      rw [div_mul_cancel₀ _ (by linarith : 1 - |g x 1| ≠ 0), sub_self]
    ext i; fin_cases i
    · exact hy0'_zero
    · change plVert1D (shiftAt 1 x (plVert1D (shiftAt 1 x (g x 1) 0) (g x 0)) 1) (g x 1) = 0
      rw [hy0'_zero, hy1'_zero]

end Part3NormalTubeShrinkAndStraighten

/-! ## Part 4 — Concrete Non-Vacuity Witnesses -/

section Part4NonVacuityWitnessesStep5

private lemma supNorm_e0_2d : supNorm (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) = 1 := by
  apply le_antisymm
  · rw [supNorm_le_iff (by norm_num)]; intro i; fin_cases i <;> simp
  · exact le_trans (by norm_num) (abs_apply_le_supNorm (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) 0)

/-- **Witness 4A (`nonvacuity_gOuterAttHomeo_and_glue`)**:
Verifies `gOuterAttHomeo` maps `OuterB4Att` homeomorphically onto `Q4` and maps `B4Att` literally
onto `scaleHalfQ4 '' Q4`! -/
theorem nonvacuity_gOuterAttHomeo_and_glue :
    let q0 : P5 := (WithLp.toLp 2 ![(1 : ℝ), 0], (0 : Euc 2), 1 / 3)
    ∃ hAtt : q0 ∈ B4Att,
      (gOuterAttHomeo ⟨q0, B4Att_subset_OuterB4Att hAtt⟩).1 =
        (scaleHalfQ4 (gAttHomeo ⟨q0, hAtt⟩)).1 := by
  intro q0
  have hAtt : q0 ∈ B4Att :=
    ⟨mem_Q5_iff.mpr ⟨le_of_eq supNorm_e0_2d,
      show supNorm (0 : Euc 2) ≤ 1 from by rw [supNorm_zero]; norm_num, by norm_num, by norm_num⟩,
      Or.inl supNorm_e0_2d⟩
  exact ⟨hAtt, congrArg Subtype.val (gOuterAttHomeo_on_B4Att hAtt)⟩

/-- **Witness 4B (`nonvacuity_local_transverse_graph_straighten_euc4`)**:
Flattens the genuinely curved quadratic graph `g(x) = (x₀²/8, x₁²/8)` in `Euc 2 × Euc 2`
identically onto `[-1/2, 1/2]² × {0}` while fixing `([-1, 1]² × [-1, 1]²)ᶜ` and `{0} × Euc 2`
pointwise! -/
theorem nonvacuity_local_transverse_graph_straighten_euc4 :
    let g : Euc 2 → Euc 2 := fun x => WithLp.toLp 2 ![x 0 ^ 2 / 8, x 1 ^ 2 / 8]
    ∃ H : GlobalIsotopy (Euc 2 × Euc 2),
      (∀ (t : unitInterval) (p : Euc 2 × Euc 2),
        (1 ≤ supNorm p.1 ∨ 1 ≤ supNorm p.2) → H.homeo t p = p) ∧
      (∀ (t : unitInterval) (y : Euc 2), H.homeo t (0, y) = (0, y)) ∧
      (∀ x : Euc 2, supNorm x ≤ 1 / 2 → H.homeo 1 (x, g x) = (x, 0)) := by
  intro g
  refine exists_local_transverse_graph_straighten_isotopy g ?_ ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (((PiLp.continuous_apply 2 _ 0).pow 2).div_const 8)
    · exact (((PiLp.continuous_apply 2 _ 1).pow 2).div_const 8)
  · ext i; fin_cases i <;> simp [g]
  · intro x hx
    rw [supNorm_le_iff (by norm_num)]
    intro i
    fin_cases i
    · have hxi : |x 0| ≤ 1 := (abs_apply_le_supNorm x 0).trans hx
      have hsq : x 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
      change |x 0 ^ 2 / 8| ≤ 1 / 4
      rw [abs_of_nonneg (by positivity)]; linarith
    · have hxi : |x 1| ≤ 1 := (abs_apply_le_supNorm x 1).trans hx
      have hsq : x 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
      change |x 1 ^ 2 / 8| ≤ 1 / 4
      rw [abs_of_nonneg (by positivity)]; linarith

end Part4NonVacuityWitnessesStep5

end Poincare4DModern.Outer
