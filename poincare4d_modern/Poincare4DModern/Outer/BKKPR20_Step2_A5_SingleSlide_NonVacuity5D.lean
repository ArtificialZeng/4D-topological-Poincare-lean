import Poincare4DModern.Outer.BKKPR20_Step2_A5_EuclideanCobordism5D
import Poincare4DModern.Outer.BKKPR20_Step2_A5_SingleSlideUpper5D

/-!
# W2-A5 — Decision 8 Concrete Euclidean Non-Vacuity Witness for the Single Framed Neck Slide

Realizes the COMPLETE conclusion of `Step2SingleAnnularHandleSlideUpperHalf5D_A5` (for BOTH signs
`pos : Bool`) on our concrete zero-quotient 5D Euclidean upper 3-handle cobordism
`nvUpperHalf_A5 : RegularUpper3Half5D nvW_A5 Euc4 nvM1_A5 (Fin 4)`:
- Two parallel unknotted attaching 2-spheres `nvAtt_A5 0` (handle `a = 0`) and `nvAtt_A5 1`
  (handle `b = 1`) in `Euc4`, with an additional active block handle `2 ∈ K_other := {2}`,
  an inactive handle `3 ∉ S_blk` (non-vacuously exercising all inactive `hiBelt3`/`hiTube`/`H3`/`h3Chart`
  preservation clauses), and an explicit outside-collar point `nvM1OutPt_A5 : nvM1_A5` (non-vacuously
  exercising the outside-collar preservation clause).
- An explicit continuous guiding arc `nvGuidingArc_A5 : unitInterval → Euc4` connecting
  `(nvAtt_A5 0).core` to `(nvAtt_A5 1).core` inside `nvUBlk_A5` while avoiding `nvAtt_A5 2`,
  `nvAtt_A5 3`, and both transverse test 2-spheres `nvTestFamily_A5 0`, `nvTestFamily_A5 1`
  (which themselves have verified nonempty 2-point transverse intersections with `nvAtt_A5 0`
  and `nvAtt_A5 1`).
- Also explicitly witnesses the corrected `7/4` radial cutoff of `dent_beltExpand_exact_geometry_4d_v2`
  (`step2_dent_beltExpand_7_4_A5_nonvacuous`), proving nontrivial cap displacement `(0,0,13/8,0) ↦ (0,0,3/2,0)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold RealInnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
private local instance instZeroClosedD2_A5_NonVacuity : Zero ClosedD2 :=
  ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

section NonVacuityWitnessA5

/-- Concrete exterior point `(50, 0, 0, 0) ∈ Euc4`, well outside `nvUBlk_A5` and all four handles. -/
def nvOutEuc4_A5 : Euc4 := WithLp.toLp 2 ![50, 0, 0, 0]

lemma nvOutEuc4_normCoord_gt_two_A5 (j : Fin 4) : 2 < ‖nvNormCoord_A5 j nvOutEuc4_A5‖ := by
  by_contra hle
  push Not at hle
  have hx0 := (abs_le.mp (nvVec3_norm_bounds_of_nvNormCoord_A5 j le_rfl hle).2.2.2.2).2
  change 50 - nvCenter_A5 j ≤ 5 / 4 at hx0
  fin_cases j <;> simp [nvCenter_A5] at hx0 <;> linarith

/-- Concrete top-boundary point in `nvM1_A5` witnessing the outside-collar preservation clause. -/
def nvM1OutPt_A5 : nvM1_A5 :=
  ⟨(nvOutEuc4_A5, 0), Or.inl ⟨rfl, fun j => by linarith [nvOutEuc4_normCoord_gt_two_A5 j]⟩⟩

lemma nvM1OutPt_not_H3_A5 (k : Fin 4) :
    (nvUpperHalf_A5.hi.collarHiHomeo.symm (nvM1OutPt_A5, 0)).1 ∉ nvUpperHalf_A5.hi.H3 k := by
  rintro ⟨x, y, hEq⟩
  have h0 := congrArg (fun w : AmbW_A5 => w.1.1 0) hEq
  change 50 = (nvHandlePoint_A5 k x.1 y.1).1 0 at h0
  have hb := (abs_le.mp (nvHandlePoint_x0_bound_A5 k
    (mem_closedBall_zero_iff.mp x.2) (mem_closedBall_zero_iff.mp y.2))).2
  rw [← h0] at hb
  fin_cases k <;> simp [nvCenter_A5] at hb <;> linarith

lemma nvM1OutPt_not_botEmb_UBlk_A5 :
    ∀ m ∈ nvUBlk_A5, nvUpperHalf_A5.hi.botEmb m ≠ (nvUpperHalf_A5.hi.collarHiHomeo.symm (nvM1OutPt_A5, 0)).1 := by
  intro m hm hEq
  have h0 := congrArg (fun z : nvW_A5 => z.1.1.1 0) hEq
  change m 0 = 50 at h0
  have hm' : m 0 < 25 := hm
  linarith

/-- **Decision 8 Non-Vacuity Witness (`step2_single_annular_handle_slide_upperHalf_A5_nonvacuous`)**:
For BOTH signs `pos : Bool`, the complete conclusion of `Step2SingleAnnularHandleSlideUpperHalf5D_A5`
is realized unconditionally on our concrete Euclidean 5D upper 3-handle cobordism `nvUpperHalf_A5`
(with two parallel unknotted 2-spheres `nvAtt_A5 0`, `nvAtt_A5 1`, active handle `2 ∈ K_other`,
inactive handle `3 ∉ S_blk`, explicit guiding arc `nvGuidingArc_A5`, concrete nonempty transverse
test intersections `nvTestFamily_A5`, and concrete outside-collar witness `nvM1OutPt_A5`). -/
theorem step2_single_annular_handle_slide_upperHalf_A5_nonvacuous (pos : Bool) :
    let a : Fin 4 := 0
    let b : Fin 4 := 1
    let K_other : Finset (Fin 4) := {2}
    let S_blk : Finset (Fin 4) := insert a (insert b K_other)
    let att : ∀ k ∈ S_blk, AnnularCInfFramedSphere Euc4 ∅ := fun k _ => nvAtt_A5 k
    let s₀ : ℝ := 1 / 2
    -- Explicit guiding arc, nonempty transverse test hits, inactive handle `3`, and outside collar point:
    (Continuous nvGuidingArc_A5 ∧
      nvGuidingArc_A5 0 ∈ Set.range (nvAtt_A5 a).core ∧
      nvGuidingArc_A5 1 ∈ Set.range (nvAtt_A5 b).core ∧
      (∀ t : unitInterval, nvGuidingArc_A5 t ∈ nvUBlk_A5) ∧
      (∀ t : unitInterval, nvGuidingArc_A5 t ∉ Set.range (nvAtt_A5 2).core) ∧
      (∀ t : unitInterval, nvGuidingArc_A5 t ∉ Set.range (nvAtt_A5 3).core) ∧
      (∀ (i : Fin 2) (t : unitInterval), nvGuidingArc_A5 t ∉ Set.range (nvTestFamily_A5 i).core)) ∧
    ({p : SphereS2 × SphereS2 | (nvTestFamily_A5 0).core p.1 = (nvAtt_A5 a).core p.2}.Nonempty ∧
      {p : SphereS2 × SphereS2 | (nvTestFamily_A5 1).core p.1 = (nvAtt_A5 b).core p.2}.Nonempty) ∧
    ((3 : Fin 4) ∉ S_blk) ∧
    ((∀ k ∈ S_blk, (nvUpperHalf_A5.hi.collarHiHomeo.symm (nvM1OutPt_A5, 0)).1 ∉ nvUpperHalf_A5.hi.H3 k) ∧
      (∀ m ∈ nvUBlk_A5, nvUpperHalf_A5.hi.botEmb m ≠ (nvUpperHalf_A5.hi.collarHiHomeo.symm (nvM1OutPt_A5, 0)).1)) ∧
    -- Full literal conclusion of `Step2SingleAnnularHandleSlideUpperHalf5D_A5`:
    (∃ (H' : RegularUpper3Half5D nvW_A5 Euc4 nvM1_A5 (Fin 4))
      (att_a' : AnnularCInfFramedSphere Euc4 ∅)
      (cT' : Fin 4 → ℝ)
      (hcT' : ∀ k ∈ S_blk, 0 < cT' k ∧ 2 * cT' k ≤ 1),
      H'.hi.botEmb = nvUpperHalf_A5.hi.botEmb ∧
      H'.hi_r₀ = nvUpperHalf_A5.hi_r₀ ∧
      (∀ k : Fin 4, k ∉ S_blk → H'.hiBelt3 k = nvUpperHalf_A5.hiBelt3 k) ∧
      (∀ k : Fin 4, k ∉ S_blk →
        H'.hiTube k = nvUpperHalf_A5.hiTube k ∧ H'.hi.H3 k = nvUpperHalf_A5.hi.H3 k ∧
        ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((nvUpperHalf_A5.hi.h3Chart k).symm q).1) ∧
      (∀ (m₁ : nvM1_A5) (s : unitInterval), s₀ ≤ s.1 →
        (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (nvUpperHalf_A5.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ (m₁ : nvM1_A5),
        (∀ k ∈ S_blk, (nvUpperHalf_A5.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ nvUpperHalf_A5.hi.H3 k) →
        (∀ m ∈ nvUBlk_A5, nvUpperHalf_A5.hi.botEmb m ≠ (nvUpperHalf_A5.hi.collarHiHomeo.symm (m₁, 0)).1) →
        (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (nvUpperHalf_A5.hi.collarHiHomeo.symm (m₁, s)).1) ∧
        (∀ k ∈ S_blk, (H'.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H'.hi.H3 k)) ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      (∀ k ∈ S_blk, Set.range (H'.hiTube k) ⊆ nvUBlk_A5) ∧
      (∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube a (θ, w) = att_a'.framing (θ, ⟨cT' a • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' a (Finset.mem_insert_self _ _)).1]
          nlinarith [mem_closedBall_zero_iff.mp w.2, (hcT' a (Finset.mem_insert_self _ _)).1,
            (hcT' a (Finset.mem_insert_self _ _)).2, norm_nonneg w.1])⟩)) ∧
      (∀ k (hk : k ∈ insert b K_other) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem hk)).framing (θ, ⟨cT' k • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' k (Finset.mem_insert_of_mem hk)).1]
          nlinarith [mem_closedBall_zero_iff.mp w.2, (hcT' k (Finset.mem_insert_of_mem hk)).1,
            (hcT' k (Finset.mem_insert_of_mem hk)).2, norm_nonneg w.1])⟩)) ∧
      (∀ i : Fin 2,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (nvTestFamily_A5 i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (nvTestFamily_A5 i).core x = att_a'.core y →
            manifoldTransverseSign4D nvOrient_A5 (annularLocalCoreMap4D (nvTestFamily_A5 i) x)
              (annularLocalCoreMap4D att_a' y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter nvOrient_A5 (nvTestFamily_A5 i) att_a' hfin' =
            annularSphereAlgInter nvOrient_A5 (nvTestFamily_A5 i) (att a (Finset.mem_insert_self _ _)) (nvTestFamily_fin_0_A5 i) +
              (if pos then (1 : ℤ) else -1) *
                annularSphereAlgInter nvOrient_A5 (nvTestFamily_A5 i)
                  (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (nvTestFamily_fin_1_A5 i))) := by
  refine ⟨⟨continuous_nvGuidingArc_A5, nvGuidingArc_props_A5⟩,
    ⟨(nvTest_inter_self_A5 (nvCenter_A5 0)).2.1, (nvTest_inter_self_A5 (nvCenter_A5 1)).2.1⟩,
    by decide,
    ⟨fun k _ => nvM1OutPt_not_H3_A5 k, nvM1OutPt_not_botEmb_UBlk_A5⟩, ?_⟩
  exact exists_single_annular_handle_slide_upperHalf_A5_5d
    nvUpperHalf_A5 nvOrient_A5 (0 : Fin 4) (1 : Fin 4) (by decide) pos
    ({(2 : Fin 4)} : Finset (Fin 4)) (by decide) (by decide)
    isOpen_nvUBlk_A5 isPathConnected_nvUBlk_A5
    (fun _ hk => nvTube_subset_nvUBlk_A5 hk)
    (fun k hk => by
      fin_cases k
      · exact False.elim (hk (by decide))
      · exact False.elim (hk (by decide))
      · exact False.elim (hk (by decide))
      · exact nvUBlk_disjoint_nvTube_3_A5)
    (fun k _ => nvAtt_A5 k)
    (fun _ => (1 / 2 : ℝ))
    (fun _ _ => by norm_num)
    (fun _ _ => by norm_num)
    (fun k _ => nvAtt_inj_A5 k)
    (fun k _ => nvAtt_reg_A5 k)
    (fun k _ θ w => nvTube_eq_att_A5 k θ w)
    nvTestFamily_A5
    nvTestFamily_fin_0_A5 nvTestFamily_tr_0_A5
    nvTestFamily_fin_1_A5 nvTestFamily_tr_1_A5
    (s₀ := (1 / 2 : ℝ)) le_rfl (by norm_num)

/-- Explicit non-vacuity check of the corrected `7/4` radial cutoff in
`dent_beltExpand_exact_geometry_4d_v2` (replacing the refuted `99/64` claim), verifying
nontrivial cap displacement `(0, 0, 13/8, 0) ↦ (0, 0, -3/2, 0)` inside the `7/4` support. -/
theorem step2_dent_beltExpand_7_4_A5_nonvacuous :
    ∃ Φ : SmoothAmbientIsotopy4D beltEucDom,
      (∀ t (x : Euc4), ((7 / 4 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ.toAmbient.homeo t x = x) ∧
      Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![0, 0, (13 / 8 : ℝ), 0]) =
        WithLp.toLp 2 ![0, 0, -(3 / 2 : ℝ), 0] ∧
      Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![0, 0, (13 / 8 : ℝ), 0]) ≠
        WithLp.toLp 2 ![0, 0, (13 / 8 : ℝ), 0] := by
  obtain ⟨Φ, hout, hcap, _, _⟩ := dent_beltExpand_exact_geometry_4d_v2
  have h0 : (0 : Euc 2) ∈ Metric.ball (0 : Euc 2) (3 / 256) := Metric.mem_ball_self (by norm_num)
  have hcap0 := hcap (0 : Euc 2) h0
  have hbr : beltRayRadius (3 / 2) (-1) = 47 / 32 + 3 / 2 := by
    unfold beltRayRadius
    have hsq : ((47 / 32 : ℝ) * -1) ^ 2 + ((3 / 2 : ℝ) ^ 2 - (47 / 32 : ℝ) ^ 2) = (3 / 2 : ℝ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by norm_num)]; ring
  have hray0 : capRayMap (0 : Euc 2) = WithLp.toLp 2 ![0, 0, -(1 : ℝ)] := by
    ext i; fin_cases i
    · simp [capRayMap]
    · simp [capRayMap]
    · simp [capRayMap]; rw [hbr]; norm_num
  have hmove : Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![0, 0, (13 / 8 : ℝ), 0]) =
      WithLp.toLp 2 ![0, 0, -(3 / 2 : ℝ), 0] := by
    have hsrc : (WithLp.toLp 2 ![(0 : Euc 2) 0, (0 : Euc 2) 1, (13 / 8 : ℝ), 0] : Euc4) =
        WithLp.toLp 2 ![0, 0, (13 / 8 : ℝ), 0] := by
      ext i; fin_cases i <;> simp
    rw [← hsrc, hcap0, hray0]
    ext i; fin_cases i <;> simp
  refine ⟨Φ, hout, hmove, ?_⟩
  rw [hmove]
  intro hEq
  have h2 := congrArg (fun z : Euc4 => z 2) hEq
  change -(3 / 2 : ℝ) = 13 / 8 at h2
  norm_num at h2

end NonVacuityWitnessA5

#print axioms step2_single_annular_handle_slide_upperHalf_A5_nonvacuous
#print axioms step2_dent_beltExpand_7_4_A5_nonvacuous

end Poincare4DModern.Outer
