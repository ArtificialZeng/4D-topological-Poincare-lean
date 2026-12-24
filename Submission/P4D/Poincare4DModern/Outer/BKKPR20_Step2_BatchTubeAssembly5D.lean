import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ParallelBlockPasting5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_AnnularSlidesCore

set_option maxSynthPendingDepth 3

noncomputable section


/-! A batch-level interface for carrying transverse annular column data through
the existing topological locally finite disjoint-block paste. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

variable {W_hi M_mid M₁ ι κ β : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- Annular realization of one column of a transverse intersection matrix,
on the specified tube, including its precise positive normal scaling. -/
structure Step2AnnularColumnData
    (orient : SmoothOrientation4D M_mid)
    (belt : ι → AnnularCInfFramedSphere M_mid ∅)
    (tube : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (column : ι → ℤ) where
  att : AnnularCInfFramedSphere M_mid ∅
  scale : ℝ
  scale_pos : 0 < scale
  scale_le : scale ≤ 1 / 2
  framing_inj : Function.Injective att.framing
  regular : att.IsRegular
  tube_eq : ∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
    tube (θ, w) = att.framing (θ, ⟨scale • w.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos scale_pos]
      have hw : ‖w.1‖ ≤ 2 := mem_closedBall_zero_iff.mp w.2
      nlinarith only [hw, scale_pos, scale_le]⟩)
  finite : ∀ i, {p : SphereS2 × SphereS2 | (belt i).core p.1 = att.core p.2}.Finite
  transverse : ∀ i (p : SphereS2 × SphereS2), (belt i).core p.1 = att.core p.2 →
    manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt i) p.1)
      (annularLocalCoreMap4D att p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0
  algebraic : ∀ i, annularSphereAlgInter orient (belt i) att (finite i) = column i

set_option maxHeartbeats 1200000 in
/-- Pasting the topological local block modifications also pastes their annular
geometric columns, without requiring a second ambient cobordism or changing the
normal scaling. Inactive columns are read from the original tube. The collar
above the common cutoff is fixed, which is important for the bottom marking
when applying the theorem to the upside-down lower half. -/
theorem exists_annular_column_batch_paste_5d
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (hS_disj : Pairwise (Disjoint on S))
    (H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ)
    (K_mid U_mid : β → Set M_mid)
    (hKmid_cl : ∀ b, IsClosed (K_mid b)) (hUmid_op : ∀ b, IsOpen (U_mid b))
    (hUmid_sub : ∀ b, U_mid b ⊆ K_mid b)
    (hKmid_lf : LocallyFinite K_mid) (hKmid_disj : Pairwise (Disjoint on K_mid))
    (K_top V_top : β → Set M₁)
    (hKtop_cl : ∀ b, IsClosed (K_top b)) (hVtop_op : ∀ b, IsOpen (V_top b))
    (hVtop_sub : ∀ b, V_top b ⊆ K_top b)
    (hKtop_lf : LocallyFinite K_top) (hKtop_disj : Pairwise (Disjoint on K_top))
    (hW_lf : LocallyFinite (blockZoneCl H S K_top))
    (hbot : ∀ b, (H_blk b).hi.botEmb = H.hi.botEmb)
    (hr0 : ∀ b, (H_blk b).hi_r₀ = H.hi_r₀)
    (hinact : ∀ b k, k ∉ S b →
      (H_blk b).hiTube k = H.hiTube k ∧ (H_blk b).hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, (((H_blk b).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    (hBelt_inact : ∀ b k, k ∉ S b → (H_blk b).hiBelt3 k = H.hiBelt3 k)
    (hT_in : ∀ b, ∀ k ∈ S b,
      Set.range (H.hiTube k) ⊆ U_mid b ∧ Set.range ((H_blk b).hiTube k) ⊆ U_mid b)
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (hH3_top : ∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
      (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b)
    (hflow_mid_top : ∀ b (x : M_mid)
      (hx : x ∈ (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ),
      x ∈ U_mid b ↔ (H.hiFlow ⟨x, hx⟩).1 ∈ V_top b)

    (orient : SmoothOrientation4D M_mid)
    (belt : ι → AnnularCInfFramedSphere M_mid ∅)
    (target : ι → κ → ℤ)
    (hLocal : ∀ b k, k ∈ S b →
      Nonempty (Step2AnnularColumnData orient belt ((H_blk b).hiTube k) (fun i => target i k)))
    (hOriginal : ∀ k, (∀ b, k ∉ S b) →
      Nonempty (Step2AnnularColumnData orient belt (H.hiTube k) (fun i => target i k)))
    (cutoff : ℝ)
    (hhigh : ∀ b m₁ (s : unitInterval), cutoff ≤ s.1 →
      ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) :
    ∃ H' : RegularUpper3Half5D W_hi M_mid M₁ κ,
      H'.hi.botEmb = H.hi.botEmb ∧ H'.hi_r₀ = H.hi_r₀ ∧
      (∀ m₁ (s : unitInterval), cutoff ≤ s.1 →
        (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k, Nonempty (Step2AnnularColumnData orient belt (H'.hiTube k) (fun i => target i k))) := by
  classical
  let H' := pasteDisjointBlocksUpperHalf_5d H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
          hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
          hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top
  refine ⟨H', rfl, rfl, ?_, ?_⟩
  · intro m₁ s hs
    exact pasteDisjointBlocksUpperHalf_5d_collarHi_high H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
          hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
          hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top
          (fun b m => hhigh b m s hs) m₁
  · intro k
    by_cases hk : ∃ b, k ∈ S b
    · obtain ⟨b, hb⟩ := hk
      have heq : H'.hiTube k = (H_blk b).hiTube k :=
        pasteDisjointBlocksUpperHalf_5d_hiTube_mem H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
          hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
          hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top b hb
      rw [heq]
      exact hLocal b k hb
    · have hn : ∀ b, k ∉ S b := fun b hb => hk ⟨b, hb⟩
      have heq : H'.hiTube k = H.hiTube k :=
        pasteDisjointBlocksUpperHalf_5d_hiTube_not_mem H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
          hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
          hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top hn
      rw [heq]
      exact hOriginal k hn

#print axioms exists_annular_column_batch_paste_5d

end Poincare4DModern.Outer
