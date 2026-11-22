import H2KMarkPlanarRegular

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff

namespace Poincare4D.H2K
open H2F H2L

private theorem cutInward_contDiff (s : Bool) : ContDiff ℝ ∞ (markCutInward s) := by
  cases s
  · exact contDiff_fst.neg
  · exact contDiff_fst

private theorem cutInward_abs (s : Bool) (p : MarkPlane) (hp : 0 ≤ markCutInward s p) :
    |p.1| = markCutInward s p := by
  cases s
  · exact abs_of_nonpos (neg_nonneg.1 hp)
  · exact abs_of_nonneg hp

theorem markSlit_regular {r : ℝ} (hr : 0 < r) (s : Bool) {p : MarkPlane}
    (hp : p ∈ markSlit hr s) : Nonempty (MarkPlanarFace (markSlit hr s) p) := by
  by_cases htip : p.1 = 0
  · let f := fun q : MarkPlane => markCutInward s q - H2L.slitProfile r (-q.2)
    have hf : ContDiff ℝ ∞ f :=
      (cutInward_contDiff s).sub ((slitProfile_smooth r).comp contDiff_snd.neg)
    refine ⟨⟨f,Filter.Eventually.of_forall fun _ => hf.contDiffAt,?_,?_⟩⟩
    · have hd := hf.differentiable (by simp) p
      refine mark_rank_on_line (v := (if s then 1 else -1,0)) hd (fun t => ?_)
      cases s <;> simp [f,markCutInward,Prod.smul_mk,smul_eq_mul] <;> ring
    · have hw : |p.1| < slitWidth r/2 := by rw [htip,abs_zero]; positivity [slitWidth_pos hr]
      filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds hw] with q hq
      have he := smoothSlit_tip_read hr (p := (q.2,q.1)) hq.le
      change (-smoothFall hr q.1 ≤ q.2 ↔ H2L.slitProfile r (-q.2) ≤ |q.1|) at he
      change (0 ≤ q.2+smoothFall hr q.1 ∧ 0 ≤ markCutInward s q) ↔ 0 ≤ f q
      constructor
      · rintro ⟨ha,hb⟩
        have hc := he.1 (by linarith)
        rw [cutInward_abs s q hb] at hc
        exact sub_nonneg.2 hc
      · intro h
        have hn : 0 ≤ markCutInward s q :=
          (slitProfile_nonneg hr _).trans (sub_nonneg.1 h)
        have hn' := he.2 (by rw [cutInward_abs s q hn]; exact sub_nonneg.1 h)
        exact ⟨by linarith,hn⟩
  · let f := fun q : MarkPlane => q.2 + smoothFall hr q.1
    have hf : ∀ q : MarkPlane, q.1 ≠ 0 → ContDiffAt ℝ ∞ f q := by
      intro q hq
      exact contDiffAt_snd.add ((smoothFall_smooth_off_tip hr hq).comp q contDiffAt_fst)
    have hs : 0 < markCutInward s p := by
      refine lt_of_le_of_ne hp.2 (Ne.symm ?_)
      cases s <;> simpa [markCutInward] using htip
    refine ⟨⟨f,?_,?_,?_⟩⟩
    · filter_upwards [continuous_fst.continuousAt.eventually_ne htip] with q hq
      exact hf q hq
    · refine mark_rank_on_line (v := (0,1)) ((hf p htip).differentiableAt (by simp)) (fun t => ?_)
      simp [f,Prod.smul_mk,smul_eq_mul]
      ring
    · filter_upwards [(isOpen_lt continuous_const (cutInward_contDiff s).continuous).mem_nhds hs]
        with q hq
      exact and_iff_left hq.le

end Poincare4D.H2K
