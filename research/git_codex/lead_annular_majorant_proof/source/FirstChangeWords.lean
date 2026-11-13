import FinitePiecePreservation
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Filter Topology
open Poincare4D.IdealDesign DS045CantorGapIntervals

theorem constant_or_change (b : Bool) (w : List Bool) :
    w = List.replicate w.length b ∨ ∃ n : ℕ, List.IsPrefix (List.replicate n b ++ [!b]) w := by
  induction w with
  | nil => exact Or.inl rfl
  | cons c w ih =>
    by_cases h : c = b
    · subst c
      rcases ih with he | ⟨n,v,hv⟩
      · exact Or.inl (by simpa only [List.length_cons,List.replicate_succ] using congrArg (List.cons b) he)
      · exact Or.inr ⟨n+1,v,by simpa [List.replicate_succ,List.cons_append] using congrArg (List.cons b) hv⟩
    · have hc : c = !b := by cases b <;> cases c <;> simp_all
      exact Or.inr ⟨0,w,by simp [hc]⟩

theorem constant_or_flip (w : List Bool) :
    w = List.replicate w.length false ∨ w = List.replicate w.length true ∨
      ∃ b n, List.IsPrefix (flipWord b n) w := by
  cases w with
  | nil => exact Or.inl rfl
  | cons b w =>
    rcases constant_or_change b w with he | ⟨n,v,hv⟩
    · cases b
      · exact Or.inl (by simpa only [List.length_cons,List.replicate_succ] using congrArg (List.cons false) he)
      · exact Or.inr (Or.inl (by simpa only [List.length_cons,List.replicate_succ] using congrArg (List.cons true) he))
    · exact Or.inr (Or.inr ⟨b,n,v,by simpa [flipWord,List.replicate_succ,List.cons_append] using congrArg (List.cons b) hv⟩)

theorem interior_height_depth (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ m : ℕ, ∀ e : List Bool, e.length = m → t ∈ cellN e → ∃ b n, List.IsPrefix (flipWord b n) e := by
  have hl : Tendsto (fun m : ℕ => (11/10 : ℝ)*(1/3)^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/3) (by norm_num : (1/3 : ℝ) < 1)).const_mul (11/10 : ℝ)
  have hp : 0 < min t (1-t) := lt_min ht.1 (by linarith [ht.2])
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hp))
  refine ⟨m,fun e he htE => ?_⟩
  have hh := hm m le_rfl
  rcases constant_or_flip e with h | h | h
  · rw [h] at htE
    have hbound : t ≤ (11/10 : ℝ)*(1/3)^m := by
      have hh' := htE.2
      convert hh' using 1 <;> simp [wordMap_replicate,cellPad,he] <;> ring
    exact False.elim (not_lt_of_ge hbound (hh.trans_le (min_le_left _ _)))
  · rw [h] at htE
    have hbound : 1-(11/10 : ℝ)*(1/3)^m ≤ t := by
      have hh' := htE.1
      convert hh' using 1 <;> simp [cellN,wordMap_replicate,cellPad,he] <;> ring
    have := hh.trans_le (min_le_right _ _)
    exact False.elim (by linarith)
  · exact h
end Poincare4D.AnnularLayers
