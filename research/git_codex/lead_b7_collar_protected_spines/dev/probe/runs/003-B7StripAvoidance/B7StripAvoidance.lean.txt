import B7ProtectedCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology Filter
namespace Poincare4D.B7A

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage)
open SmoothStageLead SmoothStageLead.SeamCompression

variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

private theorem continuousOn_protected_gamma (C : SeamCollar B s) :
    ContinuousOn C.Γ (seamModel s.delta C.ε) := by
  intro q hq
  have hcenter : q ∈ phaseWindow q.1.re := by
    change |q.1.re - q.1.re| < 1 / 4
    norm_num
  have ho : IsOpen (phaseWindow q.1.re) :=
    isOpen_lt ((Complex.continuous_re.comp continuous_fst).sub continuous_const).abs continuous_const
  have hc : ContinuousOn C.Γ (seamModel s.delta C.ε ∩ phaseWindow q.1.re) :=
    continuousOn_iff_continuous_domRestrict.mpr (C.emb q.1.re).continuous
  exact (hc q ⟨hq, hcenter⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hcenter)))

private theorem gamma_fract_phase (C : SeamCollar B s) {q : ℂ × ℂ}
    (hq : q ∈ seamModel s.delta C.ε) :
    C.Γ (⟨Int.fract q.1.re, q.1.im⟩, q.2) = C.Γ q := by
  let f : ℝ → Stage T m := fun u => C.Γ (⟨u, q.1.im⟩, q.2)
  have hf : Function.Periodic f 1 := by
    intro u
    have he : (⟨u, q.1.im⟩ : ℂ) + 1 = ⟨u + 1, q.1.im⟩ := Complex.ext (by simp) (by simp)
    have hu : (⟨u, q.1.im⟩, q.2) ∈ seamModel s.delta C.ε := hq
    simpa only [f, he] using C.periodic _ hu
  simpa only [f, Int.fract, Int.cast_neg, mul_one, sub_eq_add_neg, Complex.eta] using
    hf.int_mul (-⌊q.1.re⌋) q.1.re

/-- A closed set missing the entire closed seam misses one whole positive strip,
uniformly over the original phase lifts and the closed normal disk. -/
theorem exists_strip_disjoint_of_disjoint_closedSeam (C : SeamCollar B s)
    {F : Set (Stage T m)} (hF : IsClosed F) (hdis : Disjoint F (closedSeam T m s)) :
    ∃ h : ℝ, 0 < h ∧ h < C.ε ∧ Disjoint (C.Γ '' strip s.delta h) F := by
  let K : Set (ℝ × ℂ) := Icc 0 1 ×ˢ closedBall (0 : ℂ) s.delta
  let _ : CompactSpace K :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod (isCompact_closedBall _ _))
  let cut : ℝ → ℝ := fun t => min (max t 0) (C.ε / 2)
  let g : ℝ × K → ℂ × ℂ := fun p =>
    ((p.2.val.1 : ℂ) + (cut p.1 : ℂ) * Complex.I, p.2.val.2)
  have hhalf : 0 < C.ε / 2 := div_pos C.ε_pos (by norm_num)
  have hcut_nonneg (t : ℝ) : 0 ≤ cut t :=
    le_min (le_max_right _ _) hhalf.le
  have hg : Continuous g := by
    unfold g cut
    fun_prop
  have hgm (p : ℝ × K) : g p ∈ seamModel s.delta C.ε := by
    have hn : ‖p.2.val.2‖ ≤ s.delta := mem_closedBall_zero_iff.mp p.2.property.2
    have him : (g p).1.im = cut p.1 := by simp [g]
    refine ⟨?_, hn.trans_lt (lt_add_of_pos_right _ C.ε_pos), Or.inr hn⟩
    rw [him, abs_of_nonneg (hcut_nonneg p.1)]
    exact (min_le_right _ _).trans_lt (by linarith [C.ε_pos])
  have hc : Continuous (C.Γ ∘ g) := (continuousOn_protected_gamma C).comp_continuous hg hgm
  let O : Set (ℝ × K) := (C.Γ ∘ g) ⁻¹' Fᶜ
  have hO : IsOpen O := hF.isOpen_compl.preimage hc
  have hsub : ({0} : Set ℝ) ×ˢ (univ : Set K) ⊆ O := by
    rintro ⟨t, z⟩ ⟨ht, _⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    have hz : ‖(g (0, z)).2‖ ≤ s.delta := mem_closedBall_zero_iff.mp z.property.2
    have ht0 : (g (0, z)).1.im = 0 := by
      simp [g, cut, min_eq_left hhalf.le]
    obtain ⟨a, _, _, ha⟩ := C.seam (g (0, z)) (hgm _) ht0 hz
    change C.Γ (g (0, z)) ∉ F
    intro hmem
    exact Set.disjoint_left.mp hdis hmem ⟨a, ha.symm⟩
  obtain ⟨U, V, hU, _, h0U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hO hsub
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0U (mem_singleton 0)))
  let h := min (C.ε / 2) (r / 2)
  have hh : 0 < h := lt_min hhalf (by positivity)
  have hhε : h < C.ε := (min_le_left _ _).trans_lt (by linarith [C.ε_pos])
  refine ⟨h, hh, hhε, ?_⟩
  rw [Set.disjoint_left]
  rintro y ⟨q, hq, rfl⟩ hFq
  let k : K := ⟨(Int.fract q.1.re, q.2),
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.mpr hq.2.2⟩⟩
  have hu : q.1.im ∈ U := by
    apply hball
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hq.1]
    exact hq.2.1.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have havoids : (q.1.im, k) ∈ O := hUV ⟨hu, hKV (mem_univ k)⟩
  have hcut : cut q.1.im = q.1.im := by
    unfold cut
    rw [max_eq_left hq.1, min_eq_left (hq.2.1.trans (min_le_left _ _))]
  have hgq : g (q.1.im, k) = (⟨Int.fract q.1.re, q.1.im⟩, q.2) := by
    apply Prod.ext
    · apply Complex.ext <;> simp [g, k, hcut]
    · rfl
  change C.Γ (g (q.1.im, k)) ∉ F at havoids
  rw [hgq, gamma_fract_phase C (protectedStrip_subset_model C hhε hq)] at havoids
  exact havoids hFq

/-- One closed strip excludes every outgoing cylinder of the child block. -/
theorem exists_strip_disjoint_seamChildCylinders (C : SeamCollar B s) :
    ∃ h : ℝ, 0 < h ∧ h < C.ε ∧ Disjoint (C.Γ '' strip s.delta h) (seamChildCylinders s) :=
  exists_strip_disjoint_of_disjoint_closedSeam C (isCompact_seamChildCylinders s).isClosed
    (disjoint_seamChildCylinders_closedSeam s)

end Poincare4D.B7A
