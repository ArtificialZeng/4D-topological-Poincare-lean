import B7AReduce
import SSRimCharts

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
namespace Poincare4D.B7A

open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)
open PlacementContractR3 (blockIn)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (adjacent_block_equal_iff)
open SSRimCharts

variable {T : LevelTree} {B : StageBase T 1} {s : SeamIndex T 1}

/-- The root port of the child at the given stage-one seam. -/
def seamRootPort (s : SeamIndex T 1) : PortIndex T 0 :=
  Row4Design.rootPortOf T s.d s.w

private theorem branchSet_eq_child_range (s : SeamIndex T 1) :
    Row4Design.branchSet T 0 (seamRootPort s) =
      range (blockIn T 1 (s.d + 1) s.hd s.w) := by
  obtain ⟨d, hd, w⟩ := s
  have hd0 : d = 0 := Nat.lt_one_iff.mp hd
  subst d
  ext x
  unfold Row4Design.branchSet
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hj0 : j = 0 := by
      apply Fin.ext
      change j.val = 0
      have := j.isLt
      omega
    subst j
    obtain ⟨v, hv⟩ := mem_iUnion.mp hj
    obtain ⟨hport, hmem⟩ := mem_iUnion.mp hv
    change T.children 0 v = T.children 0 w at hport
    obtain rfl := (T.children 0).injective hport
    exact hmem
  · intro hx
    exact mem_iUnion.mpr ⟨(0 : Fin 1), mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨rfl, hx⟩⟩⟩

/-- The actual collar reads the closed stage-one branch as the nonnegative-depth closed disk. -/
theorem rim_mem_branchSet_iff (C : SeamCollar B s) (q : Ambient)
    (hq : q ∈ seamModel s.delta C.ε) :
    C.Γ q ∈ Row4Design.branchSet T 0 (seamRootPort s) ↔
      0 ≤ q.1.im ∧ ‖q.2‖ ≤ s.delta := by
  rw [branchSet_eq_child_range s]
  constructor
  · intro hx
    by_cases hpos : 0 < q.1.im
    · exact ⟨hpos.le, hq.2.2.resolve_left (not_le_of_gt hpos)⟩
    · obtain ⟨p, hp⟩ := C.parent q hq (le_of_not_gt hpos)
      obtain ⟨b, hb⟩ := hx
      have he : nodeBlock T s.d s.parent p = nodeBlock T (s.d + 1) s.w b :=
        congrArg Subtype.val (hp.trans hb.symm)
      obtain ⟨u, _, hu⟩ := (adjacent_block_equal_iff T s.d s.w p b).mp he
      have hclosed : C.Γ q ∈ closedSeam T 1 s := by
        refine ⟨u, ?_⟩
        change blockIn T 1 (s.d + 1) s.hd s.w
          (FiniteCorrectedOuterMark.correctedMark (T.sign (s.d + 1) s.w) u) = C.Γ q
        rw [← hu]
        exact hb
      have hcore := C.off_seams q hq (mem_iUnion.mpr ⟨s, hclosed⟩)
      exact ⟨hcore.1.ge, hcore.2⟩
  · rintro ⟨hdepth, hnormal⟩
    rcases lt_or_eq_of_le hdepth with hpos | hzero
    · obtain ⟨o, _, ho⟩ := C.child q hq hpos
      exact ⟨_, ho.symm⟩
    · obtain ⟨u, _, _, hu⟩ := C.seam q hq hzero.symm hnormal
      exact ⟨FiniteCorrectedOuterMark.correctedMark (T.sign (s.d + 1) s.w) u, hu.symm⟩

/-- The same characterization for the literal range of the B7a inclusion. -/
theorem rim_mem_into_range_iff (C : SeamCollar B s) (q : Ambient)
    (hq : q ∈ seamModel s.delta C.ε) :
    C.Γ q ∈ range (B7A.into T (seamRootPort s) 0) ↔
      0 ≤ q.1.im ∧ ‖q.2‖ ≤ s.delta := by
  rw [B7A.into_range]
  exact rim_mem_branchSet_iff C q hq

/-- The rounded chart reads the two coordinate bounds on the actual branch. -/
theorem rimChart_branch_bounds (C : SeamCollar B s) (τ θ : ℝ) (q : Ambient)
    (hq : q ∈ rimSrc C τ θ)
    (hb : C.Γ q ∈ Row4Design.branchSet T 0 (seamRootPort s)) :
    0 ≤ (rimChart C τ θ (C.Γ q)).val 0 ∧
      (rimChart C τ θ (C.Γ q)).val 2 ≤ 0 := by
  have hmodel := (rimSrc_model C τ θ hq).1
  obtain ⟨hdepth, hnormal⟩ := (rim_mem_branchSet_iff C q hmodel).mp hb
  let u := forwardNormal s.delta q
  have hs : u ∈ SSLeafPow.sector := forwardNormal_mem_sector C hmodel
  have him : (SSLeafPow.pow23 u).im ≤ 0 := by
    by_cases hu : u = 0
    · norm_num [hu, SSLeafPow.pow23]
    · have hstrict : ‖q.2‖ - s.delta - q.1.im < 0 := by
        by_contra! hn
        have hr : ‖q.2‖ - s.delta = 0 := by linarith
        have hi : q.1.im = 0 := by linarith
        apply hu
        simp [u, forwardNormal, rotateNormal, hr, hi]
      have huim : u.im < 0 := by
        change (forwardNormal s.delta q).im < 0
        rw [forwardNormal, rotateNormal_im]
        simpa using mul_neg_of_neg_of_pos hstrict (by positivity : 0 < Real.sqrt 2 / 2)
      have harg : (SSLeafPow.pow23 u).arg < 0 := by
        rw [SSLeafPow.arg_pow23 hs]
        exact mul_neg_of_neg_of_pos (Complex.arg_neg_iff.mpr huim) (by norm_num)
      exact (Complex.arg_neg_iff.mp harg).le
  rw [rimChart_apply_val C τ θ hq]
  change 0 ≤ (SSLeafPow.pow23 u).re ∧ (SSLeafPow.pow23 u).im ≤ 0
  exact ⟨SSLeafPow.pow23_mem hs, him⟩

/-- The real rim point belongs to the original rim chart and attains both bounds. -/
theorem rimChart_real_rim (C : SeamCollar B s) :
    let q₀ : Ambient := (0, (s.delta : ℂ))
    q₀ ∈ rimSrc C 0 0 ∧
      C.Γ q₀ ∈ Row4Design.branchSet T 0 (seamRootPort s) ∧
      (rimChart C 0 0 (C.Γ q₀)).val 0 = 0 ∧
      (rimChart C 0 0 (C.Γ q₀)).val 2 = 0 := by
  let q₀ : Ambient := (0, (s.delta : ℂ))
  change q₀ ∈ rimSrc C 0 0 ∧
    C.Γ q₀ ∈ Row4Design.branchSet T 0 (seamRootPort s) ∧
    (rimChart C 0 0 (C.Γ q₀)).val 0 = 0 ∧
    (rimChart C 0 0 (C.Γ q₀)).val 2 = 0
  have hδ : 0 < s.delta := lt_trans C.ε_pos C.ε_lt
  have hn : ‖q₀.2‖ = s.delta := by simp [q₀, abs_of_pos hδ]
  have hi : q₀.1.im = 0 := Complex.zero_im
  have hm : q₀ ∈ seamModel s.delta C.ε := by
    exact ⟨by simpa only [hi, abs_zero] using C.ε_pos,
      by rw [hn]; linarith [C.ε_pos], Or.inr hn.le⟩
  have hsrc : q₀ ∈ rimSrc C 0 0 := by
    simpa [q₀, Complex.arg_ofReal_of_nonneg hδ.le] using rimSrc_covers_rim C hm hn
  refine ⟨hsrc, (rim_mem_branchSet_iff C q₀ hm).mpr ⟨hi.ge, hn.le⟩, ?_⟩
  have hz : forwardNormal s.delta q₀ = 0 := by
    simp [forwardNormal, rotateNormal, hn, hi]
  rw [rimChart_apply_val C 0 0 hsrc, hz]
  change (SSLeafPow.pow23 0).re = 0 ∧ (SSLeafPow.pow23 0).im = 0
  norm_num [SSLeafPow.pow23]

end Poincare4D.B7A
