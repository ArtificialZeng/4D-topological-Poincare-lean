import Poincare4DModern.Core.TwoScaleDETInterface4D

/-! Clearing an interior defect in coordinates where the obstacle is conical.
The map fixes everything outside the coordinate ball. In particular a
collar in its complement is fixed pointwise. -/

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter

private def projectToRadius (R : ℝ) (z : Euc4) : Euc4 :=
  max 1 (R / ‖z‖) • z

private theorem projectToRadius_fixed {R : ℝ} {z : Euc4}
    (hz : z ≠ 0) (h : R ≤ ‖z‖) : projectToRadius R z = z := by
  have hp := norm_pos_iff.mpr hz
  have hle : R / ‖z‖ ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using h)
  simp [projectToRadius, max_eq_left hle]

private theorem projectToRadius_norm {R : ℝ} {z : Euc4}
    (hz : z ≠ 0) (h : ‖z‖ ≤ R) : ‖projectToRadius R z‖ = R := by
  have hp := norm_pos_iff.mpr hz
  have hle : 1 ≤ R / ‖z‖ := (le_div_iff₀ hp).mpr (by simpa using h)
  rw [projectToRadius, max_eq_right hle, norm_smul,
    Real.norm_of_nonneg (by linarith : 0 ≤ R / ‖z‖), div_mul_cancel₀ R hp.ne']

/-- Push away from a closed inner chart ball while preserving a wall in a
larger ball. The wall condition applies only to rays from an obstacle
point, and only inside this chart. -/
theorem cdxAstraV3B_clear_chart_ball_of_radial_wall
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M Euc4) (K : Set M)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hDom : Metric.closedBall 0 R ⊆ e.target)
    (hCenter : e.symm 0 ∈ K)
    (hWall : ∀ z : Euc4, z ≠ 0 → ‖z‖ ≤ R → e.symm z ∉ K →
      e.symm ((R / ‖z‖) • z) ∉ K) :
    let U := e.symm '' Metric.closedBall 0 R
    let D := e.symm '' Metric.closedBall 0 r
    ∃ P : M → M,
      ContinuousOn P Kᶜ ∧ MapsTo P Kᶜ Kᶜ ∧
      (∀ x ∉ U, P x = x) ∧ MapsTo P U U ∧
      Disjoint (P '' Kᶜ) D := by
  classical
  dsimp only
  let P : M → M := fun x =>
    if x ∈ e.source then e.symm (projectToRadius R (e x)) else x
  let U := e.symm '' Metric.closedBall 0 R
  have hUclosed : IsClosed U :=
    ((isCompact_closedBall (0 : Euc4) R).image_of_continuousOn
      (e.continuousOn_symm.mono hDom)).isClosed
  have hUsub : U ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hDom hz)
  have h0 : 0 < R := lt_of_le_of_lt hr hrR
  have hPU : ∀ x ∉ U, P x = x := by
    intro x hx
    by_cases hs : x ∈ e.source
    · have hnorm : R < ‖e x‖ := by
        by_contra! hle
        exact hx ⟨e x, mem_closedBall_zero_iff.mpr hle, e.left_inv hs⟩
      have hnz : e x ≠ 0 := norm_pos_iff.mp (lt_trans h0 hnorm)
      simp [P, hs, projectToRadius_fixed hnz hnorm.le, e.left_inv hs]
    · simp [P, hs]
  have hne : ∀ x ∈ Kᶜ, x ∈ e.source → e x ≠ 0 := by
    intro x hx hs he
    exact hx ((e.left_inv hs) ▸ (he ▸ hCenter))
  have htarget : ∀ z ∈ e.target, z ≠ 0 → projectToRadius R z ∈ e.target := by
    intro z hz hn
    by_cases h : ‖z‖ ≤ R
    · exact hDom (mem_closedBall_zero_iff.mpr (projectToRadius_norm hn h).le)
    · simpa [projectToRadius_fixed hn (le_of_not_ge h)] using hz
  refine ⟨P, ?_, ?_, hPU, ?_, ?_⟩
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    by_cases hs : x ∈ e.source
    · have hn := hne x hx hs
      have he : ContinuousAt e x := e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hs)
      have hp : ContinuousAt (projectToRadius R) (e x) := by
        unfold projectToRadius
        exact (continuousAt_const.max (continuousAt_const.div
          continuous_norm.continuousAt (norm_ne_zero_iff.mpr hn))).smul continuousAt_id
      have hc : ContinuousAt ((e.symm : Euc4 → M) ∘ projectToRadius R ∘ e) x :=
        (e.continuousAt_symm (htarget _ (e.map_source hs) hn)).comp (f := projectToRadius R ∘ e) (hp.comp he)
      apply hc.congr_of_eventuallyEq
      filter_upwards [e.open_source.mem_nhds hs] with y hy
      simp [P, hy]
    · apply (continuousAt_id (x := x)).congr_of_eventuallyEq
      filter_upwards [hUclosed.isOpen_compl.mem_nhds (fun h => hs (hUsub h))] with y hy
      exact hPU y hy
  · intro x hx
    by_cases hu : x ∈ U
    · rcases hu with ⟨z, hz, rfl⟩
      have hs := e.map_target (hDom hz)
      have hinv := e.right_inv (hDom hz)
      have hn : z ≠ 0 := hinv ▸ hne _ hx hs
      have hle := mem_closedBall_zero_iff.mp hz
      have hq : 1 ≤ R / ‖z‖ := (le_div_iff₀ (norm_pos_iff.mpr hn)).mpr (by simpa using hle)
      simpa [P, hs, hinv, projectToRadius, max_eq_right hq] using hWall z hn hle hx
    · rwa [hPU x hu]
  · rintro _ ⟨z, hz, rfl⟩
    have hs := e.map_target (hDom hz)
    have hinv := e.right_inv (hDom hz)
    refine ⟨projectToRadius R z, ?_, by simp [P, hs, hinv]⟩
    by_cases hn : z = 0
    · simp [hn, projectToRadius, h0.le]
    · exact mem_closedBall_zero_iff.mpr (projectToRadius_norm hn (mem_closedBall_zero_iff.mp hz)).le
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
    have hzR := Metric.closedBall_subset_closedBall hrR.le hz
    have hu : P x ∈ U := ⟨z, hzR, heq⟩
    have hxU : x ∈ U := by
      by_contra h; exact h (hPU _ h ▸ hu)
    rcases hxU with ⟨y, hy, rfl⟩
    have hs := e.map_target (hDom hy)
    have hinv := e.right_inv (hDom hy)
    have hn : y ≠ 0 := hinv ▸ hne _ hx hs
    have hEq : e.symm z = e.symm (projectToRadius R y) := by simpa [P, hs, hinv] using heq
    have h := calc
      z = e (e.symm z) := (e.right_inv (hDom hzR)).symm
      _ = e (e.symm (projectToRadius R y)) := congrArg e hEq
      _ = projectToRadius R y := e.right_inv (htarget _ (hDom hy) hn)
    exact hrR.not_ge (by simpa [h, projectToRadius_norm hn (mem_closedBall_zero_iff.mp hy)] using
      mem_closedBall_zero_iff.mp hz)

/-- Simultaneously move an incoming map off a finite collection of disjoint
closed inner balls in charts flattening its avoided wall. The whole image
stays in the original control set if the chart balls lie there. Points
outside every chart ball, including the prescribed boundary, are fixed. -/
theorem cdxAstraV3B_clear_finite_flat_wall_balls
    {M X : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    {ι : Type*} [Fintype ι]
    (e : ι → OpenPartialHomeomorph M Euc4)
    (r R : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hrR : ∀ i, r i < R i)
    (K keep shell : Set M) (L : ι → Euc4 →ₗ[ℝ] ℝ)
    (hDom : ∀ i, Metric.closedBall 0 (R i) ⊆ (e i).target)
    (hFlat : ∀ i z, z ∈ Metric.closedBall 0 (R i) →
      ((e i).symm z ∈ K ↔ L i z = 0))
    (hDisj : Pairwise fun i j =>
      Disjoint ((e i).symm '' Metric.closedBall 0 (R i)) ((e j).symm '' Metric.closedBall 0 (R j)))
    (hKeep : ∀ i, Disjoint ((e i).symm '' Metric.closedBall 0 (R i)) keep)
    (hShell : ∀ i, (e i).symm '' Metric.closedBall 0 (R i) ⊆ shell)
    (f : X → M) (A : Set X) (hf : ContinuousOn f A)
    (hAvoid : Disjoint (f '' A) (K ∪ keep)) (hControl : MapsTo f A shell) :
    ∃ g : X → M, ContinuousOn g A ∧ MapsTo g A shell ∧
      Disjoint (g '' A) (K ∪ keep) ∧
      (∀ i, Disjoint (g '' A) ((e i).symm '' Metric.closedBall 0 (r i))) ∧
      (∀ x, (∀ i, f x ∉ (e i).symm '' Metric.closedBall 0 (R i)) → g x = f x) := by
  classical
  let U := fun i => (e i).symm '' Metric.closedBall 0 (R i)
  let D := fun i => (e i).symm '' Metric.closedBall 0 (r i)
  have hDU : ∀ i, D i ⊆ U i := fun i =>
    Set.image_mono (Metric.closedBall_subset_closedBall (hrR i).le)
  have hOps := fun i => cdxAstraV3B_clear_chart_ball_of_radial_wall (e i) K (hr i) (hrR i)
    (hDom i) ((hFlat i 0 (mem_closedBall_self (le_trans (hr i) (hrR i).le))).2 (map_zero _))
    (by
      intro z hn hle haz hbad
      have hp := norm_pos_iff.mpr hn
      have hR := lt_of_le_of_lt (hr i) (hrR i)
      have hpos : 0 < R i / ‖z‖ := div_pos hR hp
      have hpn : ‖(R i / ‖z‖) • z‖ = R i := by
        rw [norm_smul, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ hp.ne']
      have heq := (hFlat i _ (mem_closedBall_zero_iff.mpr hpn.le)).1 hbad
      rw [map_smul, smul_eq_mul] at heq
      exact haz ((hFlat i z (mem_closedBall_zero_iff.mpr hle)).2 ((mul_eq_zero.mp heq).resolve_left hpos.ne')))
  choose P hPc hPK hFix hIn hD using hOps
  have hStep : ∀ s : Finset ι,
      ∃ g : X → M, ContinuousOn g A ∧ MapsTo g A shell ∧ Disjoint (g '' A) (K ∪ keep) ∧
        (∀ i ∈ s, Disjoint (g '' A) (D i)) ∧
        (∀ x, (∀ i ∈ s, f x ∉ U i) → g x = f x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨f, hf, hControl, hAvoid, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g, hgc, hgs, hga, hgd, hgf⟩ := ih
      have hgK : MapsTo g A Kᶜ := fun x hx hk =>
        Set.disjoint_left.mp hga ⟨x, hx, rfl⟩ (Or.inl hk)
      refine ⟨P i ∘ g, (hPc i).comp hgc hgK, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases h : g x ∈ U i
        · exact hShell i (hIn i h)
        · simpa [Function.comp_apply, hFix i _ h] using hgs hx
      · rw [Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ (hK | hk)
        · exact hPK i (hgK hx) hK
        · by_cases h : g x ∈ U i
          · exact Set.disjoint_left.mp (hKeep i) (hIn i h) hk
          · exact Set.disjoint_left.mp hga ⟨x, hx, rfl⟩ (Or.inr (by simpa [Function.comp_apply, hFix i _ h] using hk))
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hD j).mono_left (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hgK hx, rfl⟩)
        · rw [Set.disjoint_left]
          rintro _ ⟨x, hx, rfl⟩ hy
          by_cases h : g x ∈ U i
          · exact Set.disjoint_left.mp (hDisj (show i ≠ j from fun hij => hi (hij.symm ▸ hj))) (hIn i h) (hDU j hy)
          · exact Set.disjoint_left.mp (hgd j hj) ⟨x, hx, rfl⟩ (by simpa [Function.comp_apply, hFix i _ h] using hy)
      · intro x hx
        have hx' := hgf x (fun j hj => hx j (Finset.mem_insert_of_mem hj))
        simp [Function.comp_apply, hx', hFix i _ (hx i (Finset.mem_insert_self _ _))]
  simpa [U, D] using hStep Finset.univ

#print axioms cdxAstraV3B_clear_chart_ball_of_radial_wall

#print axioms cdxAstraV3B_clear_finite_flat_wall_balls

end Poincare4DModern.Core
