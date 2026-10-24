import ChildPieceCoverTarget

/-! # CL-RESUME-CHILD-COMPACT-PIECE-COVER: the proof

1. **Local piece (`local_piece`).**
   - At an interior `x`, my `exists_blockSrc` picks a child block chart `i` with `(x, 0) ∈ blockSrc i`. Kink double
     points and port transition circles are included.
   - `φ = lChartDiffeo (ieFamily T v) (childChartIndex T w i)` is the ACTUAL chart. Its source is `blockSrc i`, and it is
     smooth ONLY there.
   - The preimage `U = {y | (y, 0) ∈ blockSrc i}` is open. Take `ε` with `ball x ε ⊆ U` and `δ = ε/3`.
   - A plane `ContDiffBump` `ψ` at `x` with radii `δ < 2δ` gives `λ y = x + ψ(y) • (y - x)`. It is `C^∞`, it is the
     identity on `closedBall x δ`, and its range lies in `ball x (2δ) ⊆ U`.
   - So `e y = φ (λ y, 0)` is GLOBALLY `ContMDiff`, because every value lies in the open source of `φ`.
   - On `closedBall x δ`, `e y = φ (y, 0)`, which is the LITERAL `truncC3Map T w (Sum.inl y)` by `childChart_val`,
     `truncC3Map_inl` and `core_blockChart`. The ball lies in the open disk by `norm_lt_of_blockSrc`.
2. **Finite cover (`compact_cover`).**
   - It consumes `local_piece` at every point of `K`; the data is chosen non-dependently, using the piece at `0` off the
     disk.
   - `IsCompact.elim_nhds_subcover` gives a finite set `t` of centres whose balls `ball x δ_x` cover `K`.
   - The pieces are enumerated by `Fintype.equivFin t`, with `L i = closedBall x_i δ_{x_i}`, which is compact. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualChildCompactPieceCover
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkPorts (Label outerRadius)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)
open ThreeStageSmoothAtlas (blockSrc lChartDiffeo lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fVal)
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open ActualChildCoreNativeGerms (childChartIndex)

/-- **The actual local piece** at every interior point. -/
theorem local_piece (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ x : ℂ, ‖x‖ < outerRadius (T.kinkCount 2 w) →
      ∃ δ : ℝ, 0 < δ ∧ closedBall x δ ⊆ ball 0 (outerRadius (T.kinkCount 2 w)) ∧
        ∃ (i : Option (Label (T.kinkCount 2 w))) (e : ℂ → ieSet T (T.children 1 w).1),
          ContMDiff IPlane JFour ∞ e ∧
          (∀ y ∈ closedBall x δ, ((y, 0) : Ambient) ∈ blockSrc i ∧
            e y = (lChartDiffeo (ieFamily T (T.children 1 w).1) (childChartIndex T w i)).toPartialEquiv (y, 0)) ∧
          ∀ y ∈ closedBall x δ, ∀ hy : y ∈ FiniteKinkCore.SourceDisk (T.kinkCount 2 w),
            e y = truncC3Map T w (Sum.inl ⟨y, hy⟩) := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro x hx
  obtain ⟨i, hi⟩ := ActualChildCoreNativeGerms.exists_blockSrc hx
  let φ := lChartDiffeo (ieFamily T (T.children 1 w).1) (childChartIndex T w i)
  have hsrc : φ.toPartialEquiv.source = blockSrc i :=
    ThreeStageSmoothAtlas.lChartDiffeo_source (ieFamily T (T.children 1 w).1) (childChartIndex T w i)
  have hι : ContDiff ℝ ∞ (fun y : ℂ => ((y, 0) : Ambient)) := contDiff_id.prodMk contDiff_const
  have hopen : IsOpen (blockSrc i) := by
    rw [← hsrc]
    exact φ.open_source
  have hU : IsOpen ((fun y : ℂ => ((y, 0) : Ambient)) ⁻¹' blockSrc i) := hopen.preimage hι.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hi
  have hδ : 0 < ε / 3 := by positivity
  -- the plane clamp
  let ψ : ContDiffBump x := ⟨ε / 3, 2 * (ε / 3), hδ, by linarith⟩
  let lam : ℂ → ℂ := fun y => x + ψ y • (y - x)
  have hlam_eq : ∀ y ∈ closedBall x (ε / 3), lam y = y := by
    intro y hy
    have h1 : ψ y = 1 := ψ.one_of_mem_closedBall hy
    change x + ψ y • (y - x) = y
    rw [h1, one_smul]
    abel
  have hlam_mem : ∀ y, lam y ∈ ball x (2 * (ε / 3)) := by
    intro y
    rw [mem_ball, dist_eq_norm]
    change ‖x + ψ y • (y - x) - x‖ < 2 * (ε / 3)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ψ.nonneg]
    by_cases hd : 2 * (ε / 3) ≤ dist y x
    · rw [ψ.zero_of_le_dist hd, zero_mul]
      linarith
    · have hlt : ‖y - x‖ < 2 * (ε / 3) := by
        rw [← dist_eq_norm]
        exact not_le.mp hd
      calc ψ y * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ψ.le_one (norm_nonneg _)
        _ < 2 * (ε / 3) := by linarith
  have hsub2 : ball x (2 * (ε / 3)) ⊆ (fun y : ℂ => ((y, 0) : Ambient)) ⁻¹' blockSrc i :=
    (ball_subset_ball (by linarith)).trans hball
  have hclosed : closedBall x (ε / 3) ⊆ (fun y : ℂ => ((y, 0) : Ambient)) ⁻¹' blockSrc i :=
    (closedBall_subset_ball (by linarith)).trans hsub2
  have hlam_smooth : ContDiff ℝ ∞ lam :=
    contDiff_const.add (ψ.contDiff.smul (contDiff_id.sub contDiff_const))
  refine ⟨ε / 3, hδ, fun y hy => ?_, i, φ.toPartialEquiv ∘ (fun y => ((lam y, 0) : Ambient)), ?_, ?_, ?_⟩
  · exact mem_ball_zero_iff.mpr (ActualChildCoreNativeGerms.norm_lt_of_blockSrc (hclosed hy))
  · -- GLOBAL smoothness: every value lies in the open source of the actual chart
    intro y
    have hp : ((lam y, 0) : Ambient) ∈ φ.toPartialEquiv.source := by
      rw [hsrc]
      exact hsub2 (hlam_mem y)
    have hφ : ContMDiffAt ICoord JFour ∞ φ.toPartialEquiv ((lam y, 0) : Ambient) :=
      φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hp)
    have hg : ContDiff ℝ ∞ (fun y => ((lam y, 0) : Ambient)) := hlam_smooth.prodMk contDiff_const
    exact hφ.comp y hg.contMDiff.contMDiffAt
  · -- the actual chart on the closed ball
    intro y hy
    refine ⟨hclosed hy, ?_⟩
    change φ.toPartialEquiv ((lam y, 0) : Ambient) = φ.toPartialEquiv (y, 0)
    rw [hlam_eq y hy]
  · -- the LITERAL original core on the closed ball
    intro y hy hyR
    have hyS : ((y, 0) : Ambient) ∈ blockSrc i := hclosed hy
    apply Subtype.ext
    apply Subtype.ext
    change fVal T (T.children 1 w).1 (φ.toPartialEquiv ((lam y, 0) : Ambient)) =
      fVal T (T.children 1 w).1 (truncC3Map T w (Sum.inl _))
    rw [hlam_eq y hy, ActualChildCoreNativeGerms.childChart_val T w i (y, 0) hyS,
      ActualTruncatedThirdCoreIncidence.truncC3Map_inl]
    exact congrArg (blockIn T 2 w) (ActualChildCoreNativeGerms.core_blockChart (T.sign 2 w) i y hyS hyR)

/-- **The finite cover** of an arbitrary compact interior set, CONSUMING the actual local pieces. -/
theorem compact_cover (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ K : Set ℂ, IsCompact K → K ⊆ ball 0 (outerRadius (T.kinkCount 2 w)) →
      ∃ n : ℕ, ∃ e : Fin n → ℂ → ieSet T (T.children 1 w).1, ∃ L : Fin n → Set ℂ,
        (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
        (∀ x ∈ K, ∀ hx : x ∈ FiniteKinkCore.SourceDisk (T.kinkCount 2 w),
          ∃ i, ∃ z ∈ L i, e i z = truncC3Map T w (Sum.inl ⟨x, hx⟩)) := by
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro K hK hKsub
  have hloc := local_piece T hT w
  have h0 : ‖(0 : ℂ)‖ < outerRadius (T.kinkCount 2 w) := by
    rw [norm_zero]
    exact FiniteKinkPorts.outerRadius_pos _
  obtain ⟨_, _, _, _, e₀, _, _, _⟩ := hloc 0 h0
  -- non-dependent choice of the local data
  have hall : ∀ x : ℂ, ∃ δ : ℝ, ∃ e : ℂ → ieSet T (T.children 1 w).1,
      ‖x‖ < outerRadius (T.kinkCount 2 w) →
        0 < δ ∧ ContMDiff IPlane JFour ∞ e ∧
        ∀ y ∈ closedBall x δ, ∀ hy : y ∈ FiniteKinkCore.SourceDisk (T.kinkCount 2 w),
          e y = truncC3Map T w (Sum.inl ⟨y, hy⟩) := by
    intro x
    by_cases hx : ‖x‖ < outerRadius (T.kinkCount 2 w)
    · obtain ⟨δ, hδ, -, -, e, he, -, heq⟩ := hloc x hx
      exact ⟨δ, e, fun _ => ⟨hδ, he, heq⟩⟩
    · exact ⟨1, e₀, fun h => absurd h hx⟩
  choose δ e hP using hall
  have hKR : ∀ x ∈ K, ‖x‖ < outerRadius (T.kinkCount 2 w) := fun x hx => mem_ball_zero_iff.mp (hKsub hx)
  obtain ⟨t, htK, hcov⟩ :=
    hK.elim_nhds_subcover (fun x => ball x (δ x)) (fun x hx => ball_mem_nhds x (hP x (hKR x hx)).1)
  let pts : Fin (Fintype.card t) → ℂ := fun i => ((Fintype.equivFin t).symm i : ℂ)
  have hpts : ∀ i, ‖pts i‖ < outerRadius (T.kinkCount 2 w) :=
    fun i => hKR _ (htK _ ((Fintype.equivFin t).symm i).2)
  refine ⟨Fintype.card t, fun i => e (pts i), fun i => closedBall (pts i) (δ (pts i)),
    fun i => (hP _ (hpts i)).2.1, fun i => isCompact_closedBall _ _, ?_⟩
  intro x hx hxS
  obtain ⟨x', hx't, hxball⟩ := mem_iUnion₂.mp (hcov hx)
  have hp : pts (Fintype.equivFin t ⟨x', hx't⟩) = x' := by
    simp only [pts, Equiv.symm_apply_apply]
  refine ⟨Fintype.equivFin t ⟨x', hx't⟩, x, ?_, ?_⟩
  · change x ∈ closedBall (pts (Fintype.equivFin t ⟨x', hx't⟩)) (δ (pts (Fintype.equivFin t ⟨x', hx't⟩)))
    rw [hp]
    exact ball_subset_closedBall hxball
  · change e (pts (Fintype.equivFin t ⟨x', hx't⟩)) x = _
    rw [hp]
    exact (hP x' (hKR x' (htK x' hx't))).2.2 x (ball_subset_closedBall hxball) hxS

/-- **The frozen local target holds.** -/
theorem childLocalPieceTarget_holds : childLocalPieceTarget :=
  fun T hT w => local_piece T hT w

/-- **The frozen finite target (the contract's form) holds.** -/
theorem childCompactPieceCoverTarget_holds : childCompactPieceCoverTarget :=
  fun T hT w => compact_cover T hT w

/-- **The frozen target holds.** -/
theorem childPieceCoverTarget_holds : childPieceCoverTarget :=
  ⟨childLocalPieceTarget_holds, childCompactPieceCoverTarget_holds⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem childPieceCover_exact : childPieceCoverTarget :=
  childPieceCoverExactRaw childPieceCoverTarget_holds

end Poincare4D.ActualChildCompactPieceCover
#print axioms Poincare4D.ActualChildCompactPieceCover.childPieceCoverTarget_holds
