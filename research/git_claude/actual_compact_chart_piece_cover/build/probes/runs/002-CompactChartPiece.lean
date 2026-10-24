import CompactChartPieceTarget

/-! # CL-RESUME-COMPACT-CHART-PIECE-COVER: the proof

This is the plane clamp and compactness cover of my `ChildPieceCover` (`576796998`), with the inclusion `(y, 0)` replaced
by an ARBITRARY globally smooth `g`.

1. **Local piece (`local_piece`).**
   - The preimage `g ⁻¹' φ.source` is open, because the chart source is open and `g` is continuous. Take `ε` with
     `ball x ε` inside it and `δ = ε/3`.
   - A plane `ContDiffBump` `ψ` at `x` with radii `δ < 2δ` gives `λ y = x + ψ(y) • (y - x)`. It is `C^∞`, it is the
     identity on `closedBall x δ`, and its range lies in `ball x (2δ) ⊆ g ⁻¹' φ.source`.
   - So `e = φ ∘ g ∘ λ` is GLOBALLY `ContMDiff`. φ's smoothness is used only at points of its OPEN source
     (`contMDiffOn_toFun`), and every value `g (λ y)` lies there.
   - On `closedBall x δ`, `e y = φ (g y)`.
2. **Faithful finite cover (`compact_faithful`).**
   - It consumes `local_piece`. For nonempty `K`, an anchor `x₀ ∈ K` supplies the off-source dummy, so the choice is
     non-dependent.
   - `IsCompact.elim_nhds_subcover` gives finitely many centres. They are enumerated by `Fintype.equivFin`, with
     `L i = closedBall x_i δ_{x_i}`.
   - For `K = ∅`, `n = 0`.
3. **The contract's form and the `ieSet` specialization** are projections of 2. For the specialization,
   `lChartDiffeo_source` gives the source and `lChartDiffeo_apply` gives the value. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompactChartPieceCover
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartDiffeo lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily FIndex fSrc fMap)

/-- **The actual local piece**: a plane clamp in front of `φ ∘ g`. -/
theorem local_piece (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (φ : PartialDiffeomorph ICoord JFour Ambient X ∞) (g : ℂ → Ambient) (hg : ContDiff ℝ ∞ g)
    (x : ℂ) (hx : g x ∈ φ.source) :
    ∃ δ : ℝ, 0 < δ ∧ g '' closedBall x δ ⊆ φ.source ∧
      ∃ e : ℂ → X, ContMDiff IPlane JFour ∞ e ∧ ∀ y ∈ closedBall x δ, e y = φ (g y) := by
  have hU : IsOpen (g ⁻¹' φ.source) := φ.open_source.preimage hg.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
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
  have hsub2 : ball x (2 * (ε / 3)) ⊆ g ⁻¹' φ.source := (ball_subset_ball (by linarith)).trans hball
  have hclosed : closedBall x (ε / 3) ⊆ g ⁻¹' φ.source := (closedBall_subset_ball (by linarith)).trans hsub2
  have hlam_smooth : ContDiff ℝ ∞ lam :=
    contDiff_const.add (ψ.contDiff.smul (contDiff_id.sub contDiff_const))
  refine ⟨ε / 3, hδ, ?_, φ ∘ g ∘ lam, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hclosed hy
  · -- GLOBAL smoothness: every value of `g ∘ λ` lies in the open source of the actual chart
    intro y
    have hp : g (lam y) ∈ φ.source := hsub2 (hlam_mem y)
    have hφ : ContMDiffAt ICoord JFour ∞ φ (g (lam y)) :=
      φ.contMDiffOn_toFun.contMDiffAt (φ.open_source.mem_nhds hp)
    exact hφ.comp y (hg.comp hlam_smooth).contMDiff.contMDiffAt
  · intro y hy
    change φ (g (lam y)) = φ (g y)
    rw [hlam_eq y hy]

/-- **The faithful finite cover**, CONSUMING the actual local pieces. -/
theorem compact_faithful (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (φ : PartialDiffeomorph ICoord JFour Ambient X ∞) (g : ℂ → Ambient) (hg : ContDiff ℝ ∞ g)
    (K : Set ℂ) (hK : IsCompact K) (hKs : ∀ x ∈ K, g x ∈ φ.source) :
    ∃ n : ℕ, ∃ e : Fin n → ℂ → X, ∃ L : Fin n → Set ℂ,
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      (∀ x ∈ K, ∃ i, x ∈ L i ∧ e i x = φ (g x)) ∧
      (∀ i, ∀ y ∈ L i, g y ∈ φ.source ∧ e i y = φ (g y)) := by
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨_, _, _, e₀, _, _⟩ := local_piece X φ g hg x₀ (hKs x₀ hx₀)
    -- non-dependent choice of the local data (the anchor supplies the off-source dummy)
    have hall : ∀ x : ℂ, ∃ δ : ℝ, ∃ e : ℂ → X, g x ∈ φ.source →
        0 < δ ∧ g '' closedBall x δ ⊆ φ.source ∧ ContMDiff IPlane JFour ∞ e ∧
        ∀ y ∈ closedBall x δ, e y = φ (g y) := by
      intro x
      by_cases hx : g x ∈ φ.source
      · obtain ⟨δ, hδ, hsub, e, he, heq⟩ := local_piece X φ g hg x hx
        exact ⟨δ, e, fun _ => ⟨hδ, hsub, he, heq⟩⟩
      · exact ⟨1, e₀, fun h => absurd h hx⟩
    choose δ e hP using hall
    obtain ⟨t, htK, hcov⟩ :=
      hK.elim_nhds_subcover (fun x => ball x (δ x)) (fun x hx => ball_mem_nhds x (hP x (hKs x hx)).1)
    let pts : Fin (Fintype.card t) → ℂ := fun i => ((Fintype.equivFin t).symm i : ℂ)
    have hpts : ∀ i, g (pts i) ∈ φ.source := fun i => hKs _ (htK _ ((Fintype.equivFin t).symm i).2)
    refine ⟨Fintype.card t, fun i => e (pts i), fun i => closedBall (pts i) (δ (pts i)),
      fun i => (hP _ (hpts i)).2.2.1, fun i => isCompact_closedBall _ _, ?_, ?_⟩
    · intro x hx
      obtain ⟨x', hx't, hxball⟩ := mem_iUnion₂.mp (hcov hx)
      have hp : pts (Fintype.equivFin t ⟨x', hx't⟩) = x' := by
        simp only [pts, Equiv.symm_apply_apply]
      refine ⟨Fintype.equivFin t ⟨x', hx't⟩, ?_, ?_⟩
      · change x ∈ closedBall (pts (Fintype.equivFin t ⟨x', hx't⟩)) (δ (pts (Fintype.equivFin t ⟨x', hx't⟩)))
        rw [hp]
        exact ball_subset_closedBall hxball
      · change e (pts (Fintype.equivFin t ⟨x', hx't⟩)) x = _
        rw [hp]
        exact (hP x' (hKs x' (htK x' hx't))).2.2.2 x (ball_subset_closedBall hxball)
    · intro i y hy
      exact ⟨(hP _ (hpts i)).2.1 ⟨y, hy, rfl⟩, (hP _ (hpts i)).2.2.2 y hy⟩
  · -- `K = ∅`: no pieces
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩
    intro x hx
    exact absurd ⟨x, hx⟩ hne

theorem chartLocalPieceTarget_holds : chartLocalPieceTarget := by
  intro X _ _ φ g hg x hx
  exact local_piece X φ g hg x hx

theorem chartCompactPieceFaithfulTarget_holds : chartCompactPieceFaithfulTarget := by
  intro X _ _ φ g hg K hK hKs
  exact compact_faithful X φ g hg K hK hKs

/-- **The contract's form.** -/
theorem chartCompactPieceCoverTarget_holds : chartCompactPieceCoverTarget := by
  intro X _ _ φ g hg K hK hKs
  obtain ⟨n, e, L, h1, h2, h3, -⟩ := compact_faithful X φ g hg K hK hKs
  exact ⟨n, e, L, h1, h2, h3⟩

/-- **The `ieSet` specialization**: the actual `ieFamily` chart, with source `fSrc` and value `fMap`. -/
theorem ieChartCompactPieceCoverTarget_holds : ieChartCompactPieceCoverTarget := by
  intro T v idx g hg K hK hKs
  letI := lChartedSpace (ieFamily T v)
  let φ := lChartDiffeo (ieFamily T v) idx
  have hsrc : φ.toPartialEquiv.source = fSrc T v idx :=
    ThreeStageSmoothAtlas.lChartDiffeo_source (ieFamily T v) idx
  have hKs' : ∀ x ∈ K, g x ∈ φ.source := fun x hx => by
    rw [hsrc]
    exact hKs x hx
  obtain ⟨n, e, L, h1, h2, h3, h4⟩ := compact_faithful (ieSet T v) φ g hg K hK hKs'
  refine ⟨n, e, L, h1, h2, ?_, ?_⟩
  · intro x hx hx'
    obtain ⟨i, hxi, he⟩ := h3 x hx
    exact ⟨i, hxi, he.trans (ThreeStageSmoothAtlas.lChartDiffeo_apply (ieFamily T v) idx (g x) hx')⟩
  · intro i y hy
    obtain ⟨hs, he⟩ := h4 i y hy
    have hs' : g y ∈ fSrc T v idx := by
      rw [← hsrc]
      exact hs
    exact ⟨hs', he.trans (ThreeStageSmoothAtlas.lChartDiffeo_apply (ieFamily T v) idx (g y) hs')⟩

/-- **The frozen full target holds.** -/
theorem compactChartPieceTarget_holds : compactChartPieceTarget :=
  ⟨chartLocalPieceTarget_holds, chartCompactPieceCoverTarget_holds, chartCompactPieceFaithfulTarget_holds,
    ieChartCompactPieceCoverTarget_holds⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem compactChartPiece_exact : compactChartPieceTarget :=
  compactChartPieceExactRaw compactChartPieceTarget_holds

end Poincare4D.ActualCompactChartPieceCover
#print axioms Poincare4D.ActualCompactChartPieceCover.compactChartPieceTarget_holds
