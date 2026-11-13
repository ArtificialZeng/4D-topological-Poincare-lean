import HGCocoreModel

/-! Actual parametrized cocores for every original R2 handle chart. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

lemma hg_cocoreParam_height (p : Placement) (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 2)
    (r : ℝ) (q : CD k) : mu1 (hg_cocoreParam p k h1 h2 r q) =
      hg_cocoreHeight ‖(hg_cocoreParam p k h1 h2 r q).2‖ := by
  simp [hg_cocoreParam, mu1, mu0, hg_cocoreHeight]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

/-- Parametrization of the model cocore, with exactly the frozen physical fields. -/
def hg_makeCocore (hm : modelRetractTarget) (M : HandleModel X N S O)
    (hc : IsClosed M.tail) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hz : hg_cocoreHeight r = 0)
    (i : Fin j) : CocoreR2 M.tail (trace .attach X M.tail) O (S i).placement (S i).k := by
  let f := hg_cocoreParam (S i).placement (S i).k (S i).one_le (S i).le_two r
  have hf : Continuous f := hg_cocoreParam_continuous (S i).placement (S i).k (S i).one_le (S i).le_two hr.le
  have hfo q : f q ∈ modelOpen (S i).placement (S i).k := hg_cocoreParam_open (S i).placement (S i).k (S i).one_le (S i).le_two hr hr1 q
  have hfr q : f q ∈ modelRegion (S i).placement (S i).k := hg_modelOpen_subset_region _ _ (hfo q)
  have hfd q (hq : q ∈ cocoreDom (S i).placement (S i).k) :
      f q ∈ modelCocore (S i).placement (S i).k := by
    rw [← hg_cocoreParam_image (S i).placement (S i).k (S i).one_le (S i).le_two hr hz]
    exact ⟨q, hq, rfl⟩
  refine {
    map := fun q => M.chart i (f q)
    continuous := (M.smooth i).continuousOn.comp_continuous hf hfr
    injOn := ?_
    boundary := ?_
    inside := ?_
    in_stratum := ?_
    in_support := ?_ }
  · intro x hx y hy he
    exact hg_cocoreParam_injOn (S i).placement (S i).k (S i).one_le (S i).le_two hr hx hy (M.injOn i (hfr x) (hfr y) he)
  · rintro y ⟨q, ⟨hq, hd⟩, rfl⟩
    apply (hg_frontier_chart_iff M hc i (hfo q)).mpr
    have hn : ‖q‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hq
    change mu1 (hg_cocoreParam (S i).placement (S i).k (S i).one_le (S i).le_two r q) = 0
    rw [hg_cocoreParam_height, hg_cocoreParam_norm (S i).placement (S i).k (S i).one_le (S i).le_two hr.le hd, hn, mul_one, hz]
  · rintro y ⟨q, ⟨hq, hd⟩, rfl⟩
    have ht := (hm (S i).placement (S i).k (S i).one_le (S i).le_two).2.1 (Or.inr (hfd q hd))
    refine ⟨hg_chart_trace_subset M i ⟨f q, ht, rfl⟩, ?_⟩
    have hn : ‖q‖ < 1 := by simpa [mem_ball, dist_zero_right] using hq
    have hp : 0 < mu1 (f q) := by
      have hnorm := hg_cocoreParam_norm (S i).placement (S i).k (S i).one_le (S i).le_two hr.le hd
      have hlt : ‖(f q).2‖ < r := by change ‖(hg_cocoreParam (S i).placement (S i).k (S i).one_le (S i).le_two r q).2‖ < r; rw [hnorm]; nlinarith
      have hh := hg_cocoreHeight_strictAnti (norm_nonneg (f q).2) hr.le hlt
      change mu1 (hg_cocoreParam (S i).placement (S i).k (S i).one_le (S i).le_two r q) > 0
      rw [hg_cocoreParam_height]
      linarith
    intro h
    have he := (hg_frontier_chart_iff M hc i (hfo q)).mp h
    linarith
  · cases hp : (S i).placement with
    | interior =>
      rintro y ⟨q, hq, rfl⟩
      apply M.off_face i
      refine ⟨f q, ⟨hfr q, ?_⟩, rfl⟩
      simp [modelFace, hp]
    | mixed s =>
      rintro y ⟨q, hq, rfl⟩
      apply M.face i s (Or.inr hp)
      refine ⟨f q, ⟨hfr q, ?_⟩, rfl⟩
      simp [modelFace, hp, f, hg_cocoreParam, fc]
    | half s =>
      constructor
      · rintro y ⟨q, ⟨hq, hq0⟩, rfl⟩
        apply M.face i s (Or.inl hp)
        refine ⟨f q, ⟨hfr q, ?_⟩, rfl⟩
        simp only [modelFace, hp, Set.mem_setOf_eq]
        change fc (f q).2 = 0
        dsimp [f, hg_cocoreParam]
        apply (hg_zMap_fc_zero_iff _ _ _ hr _).mpr
        have hqd : q ∈ cocoreDom (S i).placement (S i).k := by simpa [hp] using hq
        rw [hg_cocoreInput_eq _ hqd]
        exact hq0
      · rintro y ⟨q, ⟨hq, hqpos⟩, rfl⟩
        apply M.off_face i
        refine ⟨f q, ⟨hfr q, ?_⟩, rfl⟩
        simp only [modelFace, hp, Set.mem_setOf_eq]
        change fc (f q).2 ≠ 0
        dsimp [f, hg_cocoreParam]
        have hqd : q ∈ cocoreDom (S i).placement (S i).k := by simpa [hp] using hq
        rw [hg_zMap_fc_zero_iff _ _ _ hr, hg_cocoreInput_eq _ hqd]
        exact ne_of_gt hqpos
  · rintro y ⟨q, hq, rfl⟩
    exact M.in_support i ⟨f q, hfr q, rfl⟩

lemma hg_makeCocore_set (hm : modelRetractTarget) (M : HandleModel X N S O)
    (hc : IsClosed M.tail) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hz : hg_cocoreHeight r = 0)
    (i : Fin j) : (hg_makeCocore hm M hc hr hr1 hz i).set =
      M.chart i '' modelCocore (S i).placement (S i).k := by
  change (fun q => M.chart i (hg_cocoreParam (S i).placement (S i).k (S i).one_le (S i).le_two r q)) '' cocoreDom _ _ = _
  rw [← Set.image_image, hg_cocoreParam_image (S i).placement (S i).k (S i).one_le (S i).le_two hr hz]

end Poincare4D.H1.Handle
