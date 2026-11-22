import I5XStatements
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem isOpen_interiorStratum : IsOpen (interiorStratum U) := by
  unfold interiorStratum stratumSet
  have hbot : range (bottom (U : Set P)) = {w : W U | w.val.2 = 0} := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      rfl
    · intro hw
      exact ⟨w.val.1, Subtype.ext (Prod.ext rfl hw.symm)⟩
  have htop : range (top (U : Set P)) = {w : W U | w.val.2 = 1} := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      rfl
    · intro hw
      have hu : w.val.1 ∈ (U : Set P) :=
        w.property.resolve_left (fun h => lt_irrefl _ (hw ▸ h))
      exact ⟨⟨w.val.1, hu⟩, Subtype.ext (Prod.ext rfl hw.symm)⟩
  rw [hbot, htop]
  exact ((isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).union
    (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)).isOpen_compl

private theorem radial_nonzero {g : Disk 2 → ℝ} {c : ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : ∀ y ∈ sphere 0 1, g y = c) {z : Disk 2} (hz : z ∈ sphere 0 1)
    (hreg : fderiv ℝ g z ≠ 0) : fderiv ℝ g z z ≠ 0 := by
  have hzNorm : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz
  have hlevel : {y : Disk 2 | ‖y‖ ^ 2 = ‖z‖ ^ 2} = sphere 0 1 := by
    ext y
    simp only [mem_ofPred_eq, hzNorm, one_pow, mem_sphere, dist_zero_right]
    constructor
    · intro hy
      nlinarith [norm_nonneg y]
    · intro hy
      rw [hy, one_pow]
  have hextr : IsLocalExtrOn g {y : Disk 2 | ‖y‖ ^ 2 = ‖z‖ ^ 2} z := by
    rw [hlevel]
    apply Or.inl
    apply IsMinOn.isLocalMinOn
    intro y hy
    change g z ≤ g y
    rw [hc y hy, hc z hz]
  obtain ⟨a, b, hab, heq⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d
    (hasStrictFDerivAt_norm_sq z) (hg.contDiffAt.hasStrictFDerivAt (by simp))
  intro h0
  have hae := congrArg (fun L : Disk 2 →L[ℝ] ℝ => L z) heq
  simp [innerSL_apply_apply, hzNorm, h0] at hae
  have ha : a = 0 := by linarith
  have hb : b ≠ 0 := by
    intro hb
    exact hab (by simp [ha, hb])
  have he : b • fderiv ℝ g z = 0 := by simpa [ha] using heq
  exact hreg ((smul_eq_zero.mp he).resolve_left hb)

private theorem side_of_innerLevel_empty {B X : Set (W U)} {N : NeatFrontier U X}
    (D : FrontierDisk B X N) (hno : innerLevel N D.core = ∅) :
    (∀ z ∈ ball 0 1, N.ρ (D.core z) < N.c) ∨ (∀ z ∈ ball 0 1, N.c < N.ρ (D.core z)) := by
  let g := N.ρ ∘ D.core
  have hg : Continuous g := N.smooth.continuous.comp D.smooth.continuous
  have hne (z : Disk 2) (hz : z ∈ ball 0 1) : g z ≠ N.c := by
    intro he
    have hm : z ∈ innerLevel N D.core := ⟨hz, he⟩
    rw [hno] at hm
    exact hm
  have hzero : (0 : Disk 2) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hconn := (convex_ball (0 : Disk 2) (1 : ℝ)).isPreconnected
  rcases lt_or_gt_of_ne (hne 0 hzero) with hlo | hhi
  · left
    intro z hz
    by_contra! h
    obtain ⟨y, hy, he⟩ := hconn.intermediate_value₂ hzero hz
      hg.continuousOn continuousOn_const hlo.le h
    exact hne y hy he
  · right
    intro z hz
    by_contra! h
    obtain ⟨y, hy, he⟩ := hconn.intermediate_value₂ hz hzero
      hg.continuousOn continuousOn_const h hhi.le
    exact hne y hy he

/-- The uncut case of innermost-disk selection. The sign in the frozen
site is the outward radial derivative, including on the subtract side. -/
theorem exists_tradeMove_of_uncut_disk {B X : Set (W U)} {N : NeatFrontier U X}
    (hB : IsOpen B) (D : FrontierDisk B X N) (hno : innerLevel N D.core = ∅) :
    ∃ mode, ∃ M : TradeMove B X N mode, M.core.core = D.core := by
  let g := N.ρ ∘ D.core
  have hg : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp (N.smooth.comp D.smooth)
  have hc (z : Disk 2) (hz : z ∈ sphere 0 1) : g z = N.c :=
    N.frontier_subset (D.attaching (mem_image_of_mem _ hz))
  have ht (z : Disk 2) (hz : z ∈ sphere 0 1) : fderiv ℝ g z z ≠ 0 :=
    radial_nonzero hg hc hz (D.regular z (sphere_subset_closedBall hz) (hc z hz))
  have hclosed (z : Disk 2) (hz : z ∈ closedBall 0 1) :
      z ∈ ball 0 1 ∨ z ∈ sphere 0 1 := by
    by_cases h : z ∈ sphere 0 1
    · exact Or.inr h
    · have hm : z ∈ closedBall 0 1 \ sphere 0 1 := ⟨hz, h⟩
      rw [closedBall_sdiff_sphere] at hm
      exact Or.inl hm
  have hcone (z : Disk 2) (hz : z ∈ sphere 0 1) :
      -z ∈ posTangentConeAt (closedBall 0 1) z := by
    have hs : segment ℝ z (0 : Disk 2) ⊆ closedBall 0 1 :=
      (convex_closedBall (0 : Disk 2) (1 : ℝ)).segment_subset
        (sphere_subset_closedBall hz) (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1))
    simpa using sub_mem_posTangentConeAt_of_segment_subset hs
  have hmove (mode : Mode) (hside : D.core '' (closedBall 0 1 \ sphere 0 1) ⊆ coreSide X mode)
      (htrans : ∀ z ∈ sphere 0 1, Transverse mode g z) :
      ∃ M : TradeMove B X N mode, M.core.core = D.core := by
    let C : InteriorTwoCore X N mode :=
      ⟨D.core, D.smooth, D.injOn, D.immersion, fun _ hw => (D.in_band_interior hw).2,
        D.attaching, hside, htrans⟩
    exact ⟨⟨C, B ∩ interiorStratum U, hB.inter isOpen_interiorStratum,
      D.in_band_interior, Subset.rfl⟩, rfl⟩
  rcases side_of_innerLevel_empty D hno with hlo | hhi
  · refine ⟨.attach, hmove .attach ?_ ?_⟩
    · rintro w ⟨z, hz, rfl⟩
      rw [closedBall_sdiff_sphere] at hz
      exact fun hw => (not_le.mpr (hlo z hz)) (Set.ext_iff.mp N.eq _ |>.mp hw)
    · intro z hz
      have hm : IsMaxOn g (closedBall 0 1) z := by
        intro y hy
        change g y ≤ g z
        rcases hclosed y hy with hy | hy
        · rw [hc z hz]
          exact (hlo y hy).le
        · rw [hc y hy, hc z hz]
      have hle := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos
        ((hg.contDiffAt.hasStrictFDerivAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (hcone z hz)
      simp only [map_neg, neg_nonpos] at hle
      exact lt_of_le_of_ne hle (Ne.symm (ht z hz))
  · refine ⟨.subtract, hmove .subtract ?_ ?_⟩
    · rintro w ⟨z, hz, rfl⟩
      rw [closedBall_sdiff_sphere] at hz
      exact interior_maximal (fun _ hw => (Set.ext_iff.mp N.eq _).mpr (le_of_lt hw))
        (isOpen_lt continuous_const N.smooth.continuous) (hhi z hz)
    · intro z hz
      have hm : IsMinOn g (closedBall 0 1) z := by
        intro y hy
        change g z ≤ g y
        rcases hclosed y hy with hy | hy
        · rw [hc z hz]
          exact (hhi y hy).le
        · rw [hc y hy, hc z hz]
      have hle := hm.isLocalMinOn.hasFDerivWithinAt_nonneg
        ((hg.contDiffAt.hasStrictFDerivAt (by simp)).hasFDerivAt.hasFDerivWithinAt) (hcone z hz)
      simp only [map_neg, neg_nonneg] at hle
      exact lt_of_le_of_ne hle (ht z hz)

end Poincare4D.H1.Handle.I5X
