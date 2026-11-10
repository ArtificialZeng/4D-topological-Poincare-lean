import HoleCModel
import HoleCContinuity

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient stageT)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre)
open Poincare4D.PieceQuotient (IsPieceSystem SamePiece pieceStage)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)

variable {P : List Bool → Set (List Step)} {ρ ε κ : List Bool → ℝ}
  {W : List Bool → List Step → ℝ} {θ : List Bool → List Step → ℝ × ℝ → ℝ}
  {e : List Bool} {p : List Step}

theorem holeCFace_mem (e : List Bool) (d : Bool) {x : Real.Angle × ℂ} (hx : x ∈ stageT) :
    ((x.1, holeCFaceLevel e d, x.2) : Ambient) ∈ faceModel e := by
  refine ⟨mem_closedBall_zero_iff.1 hx.2, ?_⟩
  cases d
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem holeCFaceLevel_mem (e : List Bool) (d : Bool) : holeCFaceLevel e d ∈ closedGap e := by
  cases d
  · exact ⟨le_rfl, (leftEndpoint_lt_rightEndpoint e).le⟩
  · exact ⟨(leftEndpoint_lt_rightEndpoint e).le, le_rfl⟩

/-- A ray at the apex is on the edge of the placed disk. -/
theorem holeRay_zero_mem_disk (hne : ∀ e, ([] : List Step) ∉ P e)
    (hF : IsDiskFamily P ρ ε κ W θ) (hp : p ∈ P e) (X : Ambient) :
    holeRay e p 0 X ∈ placedDisk p (θ e p) := by
  have hpne : p ≠ [] := fun h => hne e (h ▸ hp)
  obtain ⟨-, -, -, -, -, -, -, hedge, -⟩ := hF.2.1 e p hp
  have hedgeD : placedEdge p (θ e p) ⊆ placedDisk p (θ e p) := by
    rw [← own_hole hne hF hp]
    exact inter_subset_left
  apply hedgeD
  rw [placedEdge_eq hpne hedge]
  refine ⟨(X.1, gapCentre e, lonW (lastSign p) X.1), ⟨rfl, rfl⟩, ?_⟩
  unfold holeRay
  rw [holeHom_zero]

/-- Continuity of the model family, uniformly over the compact interval of ratios. -/
theorem continuousOn_holeCModel_family (hP : IsPathDesign P) (hp : p ∈ P e) {r₀ L : ℝ}
    (hr : r₀ ≤ 2) (hLr : L ≤ 1 + (2 - r₀) / 4) (hL2 : L ≤ 2)
    (hmargin : ∀ (d : Bool) (r : List Step), r ≠ [] → p ++ r ∈ P (e ++ [d]) →
      ∀ x ∈ pathMap r '' stageT, ‖x.2‖ ≤ r₀)
    {X : Type} [PseudoMetricSpace X] (q : ↥coreK → X) (hq : Continuous q) (d : Bool) :
    ContinuousOn (fun z : ↥(Icc (0 : ℝ) L) × (Real.Angle × ℂ) =>
      holeCParam q e p z.1 (z.2.1, holeCFaceLevel e d, z.2.2))
      ((univ : Set ↥(Icc (0 : ℝ) L)) ×ˢ pieceStage (holeCModelIdx P e p d) tube3 0) := by
  have hh := (uniformContinuousOn_holeCParam q hq e p hr hLr hL2).continuousOn
  apply hh.comp (f := fun z : ↥(Icc (0 : ℝ) L) × (Real.Angle × ℂ) =>
      ((z.1 : ℝ), ((z.2.1, holeCFaceLevel e d, z.2.2) : Ambient))) (by fun_prop)
  intro z hz
  obtain ⟨r, hr', hzr⟩ := mem_iUnion.1 hz.2 |>.imp fun _ h => mem_iUnion.1 h
  exact ⟨z.1.2, holeCFace_mem e d (tube3_subset_stageT r hzr), holeCModel_norm_le hP hp hmargin hr' hzr⟩

/-- Deep model tubes have small images in the model quotient, uniformly over all ratios up to `L`. -/
theorem holeCModel_small_mod (hP : IsPathDesign P) (hne : ∀ e, ([] : List Step) ∉ P e)
    (hF : IsDiskFamily P ρ ε κ W θ) (hp : p ∈ P e) {r₀ L : ℝ}
    (hr : r₀ ≤ 2) (hLr : L ≤ 1 + (2 - r₀) / 4) (hL2 : L ≤ 2)
    (hmargin : ∀ (d : Bool) (r : List Step), r ≠ [] → p ++ r ∈ P (e ++ [d]) →
      ∀ x ∈ pathMap r '' stageT, ‖x.2‖ ≤ r₀)
    {Xm : Type} [MetricSpace Xm] (qm : ↥coreK → Xm) (hqm : IsHoleModQuotient P θ e p L qm)
    (d : Bool) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ r ∈ holeCModelIdx P e p d k,
      ∀ x ∈ tube3 r, ∀ y ∈ tube3 r, ∀ lam ∈ Icc 0 L,
        dist (holeCParam qm e p lam (x.1, holeCFaceLevel e d, x.2))
          (holeCParam qm e p lam (y.1, holeCFaceLevel e d, y.2)) < τ := by
  letI : CompactSpace ↥(Icc (0 : ℝ) L) := isCompact_iff_compactSpace.1 isCompact_Icc
  let f : ↥(Icc (0 : ℝ) L) × (Real.Angle × ℂ) → Xm :=
    fun z => holeCParam qm e p z.1 (z.2.1, holeCFaceLevel e d, z.2.2)
  have hconst : ∀ (l : ↥(Icc (0 : ℝ) L)) (x y : Real.Angle × ℂ),
      (∀ k : ℕ, SamePiece (holeCModelIdx P e p d) tube3 k x y) → f (l, x) = f (l, y) := by
    intro l x y hs
    obtain ⟨r, hr', hxr, hyr⟩ := hs 0
    have hx := tube3_subset_stageT r hxr
    have hy := tube3_subset_stageT r hyr
    have hX := holeCFace_mem e d hx
    have hY := holeCFace_mem e d hy
    have hXr := holeCModel_norm_le hP hp hmargin hr' hxr
    have hYr := holeCModel_norm_le hP hp hmargin hr' hyr
    have hcoreX := holeRay_mem_coreK_nonneg (p := p) hr l.2.1 (l.2.2.trans hLr) (l.2.2.trans hL2) hX hXr
    have hcoreY := holeRay_mem_coreK_nonneg (p := p) hr l.2.1 (l.2.2.trans hLr) (l.2.2.trans hL2) hY hYr
    change qm (coreProj _) = qm (coreProj _)
    rw [coreProj_of_mem hcoreX, coreProj_of_mem hcoreY]
    apply (hqm.2.2 _ _).2
    rcases eq_or_lt_of_le l.2.1 with hl | hl
    · apply Or.inr ∘ Or.inl
      have hl0 : (l : ℝ) = 0 := hl.symm
      constructor <;> change holeRay e p (l : ℝ) _ ∈ placedDisk p (θ e p) <;>
        rw [hl0] <;> exact holeRay_zero_mem_disk hne hF hp _
    · exact Or.inr (Or.inr ⟨l, hl, l.2.2, _, hX, _, hY,
        (holeCModel_all_iff hP hp d hx hy).1 hs, rfl, rfl⟩)
  obtain ⟨N, hN⟩ := Poincare4D.PieceSmall.pieceSmall_holds (holeCModelIdx P e p d) tube3
    (isPieceSystem_holeCModel hP hp d) f
    (continuousOn_holeCModel_family hP hp hr hLr hL2 hmargin qm hqm.1 d) hconst τ hτ
  exact ⟨N, fun k hk r hr' x hx y hy lam hlam => hN k hk r hr' x hx y hy ⟨lam, hlam⟩⟩

/-- Deep model tubes also have small images at the crushed face in the C quotient. -/
theorem holeCModel_small_face (hP : IsPathDesign P) (hp : p ∈ P e) {r₀ : ℝ} (hr : r₀ ≤ 2)
    (hmargin : ∀ (d : Bool) (r : List Step), r ≠ [] → p ++ r ∈ P (e ++ [d]) →
      ∀ x ∈ pathMap r '' stageT, ‖x.2‖ ≤ r₀)
    {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc) (hqc : IsHoleCQuotient P θ e p qc)
    (d : Bool) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ r ∈ holeCModelIdx P e p d k,
      ∀ x ∈ tube3 r, ∀ y ∈ tube3 r,
        dist (holeCParam qc e p 1 (x.1, holeCFaceLevel e d, x.2))
          (holeCParam qc e p 1 (y.1, holeCFaceLevel e d, y.2)) < τ := by
  let f : Unit × (Real.Angle × ℂ) → Xc :=
    fun z => holeCParam qc e p 1 (z.2.1, holeCFaceLevel e d, z.2.2)
  have hcont : ContinuousOn f ((univ : Set Unit) ×ˢ pieceStage (holeCModelIdx P e p d) tube3 0) := by
    have hh := continuousOn_holeCModel_family hP hp hr (L := 1) (by linarith) (by norm_num)
      hmargin qc hqc.1 d
    apply hh.comp (f := fun z : Unit × (Real.Angle × ℂ) =>
      ((⟨1, by norm_num⟩ : ↥(Icc (0 : ℝ) 1)), z.2)) (by fun_prop)
    exact fun z hz => ⟨mem_univ _, hz.2⟩
  have hconst : ∀ (l : Unit) (x y : Real.Angle × ℂ),
      (∀ k : ℕ, SamePiece (holeCModelIdx P e p d) tube3 k x y) → f (l, x) = f (l, y) := by
    intro l x y hs
    obtain ⟨r, hr', hxr, hyr⟩ := hs 0
    have hx := tube3_subset_stageT r hxr
    have hy := tube3_subset_stageT r hyr
    have hX := holeCFace_mem e d hx
    have hY := holeCFace_mem e d hy
    have hXr := holeCModel_norm_le hP hp hmargin hr' hxr
    have hYr := holeCModel_norm_le hP hp hmargin hr' hyr
    have hcoreX := holeRay_mem_coreK_nonneg (p := p) hr (lam := 1) (by norm_num) (by linarith) (by norm_num) hX hXr
    have hcoreY := holeRay_mem_coreK_nonneg (p := p) hr (lam := 1) (by norm_num) (by linarith) (by norm_num) hY hYr
    change qc (coreProj _) = qc (coreProj _)
    rw [coreProj_of_mem hcoreX, coreProj_of_mem hcoreY]
    apply (hqc.2.2 _ _).2
    refine Or.inr (Or.inr ⟨holeRay_mem_closedHole e p hX.1 (face_height_mem hX) (by norm_num) le_rfl, ?_⟩)
    simpa only [holeRay_one] using (holeCModel_all_iff hP hp d hx hy).1 hs
  obtain ⟨N, hN⟩ := Poincare4D.PieceSmall.pieceSmall_holds (holeCModelIdx P e p d) tube3
    (isPieceSystem_holeCModel hP hp d) f hcont hconst τ hτ
  exact ⟨N, fun k hk r hr' x hx y hy => hN k hk r hr' x hx y hy ()⟩

end Poincare4D.IdealDesign
