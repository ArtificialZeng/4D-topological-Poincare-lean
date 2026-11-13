import PCA2Inj
import PCA2InjAngles
import PCA2InjRegions

/-! Actual cone injection, including all box/depth side conditions; core injection. -/
noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open DifferentialGeometry.Topology (loopCircle)

theorem parent_noncore_depth {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)) :
    0 < regDepth C.lam (-q.1.im) q.2 := by
  apply Real.sqrt_pos.mpr
  by_cases hd : q.1.im < 0
  · have hs : 0 < (-q.1.im)^2 := sq_pos_of_pos (neg_pos.mpr hd)
    nlinarith [sq_nonneg (C.lam ‖q.2‖)]
  · have hz : q.1.im = 0 := le_antisymm hq.2 (le_of_not_gt hd)
    have hζ : ExplicitFiniteGeneratorTubes.radius sign k < ‖q.2‖ :=
      lt_of_not_ge (fun h => hc ⟨hz,h⟩)
    have hp := C.profile.2.2.1 _ hζ
    nlinarith [sq_pos_of_pos hp, sq_nonneg (-q.1.im)]

theorem parent_cone_box {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : 0 ≤ jSide j * (q.1.re-jTau j))
    (hhi : jSide j * (q.1.re-jTau j) < T.coordinates.η) :
    q ∈ jBoxR2 j (ExplicitFiniteGeneratorTubes.radius sign k) T.ρ T.coordinates.η := by
  have hX : |q.1.re-jTau j| < T.coordinates.η := by
    cases j <;> simp only [jSide, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hlo hhi ⊢
    · rw [abs_of_nonneg hlo]; exact hhi
    · rw [abs_of_nonpos (by linarith)]; exact hhi
  refine ⟨hX, hq.1.1.trans_le ?_, hq.1.2.1.trans T.disk_lt, ?_⟩
  · have hε : T.coordinates.ε ≤ T.coordinates.η/16 := T.small.epsilon_bound
    linarith [T.coordinates.η_pos]
  · by_cases hd : q.1.im < 0
    · exact Or.inl hd
    · exact Or.inr (lt_of_not_ge (fun hz => hc ⟨le_antisymm hq.2 (le_of_not_gt hd),hz⟩))

/-- No angular, box-membership, or regularized-depth hypotheses remain for an actual used cone. -/
theorem same_cone_inj {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (j : Bool) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hc' : ¬(q'.1.im = 0 ∧ ‖q'.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : 0 ≤ jSide j*(q.1.re-jTau j)) (hhi : jSide j*(q.1.re-jTau j) < T.coordinates.η)
    (hlo' : 0 ≤ jSide j*(q'.1.re-jTau j)) (hhi' : jSide j*(q'.1.re-jTau j) < T.coordinates.η)
    (heq : pieceMap T.coordinates N q = pieceMap T.coordinates N q') : q = q' :=
  cone_block_inj T N j q q' hq hq'
    (parent_cone_box T j q hq hc hlo hhi) (parent_cone_box T j q' hq' hc' hlo' hhi')
    (parent_noncore_depth T.coordinates q hq hc) (parent_noncore_depth T.coordinates q' hq' hc')
    hlo hhi hlo' hhi' (cone_angles_produced T j q hq hlo hhi)
    (cone_angles_produced T j q' hq' hlo' hhi') heq

theorem different_cones_ne {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (N : ℕ) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (hc : ¬(q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hc' : ¬(q'.1.im = 0 ∧ ‖q'.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k))
    (hlo : 0 ≤ jSide false*(q.1.re-jTau false)) (hhi : jSide false*(q.1.re-jTau false) < T.coordinates.η)
    (hlo' : 0 ≤ jSide true*(q'.1.re-jTau true)) (hhi' : jSide true*(q'.1.re-jTau true) < T.coordinates.η) :
    pieceMap T.coordinates N q ≠ pieceMap T.coordinates N q' := by
  obtain ⟨h,he⟩ := pieceMap_cone_formula T.coordinates N false q hq
    (parent_noncore_depth T.coordinates q hq hc) hlo hhi
  obtain ⟨h',he'⟩ := pieceMap_cone_formula T.coordinates N true q' hq'
    (parent_noncore_depth T.coordinates q' hq' hc') hlo' hhi'
  rw [he,he']
  exact cdisk_left_ne_right sign k _ _

/-- The complete closed-core branch is injective on one fundamental phase interval. -/
theorem core_inj {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (N : ℕ) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (ht : 0 ≤ q.1.re ∧ q.1.re < 1) (ht' : 0 ≤ q'.1.re ∧ q'.1.re < 1)
    (hc : q.1.im = 0 ∧ ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)
    (hc' : q'.1.im = 0 ∧ ‖q'.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k)
    (heq : pieceMap C N q = pieceMap C N q') : q = q' := by
  obtain ⟨a,ha,hζ,he⟩ := pieceMap_trace C N q hq hc.1 hc.2
  obtain ⟨a',ha',hζ',he'⟩ := pieceMap_trace C N q' hq' hc'.1 hc'.2
  have hs := (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap sign (fun _ => N) k).injective
    (he.symm.trans (heq.trans he'))
  have htq : (q.1.re : loopCircle) = (q'.1.re : loopCircle) := by
    apply (FiniteOuterCoordinates.circleCoordinate N).symm.injective
    exact ha.symm.trans ((congrArg Prod.fst hs).trans ha')
  have hre : q.1.re = q'.1.re :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using ht) (by simpa using ht')).mp htq
  have hζq : q.2 = q'.2 := by
    have hscale : (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k : ℝ) ≠ 0 := by
      exact ne_of_gt (div_pos (by norm_num [normalRadius]) (ExplicitFiniteGeneratorTubes.radius_pos sign k))
    apply (smul_right_injective ℂ hscale)
    exact hζ.symm.trans ((congrArg (fun b : FiniteKinkPorts.OuterTorus N => (b.2 : ℂ)) hs).trans hζ')
  apply Prod.ext (Complex.ext hre (hc.1.trans hc'.1.symm)) hζq

end PCA2
end Poincare4D.ParentCollarLead
