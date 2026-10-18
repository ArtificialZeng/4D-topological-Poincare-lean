import NativeRoundingParameters

noncomputable section
set_option autoImplicit false
open Set Manifold Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeCriticalAttachment
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

/-- Only the numerical radius is refined: the original chart, point, function
and native model are unchanged. All original handles remain separate witnesses. -/
def roundingChart (D : MorseChart n k hk c I f) : MorseChart n k hk c I f :=
  let ρ := min D.R D.smoothRadius / 8
  have hρ : 0 < ρ := div_pos (lt_min D.radius_pos D.smoothRadius_pos) (by norm_num)
  have hρR : ρ ≤ D.R := by
    have hp := lt_min D.radius_pos D.smoothRadius_pos
    have hle := min_le_left D.R D.smoothRadius
    dsimp [ρ]
    linarith
  { D with
    R := ρ
    ε := ρ^2/4
    radius_pos := hρ
    epsilon_pos := by positivity
    sqrt_two_epsilon_le_radius := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hρ.le, by nlinarith [sq_nonneg ρ]⟩
    normalForm_on := fun y hy => D.normalForm_on y (hy.trans hρR)
    closedBall_subset_source := fun y hy => D.closedBall_subset_source y (hy.trans hρR) }

theorem roundingChart_radius_lt (D : MorseChart n k hk c I f) :
    (roundingChart D).R < (roundingChart D).smoothRadius := by
  change min D.R D.smoothRadius / 8 < D.smoothRadius
  have h := min_le_right D.R D.smoothRadius
  have hp := lt_min D.radius_pos D.smoothRadius_pos
  linarith

/-- Real scales, all constructed below. They carry no geometric conclusion. -/
structure RoundingData (D : MorseChart n k hk c I f) (a : ℝ) where
  (ε r δ θ R₀ R₁ R₂ τ : ℝ)
  ε_pos : 0 < ε
  r_pos : 0 < r
  δ_pos : 0 < δ
  θ_pos : 0 < θ
  τ_pos : 0 < τ
  δ_lt : δ < r^2
  θ_lt : θ < r^2
  R₀_nonneg : 0 ≤ R₀
  R₀_lt : R₀ < D.R
  R₀_R₁ : R₀ < R₁
  R₁_R₂ : R₁ < R₂
  R₂_le : R₂ ≤ D.R
  R₂_smooth : R₂ ≤ D.smoothRadius
  big : 2*(r^2+2*ε+δ) ≤ R₀^2
  transition : 40*δ < R₁^2-R₀^2
  thin : 2*τ < min (min ε (r^2/2)) ((r^2-δ)/2)
  width : ε+2*τ ≤ a
  handle_le : Real.sqrt (2*ε+2*r^2) ≤ D.R
  handle_lt : Real.sqrt (2*ε+2*r^2) < D.R/2
  half_bound : r^2+2*ε+δ ≤ (D.R/2)^2
  outer_bound : 2*(D.R/2)^2-2*ε ≤ R₁^2

theorem exists_roundingData (D : MorseChart n k hk c I f) (a : ℝ) (ha : 0 < a) :
    Nonempty (RoundingData (roundingChart D) a) := by
  let D' := roundingChart D
  let b := min a (D'.R^2/16)
  have hDpos := D'.radius_pos
  have hb : 0 < b := lt_min ha (by positivity)
  obtain ⟨ε,r,δ,θ,R₀,R₀',R₁',R₁'',η,ε₀,η',R₁,
    hε,hε₀,hδ,hδr,hr,hθ,hθr,hR,hR0,hR0lt,hR0',hbig,hbig',hδR,hthin,
    hR12,hR1R,hR2R,hR2S,hwidth,hη,hητ,hhandle,hhandle',hhalf,houter,
    hηpos,hεa,hη'pos,hηθ,hηε,hR01,hR1le,hR1smooth,h2R0,hR0f,hR1lt⟩ :=
    rounding_real_parameters D'.R D'.smoothRadius b D'.radius_pos hb (min_le_right _ _)
      (roundingChart_radius_lt D)
  -- R₀' from the real-parameter producer is used for both rounding radii.
  have hR0'lt : R₀' < D'.R := hR.trans hR1lt
  exact ⟨⟨ε,r,δ,θ,R₀',R₁',R₁'',ε₀,hε,hr,hδ,hθ,hε₀,hδr,hθr,hR0',hR0'lt,
    hR,hR12,hR2R,hR2S,hbig',hδR,hthin,hwidth.trans (min_le_left _ _),
    hhandle,hhandle',hhalf,houter⟩⟩

end Poincare4D.NativeCriticalAttachment
